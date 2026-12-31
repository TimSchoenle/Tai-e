/*
 * Tai-e: A Static Analysis Framework for Java
 *
 * Copyright (C) 2022 Tian Tan <tiantan@nju.edu.cn>
 * Copyright (C) 2022 Yue Li <yueli@nju.edu.cn>
 *
 * This file is part of Tai-e.
 *
 * Tai-e is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * Tai-e is distributed in the hope that it will be useful,but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
 * or FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General
 * Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with Tai-e. If not, see <https://www.gnu.org/licenses/>.
 */

package pascal.taie.language.classes;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.ir.proginfo.FieldRef;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.HybridBitSet;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;
import pascal.taie.util.collection.TwoKeyMap;

import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Stream;

public class ClassHierarchyImpl implements ClassHierarchy {

    private static final Logger logger = LoggerFactory.getLogger(ClassHierarchyImpl.class);

    private JClassLoader defaultLoader;

    private JClassLoader bootstrapLoader;

    // TODO: properly manage class loaders
    private final Map<String, JClassLoader> loaders = Maps.newSmallMap();

    private JClass JavaLangObject;

    private final List<JClass> classes = new ArrayList<>(1024);

    private int classCounter = 0;

    /**
     * Map from each interface to its direct subinterfaces.
     */
    private final MultiMap<JClass, JClass> directSubinterfaces = Maps.newMultiMap();

    /**
     * Map from each interface to its direct implementors.
     */
    private final MultiMap<JClass, JClass> directImplementors = Maps.newMultiMap();

    /**
     * Map from each class to its direct subclasses.
     */
    private final MultiMap<JClass, JClass> directSubclasses = Maps.newMultiMap();

    /**
     * Map from a class to its direct inner classes.
     */
    private final MultiMap<JClass, JClass> directInnerClasses = Maps.newMultiMap();

    /**
     * Value of {@link #dispatchTable} for a dispatch that found no method;
     * an enum constant, so that it keeps its identity when the hierarchy is
     * serialized with the world cache.
     */
    private enum DispatchMiss {
        INSTANCE
    }

    private static final Object DISPATCH_MISS = DispatchMiss.INSTANCE;

    /**
     * Cache results of method dispatch: the dispatched {@link JMethod}, or
     * {@link #DISPATCH_MISS} when the lookup found none. Only references whose
     * answer the subsignature determines use it, see
     * {@link #dispatchUncached(JClass, MethodRef)}. The lookup walks
     * only the receiver class's fixed superclasses and superinterfaces, so
     * a miss stays a miss like a hit stays a hit.
     */
    private final TwoKeyMap<JClass, Subsignature, Object> dispatchTable = Maps.newTwoKeyMap();

    /**
     * Final answers of {@link #dispatch(JClass, MethodRef)} per receiver class and method reference: the
     * dispatched {@link JMethod}, or {@link #DISPATCH_MISS} for a null answer (a failed subclass check or a
     * lookup that found no method). An answer depends only on the receiver class, the reference's declaring
     * class (the subclass check, the method it resolves to) and its subsignature, all part of the key.
     * {@link #addClass} and the class loader setters clear it, as a new class or loader can change the answer of
     * a subclass check. Not serialized (a pure cache keyed by content-hashed references); null until the first
     * dispatch after construction or deserialization.
     */
    private transient @Nullable Map<JClass, Map<MethodRef, Object>> dispatchAnswers;

    /**
     * The methods that the references dispatched so far resolve to ({@link #resolveMethod}), or
     * {@link #DISPATCH_MISS}: a reference is dispatched on many receiver classes. Cleared and not
     * serialized like {@link #dispatchAnswers}.
     */
    private transient @Nullable Map<MethodRef, Object> dispatchResolutions;

    /**
     * Option {@code perf-dispatch-fastpath}: a cache of {@link #dispatchAnswers} consulted first, whose slots
     * of the current epoch hold only answers that map holds for an equal key, cleared with it; null while the
     * option is off (the solver turns it on for its solve only). Not serialized.
     */
    private transient @Nullable DispatchFastPath dispatchFastPath;

    /**
     * How often the dispatch answers were dropped: see {@link #getDispatchVersion}.
     */
    private transient int dispatchVersion;

    /**
     * The receiver class of an array type in {@link #dispatch(Type, MethodRef)}: the bootstrap loader's
     * {@code java.lang.Object}, kept once that loader found it. Null until then and after
     * {@link #setBootstrapClassLoader}.
     */
    private transient @Nullable JClass arrayReceiverClass;

    /**
     * Cache results of {@link #getAllSubclassesOf(JClass)}.
     */
    private final Map<JClass, Set<JClass>> allSubclasses = Maps.newConcurrentMap();

    /**
     * Constant-time answer of {@link #isSubclass} over the classes added so far: built on the first query after a
     * change, dropped by {@link #addClass}. Null while stale.
     */
    private transient volatile SubtypeIndex subtypeIndex;

    public ClassHierarchyImpl() {
    }

    public ClassHierarchyImpl(JClassLoader defaultLoader) {
        setDefaultClassLoader(defaultLoader);
        setBootstrapClassLoader(defaultLoader);
        defaultLoader.getLoadedClasses().forEach(this::addClass);
    }

    @Override
    public void setDefaultClassLoader(JClassLoader loader) {
        this.defaultLoader = loader;
        loaders.put("default", loader);
        clearDispatchAnswers();
    }

    @Override
    public JClassLoader getDefaultClassLoader() {
        return defaultLoader;
    }

    @Override
    public void setBootstrapClassLoader(JClassLoader loader) {
        this.bootstrapLoader = loader;
        loaders.put("bootstrap", loader);
        arrayReceiverClass = null;
        clearDispatchAnswers();
    }

    /**
     * A number that changes whenever this hierarchy drops its own dispatch answers, which is whenever a class
     * or a class loader is added. While it stays the same, {@link #dispatch(Type, MethodRef)} gives the same
     * answer for the same arguments, so a caller may keep an answer together with the number read after it.
     */
    public int getDispatchVersion() {
        return dispatchVersion;
    }

    private void clearDispatchAnswers() {
        ++dispatchVersion;
        dispatchAnswers = null;
        dispatchResolutions = null;
        DispatchFastPath fastPath = dispatchFastPath;
        if (fastPath != null) {
            fastPath.clear();
        }
    }

    /**
     * Turns the cache of option {@code perf-dispatch-fastpath} on (empty) or off. Dispatch answers are
     * the same either way.
     */
    public void setDispatchFastPath(boolean on) {
        dispatchFastPath = on ? new DispatchFastPath() : null;
    }

    /**
     * @return whether the cache of option {@code perf-dispatch-fastpath} is on
     */
    public boolean isDispatchFastPathOn() {
        return dispatchFastPath != null;
    }

    /**
     * @return the cache of option {@code perf-dispatch-fastpath}, null while it is off; for tests
     */
    @Nullable DispatchFastPath dispatchFastPath() {
        return dispatchFastPath;
    }

    @Override
    public JClassLoader getBootstrapClassLoader() {
        return bootstrapLoader;
    }

    @Override
    public Collection<JClassLoader> getClassLoaders() {
        return loaders.values()
                .stream()
                .distinct()
                .toList();
    }

    @Override
    public void addClass(JClass jclass) {
        // Add direct subinterface
        if (jclass.isInterface()) {
            jclass.getInterfaces().forEach(iface ->
                    directSubinterfaces.put(iface, jclass));
        } else {
            // add direct implementors
            jclass.getInterfaces()
                    .stream()
                    .filter(Objects::nonNull)
                    .forEach(iface -> directImplementors.put(iface, jclass));
            // add direct subclasses
            JClass superClass = jclass.getSuperClass();
            if (superClass != null) {
                directSubclasses.put(superClass, jclass);
            }
        }
        // add inner classes
        JClass outer = jclass.getOuterClass();
        if (outer != null) {
            directInnerClasses.put(outer, jclass);
        }
        // set index
        jclass.setIndex(classCounter++);
        classes.add(jclass);
        // invalidate global hierarchy information
        // TODO - make this elegant
        allSubclasses.clear();
        subtypeIndex = null;
        clearDispatchAnswers();
    }

    @Override
    public int getIndex(JClass jclass) {
        return jclass.getIndex();
    }

    @Override
    public JClass getObject(int index) {
        return classes.get(index);
    }

    @Override
    public Stream<JClass> allClasses() {
        return classes.stream();
    }

    @Override
    public Stream<JClass> applicationClasses() {
        return allClasses().filter(JClass::isApplication);
    }

    @Override
    public @Nullable JClass getClass(JClassLoader loader, String name) {
        return loader.loadClass(name);
    }

    @Override
    public @Nullable JClass getClass(JClassLoader loader, String name, boolean allowPhantom) {
        return loader.loadClass(name, allowPhantom);
    }

    @Override
    public @Nullable JClass getClass(String name) {
        // TODO: add warning for missing class loader
        return getClass(getDefaultClassLoader(), name);
    }

    @Override
    public @Nullable JClass getClass(String name, boolean allowPhantom) {
        // TODO: add warning for missing class loader
        return getClass(getDefaultClassLoader(), name, allowPhantom);
    }

    @Override
    public @Nullable JMethod getMethod(String methodSig) {
        // TODO: add warning for ambiguous methods (due to classes
        //  with the same name)
        String className = StringReps.getClassNameOf(methodSig);
        JClass jclass = getClass(className);
        if (jclass != null) {
            Subsignature subsig = Subsignature.get(
                    StringReps.getSubsignatureOf(methodSig));
            return jclass.getDeclaredMethod(subsig);
        }
        return null;
    }

    @Override
    public @Nullable JField getField(String fieldSig) {
        // TODO: add warning for ambiguous fields (due to classes
        //  with the same name)
        String className = StringReps.getClassNameOf(fieldSig);
        JClass jclass = getClass(className);
        if (jclass != null) {
            String fieldName = StringReps.getFieldNameOf(fieldSig);
            String typeName = StringReps.getFieldTypeOf(fieldSig);
            return jclass.getDeclaredField(fieldName, typeName);
        }
        return null;
    }

    @Override
    public @Nullable JClass getJREClass(String name) {
        return getClass(getBootstrapClassLoader(), name, false);
    }

    @Override
    public @Nullable JMethod getJREMethod(String methodSig) {
        String className = StringReps.getClassNameOf(methodSig);
        JClass jclass = getJREClass(className);
        if (jclass != null) {
            Subsignature subsig = Subsignature.get(
                    StringReps.getSubsignatureOf(methodSig));
            return jclass.getDeclaredMethod(subsig);
        }
        return null;
    }

    @Override
    public @Nullable JField getJREField(String fieldSig) {
        String className = StringReps.getClassNameOf(fieldSig);
        JClass jclass = getJREClass(className);
        if (jclass != null) {
            String fieldName = StringReps.getFieldNameOf(fieldSig);
            return jclass.getDeclaredField(fieldName);
        }
        return null;
    }

    @Override
    public @Nullable JMethod resolveMethod(MethodRef methodRef) {
        JClass declaringClass = methodRef.getDeclaringClass();
        JMethod method = lookupMethod(declaringClass,
                methodRef.getSubsignature());
        if (method != null) {
            return method;
        } else if (methodRef.isPolymorphicSignature()) {
            // For reference to polymorphic signature method, we return
            // method with the same name that is declared in declaringClass.
            return declaringClass.getDeclaredMethod(methodRef.getName());
        }
        return null;
    }

    @Override
    public @Nullable JField resolveField(FieldRef fieldRef) {
        return resolveField(fieldRef.getDeclaringClass(),
                fieldRef.getName(), fieldRef.getType(), fieldRef.isStatic());
    }

    private @Nullable JField resolveField(
            @Nullable JClass jclass, String name, Type type, boolean isStatic) {
        if (jclass == null) {
            // a missing interface (see JClass#getInterfaces)
            return null;
        }
        JField field;
        // 0. First, check and handle phantom fields
        if (jclass.isPhantom()) {
            return jclass.getPhantomField(name, type, isStatic);
        }
        // JVM Spec. (11 Ed.), 5.4.3.2 Field Resolution
        // 1. If C declares a field with the name and descriptor (type) specified
        // by the field reference, field lookup succeeds. The declared field
        // is the result of the field lookup.
        field = jclass.getDeclaredField(name, type);
        if (field != null) {
            return field;
        }
        // 2. Otherwise, field lookup is applied recursively to the
        // direct superinterfaces of the specified class or interface C.
        for (JClass iface : jclass.getInterfaces()) {
            field = resolveField(iface, name, type, isStatic);
            if (field != null) {
                return field;
            }
        }
        // 3. Otherwise, if C has a superclass S, field lookup is applied
        // recursively to S.
        if (jclass.getSuperClass() != null) {
            return resolveField(jclass.getSuperClass(), name, type, isStatic);
        }
        // 5. Otherwise, field lookup fails.
        return null;
        // TODO: check accessibility
    }

    @Override
    public @Nullable JMethod dispatch(Type receiverType, MethodRef methodRef) {
        JClass cls;
        if (receiverType instanceof ClassType) {
            cls = ((ClassType) receiverType).getJClass();
        } else if (receiverType instanceof ArrayType) {
            cls = arrayReceiverClass();
        } else {
            logger.warn("{} cannot be dispatched", receiverType);
            return null;
        }
        return dispatch(cls, methodRef);
    }

    private @Nullable JClass arrayReceiverClass() {
        JClass object = arrayReceiverClass;
        if (object == null) {
            object = getJREClass(ClassNames.OBJECT);
            arrayReceiverClass = object;
        }
        return object;
    }

    @Override
    public @Nullable JMethod dispatch(JClass receiverClass, MethodRef methodRef) {
        DispatchFastPath fastPath = dispatchFastPath;
        if (fastPath != null) {
            Object known = fastPath.get(receiverClass, methodRef);
            if (known != null) {
                return known == DISPATCH_MISS ? null : (JMethod) known;
            }
        }
        Map<JClass, Map<MethodRef, Object>> all = dispatchAnswers;
        Map<MethodRef, Object> answers = all == null ? null : all.get(receiverClass);
        Object answer = answers == null ? null : answers.get(methodRef);
        if (answer != null) {
            if (fastPath != null) {
                fastPath.put(receiverClass, methodRef, answer);
            }
            return answer == DISPATCH_MISS ? null : (JMethod) answer;
        }
        JMethod target = dispatchUncached(receiverClass, methodRef);
        // read the field again: a lazily loading class loader may have added a class during the lookup, before
        // the subclass check read the hierarchy, so the answer is current and goes into a fresh map
        all = dispatchAnswers;
        if (all == null) {
            all = Maps.newMap();
            dispatchAnswers = all;
        }
        Object stored = target != null ? target : DISPATCH_MISS;
        all.computeIfAbsent(receiverClass, c -> Maps.newHybridMap()).put(methodRef, stored);
        if (fastPath != null) {
            // in the epoch of the map the answer went into: a clear during the lookup started a new one
            fastPath.put(receiverClass, methodRef, stored);
        }
        return target;
    }

    /**
     * The answer of {@link #dispatch(JClass, MethodRef)} without {@link #dispatchAnswers}:
     * method selection of JVM Spec. 5.4.6 for the method that the reference resolves to.
     * <ul>
     *     <li>A private instance method is the selected one itself, whatever the
     *     subclasses declare.</li>
     *     <li>Which methods override a package-private method depends on its package
     *     (JVM Spec. 5.4.5), so the answer is not shared through {@link #dispatchTable}.</li>
     *     <li>Every other method is overridden by each instance method of its subsignature
     *     that is not private, so receiver class and subsignature determine the answer. A
     *     reference that does not resolve, or only to a method of a phantom class, whose
     *     access is unknown, is answered likewise.</li>
     * </ul>
     */
    private @Nullable JMethod dispatchUncached(JClass receiverClass, MethodRef methodRef) {
        // check the subclass relation between the receiver class and
        // the class of method reference to avoid the unexpected method found
        if (!isSubclass(methodRef.getDeclaringClass(), receiverClass)) {
            return null;
        }
        JMethod resolved = resolveForDispatch(methodRef);
        if (resolved != null && resolved.isPrivate() && !resolved.isStatic()) {
            return resolved;
        }
        Subsignature subsignature = methodRef.getSubsignature();
        if (resolved != null && isPackagePrivate(resolved)) {
            return selectMethod(receiverClass, subsignature, resolved);
        }
        Object cached = dispatchTable.get(receiverClass, subsignature);
        if (cached == null) {
            JMethod target = lookupDispatchTarget(receiverClass, subsignature);
            if (target != null) {
                dispatchTable.put(receiverClass, subsignature, target);
            } else {
                dispatchTable.put(receiverClass, subsignature, DISPATCH_MISS);
                logger.debug("Failed to dispatch {} on {}",
                        subsignature, receiverClass);
            }
            return target;
        }
        return cached == DISPATCH_MISS ? null : (JMethod) cached;
    }

    private @Nullable JMethod resolveForDispatch(MethodRef methodRef) {
        Map<MethodRef, Object> resolutions = dispatchResolutions;
        Object known = resolutions == null ? null : resolutions.get(methodRef);
        if (known != null) {
            return known == DISPATCH_MISS ? null : (JMethod) known;
        }
        JMethod resolved = resolveMethod(methodRef);
        // read the field again, as in dispatch
        resolutions = dispatchResolutions;
        if (resolutions == null) {
            resolutions = Maps.newMap();
            dispatchResolutions = resolutions;
        }
        resolutions.put(methodRef, resolved != null ? resolved : DISPATCH_MISS);
        return resolved;
    }

    /**
     * The uncached lookup behind {@link #dispatch(JClass, MethodRef)} of a method that
     * is neither private nor package-private; itself package-private so that a test
     * can count the lookups.
     */
    @Nullable JMethod lookupDispatchTarget(JClass receiverClass, Subsignature subsignature) {
        return selectMethod(receiverClass, subsignature, null);
    }

    /**
     * Selects a method of {@code subsignature} for receivers of class {@code receiverClass}
     * (JVM Spec. 5.4.6): the first instance method that can override the resolved one, in the
     * class and its superclasses, otherwise a maximally-specific superinterface method.
     * Static and private methods on the way are not selected. An abstract method is
     * passed over, where the JVM throws an AbstractMethodError.
     *
     * @param packagePrivate the resolved method if it is package-private, otherwise null
     */
    static @Nullable JMethod selectMethod(JClass receiverClass, Subsignature subsignature,
                                          @Nullable JMethod packagePrivate) {
        for (JClass c = receiverClass; c != null; c = c.getSuperClass()) {
            if (c.isPhantom()) {
                return c.getPhantomMethod(subsignature);
            }
            JMethod method = c.getDeclaredMethod(subsignature);
            if (method == null || !isInheritable(method)
                    || packagePrivate != null && !canOverride(method, packagePrivate)) {
                continue;
            }
            if (!method.isAbstract()) {
                return method;
            }
            if (c.isFinal()) {
                // JVM Spec. 5.4.6: selection ends at the abstract declaration
                // (AbstractMethodError), and a final class has no subclass
                // that could implement it, so no method of a superclass or a
                // superinterface runs. javac emits no such class; the classes
                // of lambda objects that LambdaAnalysis builds declare their
                // own methods so, whose bodies it resolves itself.
                return null;
            }
        }
        return selectFromSuperinterfaces(receiverClass, subsignature);
    }

    @Override
    public @Nullable JMethod selectSuperMethod(JClass superClass, Subsignature subsignature) {
        for (JClass c = superClass; c != null && !c.isInterface() && !c.isPhantom();
             c = c.getSuperClass()) {
            JMethod declared = c.getDeclaredMethod(subsignature);
            if (declared != null && !declared.isStatic()) {
                if (!declared.isAbstract()) {
                    return declared;
                }
                break;
            }
        }
        return selectMethod(superClass, subsignature, null);
    }

    /**
     * @return whether {@code method} is neither static nor private.
     */
    private static boolean isInheritable(JMethod method) {
        return !method.isStatic() && !method.isPrivate();
    }

    /**
     * @return whether {@code method} is known to have package access; the modifiers of
     * a phantom class's method are unknown.
     */
    private static boolean isPackagePrivate(JMethod method) {
        return !method.isPublic() && !method.isProtected() && !method.isPrivate()
                && !method.getDeclaringClass().isPhantom();
    }

    /**
     * JVM Spec. 5.4.5 for two instance methods of one subsignature, {@code method} not private
     * and declared in {@code overridden}'s class or a subclass: a package-private method is
     * overridden from its own package, or by a method that overrides a method of a class
     * between the two which overrides it.
     */
    private static boolean canOverride(JMethod method, JMethod overridden) {
        if (!isPackagePrivate(overridden)) {
            return true;
        }
        JClass top = overridden.getDeclaringClass();
        if (packageOf(method.getDeclaringClass()).equals(packageOf(top))) {
            return true;
        }
        for (JClass c = method.getDeclaringClass().getSuperClass();
             c != null && c != top; c = c.getSuperClass()) {
            JMethod between = c.getDeclaredMethod(method.getSubsignature());
            if (between != null && isInheritable(between)
                    && canOverride(method, between) && canOverride(between, overridden)) {
                return true;
            }
        }
        return false;
    }

    private static String packageOf(JClass jclass) {
        String name = jclass.getName();
        return name.substring(0, name.lastIndexOf('.') + 1);
    }

    /**
     * @return the maximally-specific superinterface method (JVM Spec. 5.4.3.3) of
     * {@code receiverClass} that is not abstract. If there are several or none, where the
     * JVM throws an error, the first one, or the first method that is not abstract. A
     * phantom interface visited before any such method answers the selection.
     */
    private static @Nullable JMethod selectFromSuperinterfaces(
            JClass receiverClass, Subsignature subsignature) {
        List<JMethod> candidates = new ArrayList<>();
        Set<JClass> visited = Sets.newHybridSet();
        for (JClass c = receiverClass; c != null; c = c.getSuperClass()) {
            for (JClass iface : c.getInterfaces()) {
                JMethod phantom = collectCandidates(iface, subsignature, visited, candidates);
                if (phantom != null) {
                    return phantom;
                }
            }
        }
        JMethod first = null;
        for (JMethod candidate : candidates) {
            if (candidate.isAbstract()) {
                continue;
            }
            JClass declaring = candidate.getDeclaringClass();
            if (candidates.stream().noneMatch(
                    other -> extendsInterface(other.getDeclaringClass(), declaring))) {
                return candidate;
            }
            if (first == null) {
                first = candidate;
            }
        }
        return first;
    }

    /**
     * Adds the methods of {@code subsignature} that are neither static nor private, of
     * {@code iface} and its superinterfaces, to {@code candidates}.
     *
     * @param iface null if the interface is missing ({@link JClass#getInterfaces})
     * @return the method of a phantom interface visited while every candidate was
     * abstract, which ends the walk, otherwise null
     */
    private static @Nullable JMethod collectCandidates(
            @Nullable JClass iface, Subsignature subsignature,
            Set<JClass> visited, List<JMethod> candidates) {
        if (iface == null || !visited.add(iface)) {
            return null;
        }
        if (iface.isPhantom()) {
            return candidates.stream().allMatch(JMethod::isAbstract)
                    ? iface.getPhantomMethod(subsignature) : null;
        }
        JMethod method = iface.getDeclaredMethod(subsignature);
        if (method != null && isInheritable(method)) {
            candidates.add(method);
        }
        for (JClass superinterface : iface.getInterfaces()) {
            JMethod phantom = collectCandidates(superinterface, subsignature, visited, candidates);
            if (phantom != null) {
                return phantom;
            }
        }
        return null;
    }

    /**
     * @return whether {@code superinterface} is a proper superinterface of {@code iface}.
     */
    private static boolean extendsInterface(JClass iface, JClass superinterface) {
        for (JClass direct : iface.getInterfaces()) {
            if (direct != null
                    && (direct == superinterface || extendsInterface(direct, superinterface))) {
                return true;
            }
        }
        return false;
    }

    private static @Nullable JMethod lookupMethod(JClass jclass, Subsignature subsignature) {
        // JVM Spec. (11 Ed.), 5.4.3.3 Method Resolution
        // 1. If C is an interface, method resolution throws
        // an IncompatibleClassChangeError. TODO: what does this mean???

        // 2. Otherwise, method resolution attempts to locate the
        // referenced method in C and its superclasses
        for (JClass c = jclass; c != null; c = c.getSuperClass()) {
            if (c.isPhantom()) {
                return c.getPhantomMethod(subsignature);
            }
            JMethod method = c.getDeclaredMethod(subsignature);
            // 5.4.3.4: an interface has no private methods of Object
            if (method != null
                    && !(method.isPrivate() && c != jclass && jclass.isInterface())) {
                return method;
            }
        }
        // 3. Otherwise, method resolution attempts to locate the
        // referenced method in the superinterfaces of the specified class C
        for (JClass c = jclass; c != null; c = c.getSuperClass()) {
            for (JClass iface : c.getInterfaces()) {
                JMethod method = lookupMethodFromSuperinterfaces(iface, subsignature);
                if (method != null) {
                    return method;
                }
            }
        }
        return null;
        // TODO:
        //  1. check accessibility
        //  2. handle phantom methods
        //  3. double-check correctness
    }

    private static @Nullable JMethod lookupMethodFromSuperinterfaces(
            @Nullable JClass jclass, Subsignature subsignature) {
        if (jclass == null) {
            return null;
        }
        if (jclass.isPhantom()) {
            return jclass.getPhantomMethod(subsignature);
        }
        JMethod method = jclass.getDeclaredMethod(subsignature);
        if (method != null && isInheritable(method)) {
            return method;
        }
        for (JClass iface : jclass.getInterfaces()) {
            method = lookupMethodFromSuperinterfaces(iface, subsignature);
            if (method != null) {
                return method;
            }
        }
        return null;
    }

    @Override
    public boolean isSubclass(JClass superclass, JClass subclass) {
        if (superclass.equals(subclass)) {
            return true;
        } else if (superclass == getObjectClass()) {
            return true;
        }
        int indexed = subtypeIndex().isSubclass(superclass, subclass);
        if (indexed != SubtypeIndex.NOT_COVERED) {
            return indexed == SubtypeIndex.YES;
        }
        return getAllSubclassesOf(superclass).contains(subclass);
    }

    @Override
    public boolean hasUsableSubtypeIndex() {
        SubtypeIndex index = subtypeIndex;
        return index != null && index.isUsable();
    }

    private SubtypeIndex subtypeIndex() {
        SubtypeIndex index = subtypeIndex;
        if (index == null) {
            synchronized (this) {
                index = subtypeIndex;
                if (index == null) {
                    index = SubtypeIndex.build(classes, directSubinterfaces, directImplementors, directSubclasses);
                    subtypeIndex = index;
                }
            }
        }
        return index;
    }

    /**
     * Immutable subtype index answering exactly what {@code getAllSubclassesOf(sup).contains(sub)} answers for the
     * classes it was built over. {@code getAllSubclassesOf} walks down from {@code sup}: from an interface through
     * its direct subinterfaces and direct implementors, from any other class through its direct subclasses. The
     * index stores the same graph walked upwards:
     * <ul>
     * <li>a non-interface {@code sup} only reaches non-interface classes through direct-subclass edges, and every
     * class has at most one such parent, so these edges form a forest; {@code sub} is reached iff its pre-order
     * number lies in the interval of {@code sup}'s subtree (two int compares);</li>
     * <li>an interface {@code sup} reaches {@code sub} iff {@code sup} is in {@code sub}'s sorted set of interface
     * ancestors, the union over its parents in that graph (binary search over a few entries).</li>
     * </ul>
     * A class outside the built range (index unset, out of range, or another object at its index) is
     * {@link #NOT_COVERED}, and so is every pair when the graph has a cycle or a malformed edge: the caller then
     * takes the original path.
     */
    private static final class SubtypeIndex {

        static final int NOT_COVERED = -1;

        static final int NO = 0;

        static final int YES = 1;

        private static final int[] NONE = new int[0];

        private final JClass[] nodes;

        private final int[] pre;

        private final int[] end;

        private final int[][] interfaceAncestors;

        private SubtypeIndex(JClass[] nodes, int[] pre, int[] end, int[][] interfaceAncestors) {
            this.nodes = nodes;
            this.pre = pre;
            this.end = end;
            this.interfaceAncestors = interfaceAncestors;
        }

        private static SubtypeIndex unusable(String reason) {
            logger.warn("subtype index not built ({}); isSubclass takes the original path", reason);
            return new SubtypeIndex(new JClass[0], NONE, NONE, new int[0][]);
        }

        /**
         * @return whether the index covers classes: an unusable one covers none.
         */
        boolean isUsable() {
            return nodes.length > 0;
        }

        int isSubclass(JClass sup, JClass sub) {
            int p = indexOf(sup);
            int s = indexOf(sub);
            if (p < 0 || s < 0) {
                return NOT_COVERED;
            }
            if (sup.isInterface()) {
                return java.util.Arrays.binarySearch(interfaceAncestors[s], p) >= 0 ? YES : NO;
            }
            int q = pre[s];
            return q >= pre[p] && q < end[p] ? YES : NO;
        }

        private int indexOf(JClass c) {
            int i = c.getIndex();
            return i >= 0 && i < nodes.length && nodes[i] == c ? i : NOT_COVERED;
        }

        static SubtypeIndex build(List<JClass> classes, MultiMap<JClass, JClass> subinterfaces,
                                  MultiMap<JClass, JClass> implementors, MultiMap<JClass, JClass> subclasses) {
            long start = System.nanoTime();
            int n = classes.size();
            JClass[] nodes = classes.toArray(new JClass[0]);
            for (int i = 0; i < n; i++) {
                if (nodes[i].getIndex() != i) {
                    return unusable("class " + nodes[i] + " has index " + nodes[i].getIndex() + ", position " + i);
                }
            }
            SubtypeIndex shell = new SubtypeIndex(nodes, NONE, NONE, new int[0][]);
            // children in the graph getAllSubclassesOf walks, deduplicated
            int[][] children = new int[n][];
            int[] parentCount = new int[n];
            int[] stamp = new int[n];
            int[] buffer = new int[n];
            for (int k = 0; k < n; k++) {
                JClass c = nodes[k];
                int size = 0;
                List<Collection<JClass>> edges = c.isInterface()
                        ? List.of(subinterfaces.get(c), implementors.get(c))
                        : List.of(subclasses.get(c));
                for (Collection<JClass> group : edges) {
                    for (JClass child : group) {
                        int x = shell.indexOf(child);
                        if (x < 0) {
                            return unusable("child " + child + " of " + c + " is not an added class");
                        }
                        if (stamp[x] != k + 1) {
                            stamp[x] = k + 1;
                            buffer[size++] = x;
                            parentCount[x]++;
                        }
                    }
                }
                children[k] = size == 0 ? NONE : java.util.Arrays.copyOf(buffer, size);
            }
            int[][] parents = new int[n][];
            int[] fill = new int[n];
            for (int x = 0; x < n; x++) {
                parents[x] = parentCount[x] == 0 ? NONE : new int[parentCount[x]];
            }
            for (int k = 0; k < n; k++) {
                for (int x : children[k]) {
                    parents[x][fill[x]++] = k;
                }
            }
            // topological order (parents first); a cycle leaves nodes unordered
            int[] order = new int[n];
            int head = 0;
            int tail = 0;
            int[] remaining = parentCount.clone();
            for (int x = 0; x < n; x++) {
                if (remaining[x] == 0) {
                    order[tail++] = x;
                }
            }
            while (head < tail) {
                for (int x : children[order[head++]]) {
                    if (--remaining[x] == 0) {
                        order[tail++] = x;
                    }
                }
            }
            if (tail != n) {
                return unusable((n - tail) + " classes on a cycle");
            }
            // interface ancestors: union over parents of (parent if it is an interface) and the parent's ancestors
            int[][] ancestors = new int[n][];
            java.util.Arrays.fill(stamp, 0);
            int maxAncestors = 0;
            for (int i = 0; i < n; i++) {
                int x = order[i];
                int[] ps = parents[x];
                if (ps.length == 0) {
                    ancestors[x] = NONE;
                    continue;
                }
                if (ps.length == 1 && !nodes[ps[0]].isInterface()) {
                    ancestors[x] = ancestors[ps[0]];
                    continue;
                }
                int size = 0;
                for (int p : ps) {
                    if (nodes[p].isInterface() && stamp[p] != x + 1) {
                        stamp[p] = x + 1;
                        buffer[size++] = p;
                    }
                    for (int a : ancestors[p]) {
                        if (stamp[a] != x + 1) {
                            stamp[a] = x + 1;
                            buffer[size++] = a;
                        }
                    }
                }
                int[] set = java.util.Arrays.copyOf(buffer, size);
                java.util.Arrays.sort(set);
                ancestors[x] = set;
                maxAncestors = Math.max(maxAncestors, size);
            }
            // pre-order intervals over the forest of non-interface classes and their direct-subclass edges
            int[] pre = new int[n];
            int[] end = new int[n];
            java.util.Arrays.fill(pre, -1);
            int[] stack = new int[n];
            int[] next = new int[n];
            int counter = 0;
            int forestNodes = 0;
            for (int root = 0; root < n; root++) {
                if (nodes[root].isInterface() || hasClassParent(nodes, parents[root])) {
                    continue;
                }
                int depth = 0;
                stack[0] = root;
                next[0] = 0;
                pre[root] = counter++;
                while (depth >= 0) {
                    int k = stack[depth];
                    if (next[depth] < children[k].length) {
                        int x = children[k][next[depth]++];
                        if (pre[x] >= 0) {
                            return unusable("class " + nodes[x] + " has two superclass parents");
                        }
                        pre[x] = counter++;
                        stack[++depth] = x;
                        next[depth] = 0;
                    } else {
                        end[k] = counter;
                        depth--;
                    }
                }
            }
            for (int x = 0; x < n; x++) {
                if (!nodes[x].isInterface()) {
                    forestNodes++;
                    if (pre[x] < 0) {
                        return unusable("class " + nodes[x] + " is outside the subclass forest");
                    }
                }
            }
            logger.info("subtype index built: {} classes ({} in the subclass forest), max interface ancestors {},"
                    + " {} ms", n, forestNodes, maxAncestors, (System.nanoTime() - start) / 1_000_000);
            return new SubtypeIndex(nodes, pre, end, ancestors);
        }

        private static boolean hasClassParent(JClass[] nodes, int[] parents) {
            for (int p : parents) {
                if (!nodes[p].isInterface()) {
                    return true;
                }
            }
            return false;
        }
    }

    /**
     * Obtains JClass representing java.lang.Object.
     * Since the creation of JClass requires TypeSystem, which may
     * not be initialized when class loaders are created,
     * we provide this method to retrieve Object class lazily.
     *
     * @return JClass for java.lang.Object
     */
    private JClass getObjectClass() {
        if (JavaLangObject == null) {
            JClassLoader loader = bootstrapLoader != null ?
                    bootstrapLoader : defaultLoader;
            JavaLangObject = loader.loadClass(ClassNames.OBJECT);
        }
        return JavaLangObject;
    }

    /**
     * Traverses class hierarchy to check if subiface is
     * a subinterface of superiface.
     */
    private boolean isSubinterface(JClass superiface, JClass subiface) {
        if (subiface.equals(superiface)) {
            return true;
        }
        for (JClass iface : subiface.getInterfaces()) {
            if (iface != null && isSubinterface(superiface, iface)) {
                return true;
            }
        }
        return false;
    }

    /**
     * Traverses class hierarchy to check if subclass is a subclass of superclass.
     * TODO: optimize performance
     */
    private boolean isSubclass0(JClass superclass, JClass subclass) {
        boolean isToInterface = superclass.isInterface();
        for (JClass jclass = subclass; jclass != null;
             jclass = jclass.getSuperClass()) {
            if (jclass.equals(superclass)) {
                return true;
            }
            if (isToInterface) {
                // Interfaces can only extend other interfaces, thus we only
                // have to consider the interfaces of the subclass
                // if superclass is an interface.
                for (JClass iface : jclass.getInterfaces()) {
                    if (isSubclass0(superclass, iface)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    @Override
    public Collection<JClass> getAllSubclassesOf(JClass jclass) {
        return allSubclasses.computeIfAbsent(jclass, c -> {
            Set<JClass> subclasses = new HybridBitSet<>(this, true);
            getAllSubclassesOf0(c, subclasses);
            return subclasses;
        });
    }

    private void getAllSubclassesOf0(JClass jclass, Set<JClass> result) {
        result.add(jclass);
        if (jclass.isInterface()) {
            getDirectSubinterfacesOf(jclass).forEach(subiface ->
                    getAllSubclassesOf0(subiface, result));
            getDirectImplementorsOf(jclass).forEach(impl ->
                    getAllSubclassesOf0(impl, result));
        } else {
            getDirectSubclassesOf(jclass).forEach(subclass ->
                    getAllSubclassesOf0(subclass, result));
        }
    }

    @Override
    public Collection<JClass> getDirectSubinterfacesOf(JClass jclass) {
        return directSubinterfaces.get(jclass);
    }

    @Override
    public Collection<JClass> getDirectImplementorsOf(JClass jclass) {
        return directImplementors.get(jclass);
    }

    @Override
    public Collection<JClass> getDirectSubclassesOf(JClass jclass) {
        return directSubclasses.get(jclass);
    }

    @Override
    public Collection<JClass> getDirectInnerClassesOf(JClass jclass) {
        return directInnerClasses.get(jclass);
    }
}
