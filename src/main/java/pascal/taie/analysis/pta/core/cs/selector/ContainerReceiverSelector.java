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

package pascal.taie.analysis.pta.core.cs.selector;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.ContextFactory;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;

import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;

/**
 * Contexts by the owning container for the methods of the JDK's container
 * classes (pta option {@code container-receiver-contexts}), the contexts of
 * the wrapped selector for every other method.
 * <p>
 * A container class is a class of package {@code java.util} or one of its
 * subpackages that is a subtype of {@code java.util.Collection},
 * {@code java.util.Map} or {@code java.util.Dictionary}, or is
 * {@code java.util.Collections} or {@code java.util.Arrays}, or is nested
 * (at any depth) in a container class: the collection classes of
 * {@link pascal.taie.analysis.pta.toolkit.CollectionMethods} within the
 * JDK, read from the class hierarchy. The nested classes take in a
 * container's nodes, entries, views and iterators.
 * <p>
 * The owner of a context-sensitive object is its heap context if the object
 * was allocated in a method of a container class under a context that is
 * not empty (the node, array, view or iterator of a container); otherwise
 * the object itself. The rules:
 * <ul>
 * <li>an instance method of a container class is analysed under the owner
 * of its receiver, a context of one element;</li>
 * <li>a static method of a container class called from a method of a
 * container class takes its caller's context, and the empty context when
 * called from any other method;</li>
 * <li>an object allocated in a method of a container class gets the last
 * element of its method's context as its heap context (none for the empty
 * context);</li>
 * <li>everything else is the wrapped selector's.</li>
 * </ul>
 * So the internals of one container (its backing arrays, nodes, entries,
 * views and their iterators) share the container's context, and two
 * containers allocated at different sites no longer merge their elements,
 * where a selector that puts the JDK under the empty context merges all of
 * them. A context only splits the analysis of a method: the result holds
 * every fact of a real execution as under any selector.
 * <p>
 * The contexts this selector adds hold container objects only: an owner is
 * an object or the owner of the method that allocated it, and the context
 * of a container method is an owner or, for a static one, the context of a
 * container method. A lambda creation context ({@link
 * #selectLambdaBodyContext}) never reaches them, and the wrapped selector
 * keeps its contexts and heap contexts for every method and object outside
 * the container classes. Contexts come from the wrapped selector's
 * {@link TrieContext} factory, whose empty context is shared, so the two
 * selectors' contexts compare by identity as one factory's.
 * <p>
 * Option {@code container-receiver-classes} names the owners: only an object
 * of a named class or of one of its subclasses (also one outside the JDK)
 * is an owner then, and only if a method of the application class path
 * ({@link ApplicationMethods}) allocates it or the wrapped selector gave it a heap context: the containers that libraries
 * make for themselves stay together. The rules above hold for the container methods that run
 * on an owner or on an object an owner's methods allocated, whichever
 * container class declares them ({@code AbstractCollection.addAll} on an
 * {@code ArrayList} too), and for the static container methods they call;
 * every other container method and object is the wrapped selector's. Where
 * the wrapped selector analyses such a call under a context that does not
 * read the receiver (its call site), that context stays: a method that runs
 * the function it is handed keeps the functions of its callers apart. So
 * each call has the wrapped selector's context or splits it by owner. An
 * owner to which the wrapped selector gave a heap context (one object per
 * call of a maker, {@link MakerSiteSelector}) keeps it: the last element of
 * the heap context stands before the owner, so its context has two elements.
 * <p>
 * Option {@code container-receiver-shared} names objects of the named classes
 * that are no owners nevertheless ({@link ContainerPlaces}).
 * <p>
 * Option {@code container-receiver-owners} names, by their places, objects
 * that are owners beside those of the named classes: of whatever container
 * class, and also those that libraries make for themselves. It also names
 * calls of static container methods ({@code Map.of}, a builder's maker): such
 * a call is an owner itself. The method runs under the call site, what is
 * allocated there in container methods belongs to it, and so on through the
 * builders, arrays, nodes, views and iterators. If the class of a line is
 * outside {@code java.util}, every class of its package is a container class:
 * the helpers of a library's collections hand their contents on too, and only
 * those that an owner reaches get a context. {@code java.util.Optional} is a
 * container class if a line names it, else not. An instance method of it that
 * makes another one ({@code map}) is a maker like a static method: its calls
 * can be listed too, and a listed call has the call site as context whatever
 * its receivers are. The one empty object that all share can be listed as an
 * allocation. What a call that is not listed makes out of it does not belong
 * to it: the constructor of the new one runs on both then, and the empty one
 * would get the values of all such calls.
 * <p>
 * Option {@code container-receiver-immutable} makes
 * {@code java.util.ImmutableCollections} a container class too. It is neither
 * a collection nor nested in one, only the lists, sets and maps nested in it
 * are. {@code List.copyOf} and {@code List.of} with three or more elements
 * make their lists in its static methods, which take the context of a listed
 * call only as methods of a container class. Their other callers keep the
 * wrapped selector's context. The empty list that all share is listed beside
 * such calls for the same reason as the empty {@code Optional}.
 */
public final class ContainerReceiverSelector implements ContextSelector {

    /**
     * Bases of the container classes: their subtypes in the JDK's
     * {@code java.util} packages are container classes.
     */
    private static final List<String> BASES = List.of(
            "java.util.Collection", "java.util.Map", "java.util.Dictionary");

    /**
     * Utility classes of the containers, container classes themselves.
     */
    private static final List<String> UTILITIES = List.of(
            "java.util.Collections", "java.util.Arrays");

    /**
     * The option that makes {@link #IMMUTABLE} a container class.
     */
    public static final String IMMUTABLE_OPTION = "container-receiver-immutable";

    /**
     * The class whose static methods make the JDK's immutable lists.
     */
    private static final String IMMUTABLE = "java.util.ImmutableCollections";

    /**
     * Classes that hold one value and are container classes only if a line of
     * {@code container-receiver-owners} names them.
     */
    static final Set<String> WRAPPERS = Set.of("java.util.Optional");

    private static final String PACKAGE_PREFIX = "java.util.";

    private final ContextSelector delegate;

    private final ContextFactory<Object> factory;

    private final ClassHierarchy hierarchy;

    private final Predicate<JMethod> application;

    private final List<JClass> bases;

    /**
     * Whether {@link #IMMUTABLE} is a container class.
     */
    private final boolean immutable;

    /**
     * The answer for each class asked so far (the world may add classes
     * while the analysis runs, so the answer is resolved per class when it
     * is first asked).
     */
    private final Map<JClass, Boolean> containers = Maps.newMap();

    /**
     * The named owner classes, empty when every container is an owner.
     */
    private final List<JClass> owners;

    /**
     * The objects of the named classes that are no owners, {@code null} if
     * there are none.
     */
    private final @Nullable ContainerPlaces shared;

    /**
     * Whether {@link #shared} names the object, for each one asked so far.
     */
    private final Map<CSObj, Boolean> isShared = Maps.newMap();

    /**
     * The objects and calls that are owners whatever their class, {@code null}
     * if there are none.
     */
    private final @Nullable ContainerPlaces listed;

    /**
     * The packages outside {@code java.util} of the classes of {@link #listed}.
     */
    private final Set<String> packages;

    /**
     * The classes of {@link #WRAPPERS} that {@link #listed} names.
     */
    private final Set<String> wrappers;

    /**
     * Whether {@link #listed} names the object, for each one asked so far.
     */
    private final Map<Obj, Boolean> listedObjects = Maps.newMap();

    /**
     * Whether {@link #listed} names the call, for each one asked so far.
     */
    private final Map<Invoke, Boolean> listedCalls = Maps.newMap();

    /**
     * Whether an object of the type is an owner, for each type asked so far.
     */
    private final Map<Type, Boolean> ownerTypes = Maps.newMap();

    /**
     * The selector under which every container is an owner.
     *
     * @param delegate  the selector of every method and object outside the
     *                  container classes
     * @param hierarchy the class hierarchy of the analysed program
     * @throws IllegalArgumentException if the delegate's empty context is
     *                                  not that of a {@link TrieContext}
     *                                  factory
     */
    public ContainerReceiverSelector(ContextSelector delegate, ClassHierarchy hierarchy) {
        this(delegate, hierarchy, List.of(), method -> true, null, null, false);
    }

    /**
     * @param delegate   the selector of every method and object that belongs
     *                   to no owner
     * @param hierarchy  the class hierarchy of the analysed program
     * @param ownerNames the names of the owner classes, whose subclasses are
     *                   owner classes too; empty: every container is an owner
     * @param application whether a method is one of the application, whose
     *                   objects of a named class are owners; without names
     *                   it is not asked
     * @param shared     the objects of the named classes that are no owners
     * @param listed     further owners; only with names, and checked by
     *                   {@link #requirePlaces()}
     * @param immutable  whether {@code java.util.ImmutableCollections} is a
     *                   container class
     * @throws ConfigException          if a named class is not a container
     *                                  class of the analysed program, or
     *                                  {@code immutable} is asked for where
     *                                  that class is missing: it would
     *                                  change nothing
     * @throws IllegalArgumentException if the delegate's empty context is
     *                                  not that of a {@link TrieContext}
     *                                  factory
     */
    public ContainerReceiverSelector(ContextSelector delegate, ClassHierarchy hierarchy,
                                     List<String> ownerNames,
                                     Predicate<JMethod> application,
                                     @Nullable ContainerPlaces shared,
                                     @Nullable ContainerPlaces listed,
                                     boolean immutable) {
        this.delegate = delegate;
        this.factory = TrieContext.Factory.sharing(delegate.getEmptyContext());
        this.hierarchy = hierarchy;
        this.application = application;
        this.shared = shared;
        this.listed = listed;
        this.immutable = immutable;
        if (immutable && hierarchy.getJREClass(IMMUTABLE) == null) {
            throw new ConfigException(IMMUTABLE_OPTION + ": the analysed program has no "
                    + IMMUTABLE);
        }
        Set<String> listedClasses = listed == null ? Set.of() : listed.classNames();
        this.packages = listedClasses.stream()
                .filter(name -> !name.startsWith(PACKAGE_PREFIX))
                .map(ContainerReceiverSelector::packageOf)
                .collect(Collectors.toUnmodifiableSet());
        this.wrappers = listedClasses.stream().filter(WRAPPERS::contains)
                .collect(Collectors.toUnmodifiableSet());
        this.bases = BASES.stream()
                .map(hierarchy::getJREClass)
                .filter(Objects::nonNull)
                .toList();
        this.owners = ownerNames.stream().map(this::ownerClass).toList();
    }

    /**
     * Refuses a list of further owners with a line that names no container of
     * a library class. To be called once, after the start of all plugins: it
     * builds the IR of the methods the lines name, which releases the class
     * files of their classes ({@link JClass#releaseClassSource()}), and the
     * start reads class files.
     *
     * @throws ConfigException if there is such a line
     */
    public void requirePlaces() {
        if (listed != null) {
            listed.requirePlaces(hierarchy);
            listed.classNames().forEach(this::requireLibraryContainer);
        }
    }

    private static String packageOf(String className) {
        return className.substring(0, className.lastIndexOf('.') + 1);
    }

    /**
     * A class of the application, or one of the JRE outside {@code java.util},
     * would make its whole package a package of containers.
     */
    private void requireLibraryContainer(String name) {
        JClass listedClass = Objects.requireNonNull(hierarchy.getClass(name));
        if (!isContainerClass(listedClass)
                || !name.startsWith(PACKAGE_PREFIX) && !listedClass.isApplication()
                || listedClass.getDeclaredMethods().stream().anyMatch(application)) {
            throw new ConfigException(ContainerPlaces.OWNERS + ": " + name
                    + " is no container class of a library");
        }
    }

    private JClass ownerClass(String name) {
        JClass owner = hierarchy.getJREClass(name);
        if (owner == null || !isContainerClass(owner)) {
            throw new ConfigException("container-receiver-classes: " + name
                    + " is no container class of the analysed program");
        }
        return owner;
    }

    /**
     * @param jclass a class
     * @return whether {@code jclass} is a container class
     */
    boolean isContainerClass(JClass jclass) {
        Boolean answer = containers.get(jclass);
        if (answer == null) {
            answer = classify(jclass);
            containers.put(jclass, answer);
        }
        return answer;
    }

    private boolean classify(JClass jclass) {
        if (!jclass.getName().startsWith(PACKAGE_PREFIX)) {
            return packages.contains(packageOf(jclass.getName()));
        }
        if (UTILITIES.contains(jclass.getName()) || wrappers.contains(jclass.getName())
                || immutable && jclass.getName().equals(IMMUTABLE)) {
            return true;
        }
        for (JClass base : bases) {
            if (hierarchy.isSubclass(base, jclass)) {
                return true;
            }
        }
        JClass outer = jclass.getOuterClass();
        return outer != null && isContainerClass(outer);
    }

    private boolean isContainerMethod(JMethod method) {
        return isContainerClass(method.getDeclaringClass());
    }

    /**
     * @return whether {@code obj} was allocated in a method of a container
     * class
     */
    private boolean isContainerAllocated(Obj obj) {
        return obj instanceof NewObj
                && obj.getContainerMethod().filter(this::isContainerMethod).isPresent();
    }

    /**
     * @return whether an object of {@code type} is an owner
     */
    private boolean isOwnerType(Type type) {
        if (owners.isEmpty()) {
            return true;
        }
        Boolean answer = ownerTypes.get(type);
        if (answer == null) {
            answer = type instanceof ClassType classType && owners.stream().anyMatch(
                    owner -> hierarchy.isSubclass(owner, classType.getJClass()));
            ownerTypes.put(type, answer);
        }
        return answer;
    }

    /**
     * @return whether {@code obj} under {@code heapContext} is an owner
     */
    private boolean isOwner(Context heapContext, Obj obj) {
        return owners.isEmpty() || isOwnerType(obj.getType())
                && (heapContext.getLength() > 0 || isApplicationAllocated(obj))
                || isListed(obj);
    }

    private boolean isListed(Obj obj) {
        return listed != null
                && listedObjects.computeIfAbsent(obj, listed::containsAllocation);
    }

    private boolean isListed(Invoke call) {
        return listed != null && !call.isDynamic()
                && (call.isStatic() || isWrapperCall(call))
                && listedCalls.computeIfAbsent(call, listed::containsCall);
    }

    private boolean isWrapperCall(Invoke call) {
        return !wrappers.isEmpty()
                && wrappers.contains(call.getMethodRef().getDeclaringClass().getName());
    }

    private boolean isApplicationAllocated(Obj obj) {
        return obj.getContainerMethod().filter(application).isPresent();
    }

    /**
     * With named owners, the wrapped selector gives contexts to container
     * methods too, so a context tells by its last element whether it is an
     * owner.
     *
     * @return whether {@code context} ends with an owner
     */
    private boolean endsWithOwner(Context context) {
        int length = context.getLength();
        if (length == 0 || owners.isEmpty()) {
            return length > 0;
        }
        Object last = context.getElementAt(length - 1);
        return last instanceof Obj obj
                && (isOwnerType(obj.getType()) && (length > 1 || isApplicationAllocated(obj))
                || isListed(obj))
                || last instanceof Invoke call && isListed(call);
    }

    /**
     * @return whether what {@code method} makes under {@code context}, itself
     * or in a static method, belongs to the owner at the end of the context
     */
    private boolean makesForOwner(Context context, JMethod method) {
        return endsWithOwner(context) && isContainerMethod(method)
                && !(wrappers.contains(method.getDeclaringClass().getName())
                && context.getElementAt(context.getLength() - 1) instanceof Obj);
    }

    /**
     * @return the owner of {@code recv} as a context of one element (two if
     * a named or listed owner has a heap context), {@code null} if it has none
     */
    @Nullable
    private Context ownerOf(CSObj recv) {
        Context heapContext = recv.getContext();
        if (endsWithOwner(heapContext) && isContainerAllocated(recv.getObject())) {
            return factory.makeLastK(heapContext, ownerLength());
        }
        return isOwner(heapContext, recv.getObject()) && !isShared(recv)
                ? factory.append(heapContext, recv.getObject(), ownerLength()) : null;
    }

    private boolean isShared(CSObj owner) {
        return shared != null && isShared.computeIfAbsent(owner,
                obj -> shared.contains(obj.getContext(), obj.getObject()));
    }

    /**
     * @return the most elements of an owner's context
     */
    private int ownerLength() {
        return owners.isEmpty() ? 1 : 2;
    }

    @Override
    public Context getEmptyContext() {
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        if (isContainerMethod(callee)) {
            if (makesForOwner(callSite.getContext(), callSite.getCallSite().getContainer())) {
                return callSite.getContext();
            }
            if (isListed(callSite.getCallSite())) {
                return factory.make(callSite.getCallSite());
            }
            if (owners.isEmpty()) {
                return getEmptyContext();
            }
        }
        return delegate.selectContext(callSite, callee);
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        if (!isContainerMethod(callee)) {
            return delegate.selectContext(callSite, recv, callee);
        }
        if (isListed(callSite.getCallSite())) {
            return factory.make(callSite.getCallSite());
        }
        Context owner = ownerOf(recv);
        if (owner == null || !owners.isEmpty()
                && delegate.isInstanceContextReceiverFree(callSite, callee)) {
            Context wrapped = delegate.selectContext(callSite, recv, callee);
            if (owner == null || wrapped.getLength() > 0) {
                return wrapped;
            }
        }
        return owner;
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        return isContainerAllocated(obj)
                && (owners.isEmpty() || makesForOwner(method.getContext(), method.getMethod()))
                ? factory.makeLastK(method.getContext(), ownerLength())
                : delegate.selectHeapContext(method, obj);
    }

    /**
     * The owner of a receiver reads the receiver alone, so the call site
     * matters when it does to the delegate, and where instance calls can be
     * listed.
     */
    @Override
    public boolean isInstanceContextCallSiteFree() {
        return wrappers.isEmpty() && delegate.isInstanceContextCallSiteFree();
    }

    /**
     * A container method's context is the owner of its receiver, or the
     * delegate's where the receiver has none; any other callee's is the
     * delegate's.
     */
    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return !isContainerMethod(callee)
                && delegate.isInstanceContextReceiverFree(callSite, callee);
    }

    /**
     * Never for a container method (its owner context holds every object of
     * the container), nor for a receiver allocated in a container method:
     * its abstract object has CS objects under heap contexts this selector
     * chose, which the delegate's answer does not know of.
     */
    @Override
    public boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                  JMethod callee) {
        return !isContainerMethod(callee)
                && !isContainerAllocated(recv.getObject())
                && delegate.isInstanceContextReceiverExact(callSite, recv, callee);
    }

    /**
     * None for a container method, which keeps the rules above; any other
     * body's is the delegate's.
     */
    @Nullable
    @Override
    public Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return isContainerMethod(callee)
                ? null
                : delegate.selectLambdaBodyContext(creation, callee);
    }
}
