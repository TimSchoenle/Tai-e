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
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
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

import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Predicate;

/**
 * The parts of an owner, apart from the like parts of every other object.
 * <p>
 * Two kinds of owner, by option:
 * <ul>
 * <li>{@code owner-classes}: an object of a named class or a subclass. What
 * its constructors and the application's methods ({@link ApplicationMethods})
 * on it allocate is a part of it, and so is what its parts allocate. The
 * application's methods on a part run under {@code [owner, part]}. A static
 * method of the application called by any of these runs under
 * {@code [owner, call site]}, and so does all that it calls on what it makes;
 * one that is about functions keeps the wrapped selector's contexts, which
 * tell the functions apart. The owner's own methods keep the wrapped
 * selector's contexts too, which must be the owner object for the split to
 * begin.</li>
 * <li>{@code receiver-classes}: the instance methods that a named class
 * itself declares run under the receiver object. Only what a factory makes
 * for it is a part of such an object.</li>
 * </ul>
 * For both:
 * <ul>
 * <li>{@code owner-containers} names classes, usually of libraries, by
 * prefix: their methods on a part run under {@code [owner, part]} too, a
 * static one called there under its caller's context. What a container
 * allocates (a node, an array) belongs to that one container.</li>
 * <li>{@code owner-factories} names methods as {@code class#name/number of
 * parameters}: called under a context of an owner, they run under it, and
 * what they allocate is a part of the owner.</li>
 * </ul>
 * A part has the heap context {@code [owner]}, what a container allocates
 * {@code [owner, container]}, what a static method makes
 * {@code [owner, call site]}, so a context has at most two elements, however
 * deep parts nest. Methods that no object leaves are not split.
 */
public final class OwnerSelector extends SplittingSelector {

    private static final Logger logger = LoggerFactory.getLogger(OwnerSelector.class);

    /**
     * What this selector does with a callee.
     */
    private enum Kind {
        /** Nothing. */
        OTHER,
        /** Declared by a receiver class. */
        RECEIVER,
        /** A factory. */
        FACTORY,
        /** Declared by a container class. */
        CONTAINER,
        /**
         * Any other method of the application, while there are owner classes,
         * but for the static ones that are about functions.
         */
        APPLICATION
    }

    private final ClassHierarchy hierarchy = World.get().getClassHierarchy();

    private final Predicate<JMethod> application;

    private final List<JClass> owners;

    private final List<JClass> receivers;

    private final List<String> containers;

    private final List<String> factories;

    private final LeafMethods leaves = new LeafMethods();

    private final Map<JMethod, Kind> kinds = new IdentityHashMap<>();

    private final Map<Type, Boolean> ownerTypes = Maps.newMap();

    private final Map<Type, Boolean> receiverTypes = Maps.newMap();

    /**
     * @param application whether a method is one of the application
     * @throws ConfigException if a named class or factory is not in the
     *                         program, or containers or factories are given
     *                         without an owner
     */
    public OwnerSelector(ContextSelector delegate, List<String> owners, List<String> receivers,
                         List<String> containers, List<String> factories,
                         Predicate<JMethod> application) {
        super(delegate);
        this.application = application;
        if (owners.isEmpty() && receivers.isEmpty()) {
            throw new ConfigException("owner-containers and owner-factories need"
                    + " owner-classes or receiver-classes");
        }
        this.owners = owners.stream().map(name -> classOf("owner-classes", name)).toList();
        this.receivers = receivers.stream()
                .map(name -> classOf("receiver-classes", name)).toList();
        this.containers = List.copyOf(containers);
        this.factories = List.copyOf(factories);
        if (this.containers.contains("")) {
            throw new ConfigException("owner-containers has an empty prefix");
        }
        for (String name : this.factories) {
            int split = name.indexOf('#');
            if (split <= 0 || classOf("owner-factories", name.substring(0, split))
                    .getDeclaredMethods().stream().noneMatch(m -> keyOf(m).equals(name))) {
                throw new ConfigException("owner-factories: no method " + name);
            }
        }
    }

    private JClass classOf(String option, String name) {
        JClass jclass = hierarchy.getClass(name);
        if (jclass == null) {
            throw new ConfigException(option + ": no class " + name);
        }
        return jclass;
    }

    private static String keyOf(JMethod method) {
        return method.getDeclaringClass().getName()
                + '#' + method.getName() + '/' + method.getParamCount();
    }

    private Kind kindOf(JMethod callee) {
        Kind kind = kinds.get(callee);
        if (kind == null) {
            kind = classify(callee);
            kinds.put(callee, kind);
        }
        return kind;
    }

    private Kind classify(JMethod callee) {
        if (!callee.isStatic() && receivers.contains(callee.getDeclaringClass())) {
            return Kind.RECEIVER;
        }
        if (factories.contains(keyOf(callee))) {
            return Kind.FACTORY;
        }
        String className = callee.getDeclaringClass().getName();
        Kind kind = containers.stream().anyMatch(className::startsWith) ? Kind.CONTAINER
                : !owners.isEmpty() && application.test(callee)
                && !(callee.isStatic() && FunctionSiteSelector.isAboutFunctions(callee))
                ? Kind.APPLICATION : Kind.OTHER;
        return kind == Kind.OTHER || leaves.isLeaf(callee) ? Kind.OTHER : kind;
    }

    private boolean isOwner(Object element) {
        return isOf(element, owners, ownerTypes);
    }

    private boolean isReceiver(Object element) {
        return isOf(element, receivers, receiverTypes);
    }

    private boolean isOf(Object element, List<JClass> classes, Map<Type, Boolean> known) {
        if (classes.isEmpty() || !(element instanceof Obj obj)) {
            return false;
        }
        return known.computeIfAbsent(obj.getType(), type -> type instanceof ClassType classType
                && classes.stream().anyMatch(
                c -> hierarchy.isSubclass(c, classType.getJClass())));
    }

    /**
     * @return whether the context is an owner's: {@code [owner]}, or
     * {@code [owner, part]}
     */
    private boolean isOwned(Context context) {
        return context.getLength() > 0
                && (isOwner(context.getElementAt(0)) || isReceiver(context.getElementAt(0)));
    }

    /**
     * @return whether the context is {@code [owner, call site]}
     */
    private static boolean isStaticCall(Context context) {
        return context.getLength() == 2 && context.getElementAt(1) instanceof Invoke;
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        Context caller = callSite.getContext();
        Kind kind = kindOf(callee);
        if (kind == Kind.OTHER || !isOwned(caller)) {
            return delegate.selectContext(callSite, callee);
        }
        if (kind == Kind.FACTORY || kind == Kind.CONTAINER && caller.getLength() == 2) {
            return split(callee, caller);
        }
        if (kind == Kind.APPLICATION && isOwner(caller.getElementAt(0))) {
            return split(callee, factory.append(factory.make(caller.getElementAt(0)),
                    callSite.getCallSite(), 2));
        }
        return delegate.selectContext(callSite, callee);
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        Kind kind = kindOf(callee);
        if (kind == Kind.OTHER) {
            return delegate.selectContext(callSite, recv, callee);
        }
        if (kind == Kind.RECEIVER) {
            return split(callee, factory.make(recv.getObject()));
        }
        if (kind == Kind.FACTORY && isOwned(callSite.getContext())) {
            return split(callee, callSite.getContext());
        }
        Context heap = recv.getContext();
        if (isOwned(heap) && (kind == Kind.CONTAINER || isOwner(heap.getElementAt(0)))) {
            return split(callee, heap.getLength() == 2
                    ? heap : factory.append(heap, recv.getObject(), 2));
        }
        return delegate.selectContext(callSite, recv, callee);
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        Context context = method.getContext();
        if (!(obj instanceof NewObj) || !isOwned(context)) {
            return delegate.selectHeapContext(method, obj);
        }
        Kind kind = kindOf(method.getMethod());
        if (context.getLength() == 2) {
            return switch (kind) {
                case CONTAINER -> context;
                case FACTORY, APPLICATION -> isStaticCall(context) ? context
                        : factory.make(context.getElementAt(0));
                // a method that the wrapped selector analyses under such a
                // context, as the methods of a container it keeps apart
                case RECEIVER, OTHER -> delegate.selectHeapContext(method, obj);
            };
        }
        return kind == Kind.FACTORY
                || (kind == Kind.APPLICATION || method.getMethod().isConstructor())
                && isOwner(context.getElementAt(0))
                ? context : delegate.selectHeapContext(method, obj);
    }

    /**
     * A factory's context is its caller's.
     */
    @Override
    public boolean isInstanceContextCallSiteFree() {
        return factories.isEmpty() && delegate.isInstanceContextCallSiteFree();
    }

    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return kindOf(callee) == Kind.OTHER
                && delegate.isInstanceContextReceiverFree(callSite, callee);
    }

    /**
     * None for a container's or a factory's lambda body, which would lose the
     * owner.
     */
    @Nullable
    @Override
    public Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        Kind kind = kindOf(callee);
        return kind == Kind.CONTAINER || kind == Kind.FACTORY
                ? null : delegate.selectLambdaBodyContext(creation, callee);
    }

    /**
     * Each option must split a method, and each name that splits none is
     * logged.
     */
    @Override
    public void requireEffect(String option) {
        super.requireEffect(option);
        requireEach("receiver-classes", receivers.stream().map(JClass::getName).toList(),
                name -> anySplit(m -> kindOf(m) == Kind.RECEIVER
                        && m.getDeclaringClass().getName().equals(name)));
        requireEach("owner-containers", containers, name -> anySplit(m ->
                kindOf(m) == Kind.CONTAINER && m.getDeclaringClass().getName().startsWith(name)));
        requireEach("owner-factories", factories, name -> anySplit(m -> keyOf(m).equals(name)));
        if (!owners.isEmpty() && !anySplit(m -> kindOf(m) == Kind.APPLICATION)) {
            throw new ConfigException("owner-classes splits no method of the application");
        }
    }

    private boolean anySplit(Predicate<JMethod> test) {
        return splitMethods().stream().anyMatch(test);
    }

    private static void requireEach(String option, List<String> names, Predicate<String> splits) {
        List<String> idle = names.stream().filter(splits.negate()).toList();
        if (!idle.isEmpty()) {
            logger.warn("{}: no effect of {}", option, idle);
        }
        if (!names.isEmpty() && idle.size() == names.size()) {
            throw new ConfigException(option + " splits no method of the program");
        }
    }
}
