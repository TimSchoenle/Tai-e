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
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;

import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;

/**
 * What {@code Stream.collect} gives back, apart per call (pta option
 * {@code collect-site-contexts}). The JDK keeps the container of a
 * collection in one field of one class, which every call of {@code collect}
 * fills and reads, and all collectors pass through one constructor. So each
 * call gives back what any call collected into. Here:
 * <ul>
 * <li>a static method that returns a {@code Collector}, of
 * {@code Collectors} or {@code Collector} itself, is analysed under the call
 * that makes the collector, a context of one element; called from another
 * such method, under its caller's. The collector it allocates has that
 * context as heap context, and its constructor runs under it and the
 * collector;</li>
 * <li>{@code collect} on a stream of the JDK, called from the application, is
 * analysed under its call site. That context stays with what the call makes
 * for itself: the operation, its sink, and the tasks of a parallel stream,
 * whose methods run under the context of their receiver;</li>
 * <li>a collector of the JDK is asked for its functions under the context of
 * the method that asks, if that is one of the above.</li>
 * </ul>
 * Everything else has the wrapped selector's context and is shared as before:
 * the stream with its elements, collectors of other classes, the bodies of a
 * collector's functions, streams of other libraries, and {@code collect}
 * called by a library or through a method reference. A context only splits the
 * analysis of a method: no call or object is left out for a collector or a
 * path this class does not know.
 * <p>
 * A context of this selector is one call site of {@code collect} or of a
 * method that makes a collector, for a constructor with the collector behind
 * it, so there are no more contexts than those.
 */
public final class CollectSiteSelector extends SplittingSelector {

    /**
     * The name of the option of the pointer analysis.
     */
    public static final String OPTION = "collect-site-contexts";

    private static final String PACKAGE = "java.util.stream.";

    private static final String COLLECTOR = PACKAGE + "Collector";

    private static final Set<String> MAKER_CLASSES = Set.of(COLLECTOR, PACKAGE + "Collectors");

    private static final String COLLECTOR_IMPL = PACKAGE + "Collectors$CollectorImpl";

    private static final String OPERATIONS = PACKAGE + "ReduceOps";

    private static final String TASK = PACKAGE + "AbstractTask";

    private static final String FORK_JOIN_TASK = "java.util.concurrent.ForkJoinTask";

    private static final String COLLECT = "collect";

    /**
     * The longest context: a maker may make a second collector for the first
     * one, so a constructor runs under the call and the collector.
     */
    private static final int COLLECTOR_LENGTH = 2;

    private static final Set<String> HANDS_OPERATION_ON = Set.of("evaluate", "wrapAndCopyInto");

    /**
     * The part a method has in a collection.
     */
    private enum Role {
        /**
         * None.
         */
        NONE,
        /**
         * A static method that gives a collector.
         */
        MAKER,
        /**
         * An instance method or a constructor of the JDK's collector.
         */
        COLLECTOR,
        /**
         * {@code collect} itself.
         */
        COLLECT,
        /**
         * A static method that makes the operation of a collection.
         */
        OPERATION_MAKER,
        /**
         * A method of the stream that hands the operation on.
         */
        EVALUATION,
        /**
         * A method of an operation, a sink or a task.
         */
        PART
    }

    private final Predicate<JMethod> application;

    private final Map<JMethod, Role> roles = new IdentityHashMap<>();

    /**
     * @param delegate    the selector of every other call
     * @param application whether a method is one of the application, whose
     *                    calls of {@code collect} are split
     */
    public CollectSiteSelector(ContextSelector delegate, Predicate<JMethod> application) {
        super(delegate);
        this.application = application;
    }

    private Role roleOf(JMethod method) {
        return roles.computeIfAbsent(method, CollectSiteSelector::classify);
    }

    private static Role classify(JMethod method) {
        String name = method.getDeclaringClass().getName();
        if (method.isStatic()) {
            if (MAKER_CLASSES.contains(name) && isNamed(method.getReturnType(), COLLECTOR)) {
                return Role.MAKER;
            }
            return name.equals(OPERATIONS) && method.getName().equals("makeRef")
                    ? Role.OPERATION_MAKER : Role.NONE;
        }
        if (name.equals(COLLECTOR_IMPL)) {
            return Role.COLLECTOR;
        }
        if (name.startsWith(OPERATIONS + "$") || name.equals(TASK)
                || name.equals(FORK_JOIN_TASK)
                && method.getReturnType() instanceof ReferenceType) {
            return Role.PART;
        }
        if (name.equals(PACKAGE + "ReferencePipeline") && method.getName().equals(COLLECT)) {
            return Role.COLLECT;
        }
        return name.equals(PACKAGE + "AbstractPipeline")
                && HANDS_OPERATION_ON.contains(method.getName()) ? Role.EVALUATION : Role.NONE;
    }

    private static boolean isNamed(Type type, String name) {
        return type instanceof ClassType && type.getName().equals(name);
    }

    private static boolean isCollectCall(Invoke call) {
        return !call.isDynamic() && !call.isStatic()
                && call.getMethodRef().getName().equals(COLLECT);
    }

    /**
     * @return whether {@code context} is a call of {@code collect}. Another
     * selector may choose the same one; the rules are the same then, so they
     * do not depend on which of them comes first.
     */
    private static boolean isCollection(Context context) {
        return context.getLength() == 1
                && context.getElementAt(0) instanceof Invoke call && isCollectCall(call);
    }

    /**
     * @return whether {@code context} is a call that makes a collector
     */
    private static boolean isMaking(Context context) {
        return context.getLength() == 1
                && context.getElementAt(0) instanceof Invoke call
                && !call.isDynamic() && call.isStatic()
                && isNamed(call.getMethodRef().getReturnType(), COLLECTOR);
    }

    /**
     * @return whether the caller runs for the one collection, or makes the
     * one collector, that is its context
     */
    private boolean handsOn(CSCallSite callSite) {
        Context context = callSite.getContext();
        return switch (roleOf(callSite.getCallSite().getContainer())) {
            case NONE, COLLECTOR -> false;
            case MAKER -> isMaking(context);
            case COLLECT, OPERATION_MAKER, EVALUATION, PART -> isCollection(context);
        };
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        Role role = roleOf(callee);
        if (role == Role.MAKER && !callSite.getCallSite().isDynamic()) {
            return split(callee, isMaking(callSite.getContext()) && handsOn(callSite)
                    ? callSite.getContext() : factory.make(callSite.getCallSite()));
        }
        return role == Role.OPERATION_MAKER && handsOn(callSite)
                ? split(callee, callSite.getContext())
                : delegate.selectContext(callSite, callee);
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        Context own = ownContext(callSite, recv, callee);
        return own == null ? delegate.selectContext(callSite, recv, callee) : split(callee, own);
    }

    private @Nullable Context ownContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return switch (roleOf(callee)) {
            case COLLECT -> isCollectCall(callSite.getCallSite())
                    && application.test(callSite.getCallSite().getContainer())
                    ? factory.make(callSite.getCallSite()) : null;
            case EVALUATION -> handsOn(callSite) ? callSite.getContext() : null;
            case PART -> isCollection(recv.getContext()) && isPart(recv.getObject())
                    ? recv.getContext() : null;
            case COLLECTOR -> {
                if (callee.isConstructor()) {
                    yield isMaking(recv.getContext()) ? factory.append(
                            recv.getContext(), recv.getObject(), COLLECTOR_LENGTH) : null;
                }
                yield handsOn(callSite) ? callSite.getContext() : null;
            }
            case NONE, MAKER, OPERATION_MAKER -> null;
        };
    }

    /**
     * @return whether {@code obj} is an operation, a sink or a task that a
     * method with a part in a collection allocates
     */
    private boolean isPart(Obj obj) {
        return obj instanceof NewObj && obj.getType() instanceof ClassType type
                && type.getName().startsWith(OPERATIONS + "$")
                && obj.getContainerMethod().map(this::roleOf)
                .filter(role -> role == Role.OPERATION_MAKER || role == Role.PART).isPresent();
    }

    private boolean isMadeCollector(Obj obj) {
        return obj instanceof NewObj && isNamed(obj.getType(), COLLECTOR_IMPL)
                && obj.getContainerMethod().map(this::roleOf)
                .filter(role -> role == Role.MAKER).isPresent();
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        Context context = method.getContext();
        return isCollection(context) && isPart(obj) || isMaking(context) && isMadeCollector(obj)
                ? context : delegate.selectHeapContext(method, obj);
    }

    @Override
    public boolean isInstanceContextCallSiteFree() {
        return false;
    }

    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return roleOf(callee) == Role.NONE
                && delegate.isInstanceContextReceiverFree(callSite, callee);
    }
}
