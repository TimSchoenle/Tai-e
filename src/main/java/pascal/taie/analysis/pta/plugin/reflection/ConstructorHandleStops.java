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

package pascal.taie.analysis.pta.plugin.reflection;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.Literal;
import pascal.taie.ir.exp.MethodHandle;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.function.Supplier;
import java.util.stream.Collectors;

/**
 * The companion of option {@code reflection-dmh-no-reflective}: the stops of
 * the relay rules ({@link HeldTargets}) for holder objects that a
 * constructor method handle makes. Such an object comes from no read
 * construction, and the analysis sees no call edge for the handle's
 * invocation; without the option, the reflective edges into
 * {@code DirectMethodHandle} reach {@code Unsafe.allocateInstance}
 * ({@link HeldTargets#onAllocateInstance}), which the option cuts.
 * <p>
 * A holder's rule stops for good when its class or a subclass is the class
 * of a constructor handle made by {@code Lookup.findConstructor},
 * {@code Lookup.unreflectConstructor}, the serialization and
 * externalization constructors of {@code ReflectionFactory}, or a
 * {@code REF_newInvokeSpecial} method handle constant (an {@code ldc} or an
 * {@code invokedynamic} bootstrap method or argument) of a reached method.
 * A class object the analysis cannot name, an object at
 * {@code unreflectConstructor} that is no member object, and a call of one of
 * these methods that is not a plain call (a reflective or method handle
 * call, whose arguments the handlers do not see) stop every rule.
 * <p>
 * The plugin runs whenever the rule acts, relay rules or not, and keeps
 * two more facts of that cut path at each of these makers: the class of the
 * handle is initialized ({@code ClassObjModel}'s
 * {@code Unsafe.allocateInstance} initialized it), and a call (a maker call,
 * or the {@code invokedynamic} of a constant) of an unknown or a phantom
 * class, a constructor object that is no member object, or a constructor of
 * a phantom class, is reported as {@code allocateInstance} reported it
 * ({@link UnresolvedReflection}). An {@code ldc} constant has no call to
 * report.
 * <p>
 * Public: the solver calls the handlers reflectively.
 */
public final class ConstructorHandleStops extends AnalysisModelPlugin {

    static final String FIND_CONSTRUCTOR = "<java.lang.invoke.MethodHandles$Lookup: java.lang.invoke.MethodHandle"
            + " findConstructor(java.lang.Class,java.lang.invoke.MethodType)>";

    static final String UNREFLECT_CONSTRUCTOR = "<java.lang.invoke.MethodHandles$Lookup:"
            + " java.lang.invoke.MethodHandle unreflectConstructor(java.lang.reflect.Constructor)>";

    static final String SERIALIZATION = "<jdk.internal.reflect.ReflectionFactory: java.lang.reflect.Constructor"
            + " newConstructorForSerialization(java.lang.Class)>";

    static final String SERIALIZATION_WITH = "<jdk.internal.reflect.ReflectionFactory:"
            + " java.lang.reflect.Constructor newConstructorForSerialization(java.lang.Class,"
            + "java.lang.reflect.Constructor)>";

    static final String EXTERNALIZATION = "<jdk.internal.reflect.ReflectionFactory: java.lang.reflect.Constructor"
            + " newConstructorForExternalization(java.lang.Class)>";

    static final String SUN_SERIALIZATION = "<sun.reflect.ReflectionFactory: java.lang.reflect.Constructor"
            + " newConstructorForSerialization(java.lang.Class)>";

    static final String SUN_SERIALIZATION_WITH = "<sun.reflect.ReflectionFactory: java.lang.reflect.Constructor"
            + " newConstructorForSerialization(java.lang.Class,java.lang.reflect.Constructor)>";

    static final String SUN_EXTERNALIZATION = "<sun.reflect.ReflectionFactory: java.lang.reflect.Constructor"
            + " newConstructorForExternalization(java.lang.Class)>";

    /**
     * The relay rules, or {@code null} when there are none.
     */
    private final @Nullable HeldTargets heldTargets;

    private final HeldTargets.TargetAdder adder;

    private final MetaObjHelper helper;

    /**
     * The calls the reflection log annotates, which are not reported.
     */
    private final Set<Invoke> invokesWithLog;

    private final UnresolvedReflection unresolved;

    /**
     * The methods above that are in the world.
     */
    private final Set<JMethod> makers;

    ConstructorHandleStops(Solver solver, @Nullable HeldTargets heldTargets, HeldTargets.TargetAdder adder,
                           MetaObjHelper helper, Set<Invoke> invokesWithLog, UnresolvedReflection unresolved) {
        super(solver);
        this.heldTargets = heldTargets;
        this.adder = adder;
        this.helper = helper;
        this.invokesWithLog = invokesWithLog;
        this.unresolved = unresolved;
        makers = List.of(FIND_CONSTRUCTOR, UNREFLECT_CONSTRUCTOR, SERIALIZATION, SERIALIZATION_WITH,
                        EXTERNALIZATION, SUN_SERIALIZATION, SUN_SERIALIZATION_WITH, SUN_EXTERNALIZATION)
                .stream()
                .map(hierarchy::getMethod)
                .filter(Objects::nonNull)
                .collect(Collectors.toUnmodifiableSet());
    }

    /**
     * The class argument of {@code findConstructor} and of the
     * serialization and externalization constructors. An array or primitive
     * class makes no object of a holder class.
     */
    @InvokeHandler(signature = {FIND_CONSTRUCTOR, SERIALIZATION, SERIALIZATION_WITH, EXTERNALIZATION,
            SUN_SERIALIZATION, SUN_SERIALIZATION_WITH, SUN_EXTERNALIZATION}, argIndexes = {0})
    public void classHandle(Context context, Invoke invoke, PointsToSet classes) {
        for (CSObj obj : classes) {
            if (helper.isUnknownClass(obj) || helper.isPhantomClass(obj)) {
                report(invoke);
            }
            Type type = CSObjs.toType(obj);
            if (type instanceof ClassType classType) {
                onHandle(classType.getJClass(), invoke::toString);
            } else if (type == null && heldTargets != null) {
                heldTargets.stopAll(() -> invoke + " makes a constructor handle of " + obj.getObject()
                        + ", a class the analysis cannot name", adder);
            }
        }
    }

    @InvokeHandler(signature = UNREFLECT_CONSTRUCTOR, argIndexes = {0})
    public void unreflectConstructor(Context context, Invoke invoke, PointsToSet constructors) {
        for (CSObj obj : constructors) {
            if (!MemberObjs.isMemberObj(obj)) {
                report(invoke);
                if (heldTargets != null) {
                    heldTargets.stopAll(() -> invoke + " makes a constructor handle of " + obj.getObject()
                            + ", which is no member object", adder);
                }
            }
            MemberObjs.forEachMember(context, invoke, obj, member -> {
                if (member instanceof JMethod constructor && constructor.isConstructor()) {
                    JClass allocated = constructor.getDeclaringClass();
                    if (allocated.isPhantom()) {
                        report(invoke);
                    }
                    onHandle(allocated, invoke::toString);
                }
            });
        }
    }

    @Override
    public void onNewMethod(JMethod method) {
        for (Handle handle : constructorHandles(method.getIR())) {
            Invoke site = handle.site();
            if (site != null && handle.allocated().isPhantom()) {
                report(site);
            }
            onHandle(handle.allocated(), method::toString);
        }
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        JMethod callee = edge.getCallee().getMethod();
        if (heldTargets != null && makers.contains(callee) && !isPlain(edge, callee)) {
            heldTargets.stopAll(() -> "the " + edge.getKind() + " call " + edge.getCallSite().getCallSite()
                    + " reaches " + callee, adder);
        }
    }

    /**
     * A constructor handle of {@code allocated} is made: its class is
     * initialized, and the rules of its holder classes stop.
     *
     * @param maker where the handle is made, for the log
     */
    private void onHandle(JClass allocated, Supplier<String> maker) {
        solver.initializeClass(allocated);
        if (heldTargets != null) {
            heldTargets.onConstructorHandle(allocated, maker, adder);
        }
    }

    /**
     * Reports {@code invoke} as {@code ClassObjModel} reports an
     * {@code Unsafe.allocateInstance} call on an unknown or phantom class.
     */
    private void report(Invoke invoke) {
        if (!invokesWithLog.contains(invoke)) {
            unresolved.add(invoke);
        }
    }

    /**
     * @return whether {@code edge} is a plain call whose arguments a handler
     * above sees
     */
    private static boolean isPlain(Edge<CSCallSite, CSMethod> edge, JMethod callee) {
        Invoke call = edge.getCallSite().getCallSite();
        return !(edge instanceof ReflectiveCallEdge)
                && edge.getKind() != CallKind.OTHER && edge.getKind() != CallKind.DYNAMIC
                && !call.isDynamic()
                && call.getMethodRef().resolveNullable() == callee;
    }

    /**
     * @return the declaring classes of the {@code REF_newInvokeSpecial}
     * method handle constants of {@code ir}: {@code ldc} constants and the
     * bootstrap method handles and arguments of {@code invokedynamic}
     */
    static List<JClass> constructorHandleClasses(IR ir) {
        return constructorHandles(ir).stream().map(Handle::allocated).toList();
    }

    /**
     * A {@code REF_newInvokeSpecial} method handle constant.
     *
     * @param allocated the declaring class of its constructor
     * @param site      the {@code invokedynamic} that holds it, {@code null}
     *                  for an {@code ldc} constant
     */
    record Handle(JClass allocated, @Nullable Invoke site) {
    }

    private static List<Handle> constructorHandles(IR ir) {
        List<Handle> handles = new ArrayList<>();
        for (Stmt stmt : ir) {
            if (stmt instanceof AssignLiteral assign) {
                addConstructorHandle(assign.getRValue(), null, handles);
            } else if (stmt instanceof Invoke invoke && invoke.getInvokeExp() instanceof InvokeDynamic indy) {
                addConstructorHandle(indy.getBootstrapMethodHandle(), invoke, handles);
                for (Literal arg : indy.getBootstrapArgs()) {
                    addConstructorHandle(arg, invoke, handles);
                }
            }
        }
        return handles;
    }

    private static void addConstructorHandle(Literal literal, @Nullable Invoke site, List<Handle> handles) {
        if (literal instanceof MethodHandle handle && handle.getKind() == MethodHandle.Kind.REF_newInvokeSpecial) {
            handles.add(new Handle(handle.getMethodRef().getDeclaringClass(), site));
        }
    }
}
