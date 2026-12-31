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

package pascal.taie.analysis.pta.core.solver;

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MergedArrayObjs;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.Literal;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

/**
 * Option {@code array-returns-by-argument}: what a call gets back from a body
 * that serves the callers of many array types. Two kinds of call are
 * answered here instead of by the return of the body ({@link ReturnGate});
 * the body is analysed as before.
 * <ul>
 * <li>A body that returns only arrays of the run-time type of one argument
 * ({@link ArrayReturnBodies}): the result takes those of the returned
 * arrays whose type an array of that argument has at this call. The others
 * come from the arguments of other calls, and no run of this call returns
 * them.</li>
 * <li>{@code Arrays.copyOf} and {@code copyOfRange} with a class constant
 * {@code X[].class} as the new type: the result is one new array of type
 * {@code X[]} per call site and context, with the elements of the copied
 * arrays that an {@code X[]} takes.</li>
 * </ul>
 * A merged array object ({@link MergedArrayObjs}) stands for arrays of many
 * types, never for {@code Object[]} (the merge keeps that one apart, option
 * {@code reflective-array-merge-alone}, which this option needs beside a
 * merge). As an argument it lets every returned array pass; as a returned
 * array it passes when the argument has a type besides {@code Object[]}.
 */
public final class ArrayReturnTypes implements Plugin, ReturnGate {

    public static final String OPTION = "array-returns-by-argument";

    private static final Logger logger = LogManager.getLogger(ArrayReturnTypes.class);

    private static final Descriptor COPY_DESC = () -> "ArrayCopyOfConstantType";

    /**
     * A call answered by the types of an argument.
     */
    private static final class TypedCall {

        private final CSVar result;

        private final List<CSVar> returned;

        private final Set<Type> types = Sets.newSet();

        private boolean anyType;

        private TypedCall(CSVar result, List<CSVar> returned) {
            this.result = result;
            this.returned = returned;
        }
    }

    private final Solver solver;

    private final CSManager csManager;

    private final ArrayType objectArray;

    private final ArrayReturnBodies bodies = new ArrayReturnBodies();

    /**
     * Whether the solver itself hands the argument on for a body that returns
     * its parameter unchanged, which is more exact.
     */
    private final boolean passesIdentities;

    /**
     * The type of the new array by call, empty where the class is no constant.
     */
    private final Map<Invoke, Optional<ArrayType>> constants = Maps.newMap();

    private final Map<CSVar, List<TypedCall>> byArgument = Maps.newMap();

    private final Map<CSVar, List<TypedCall>> byReturn = Maps.newMap();

    /**
     * The new arrays that get the elements of the arrays of a variable.
     */
    private final Map<CSVar, List<CSObj>> copies = Maps.newMap();

    private final Set<CSCallSite> copying = Sets.newSet();

    private int typedCalls;

    private ArrayReturnTypes(Solver solver) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.objectArray = solver.getTypeSystem().getArrayType(solver.getTypeSystem().objectType(), 1);
        this.passesIdentities = !"none".equals(solver.getOptions().getString("identity-call-passthrough"));
    }

    /**
     * @return the plugin, installed as return gate, or {@code null} when the
     * option is off
     * @throws ConfigException if merged arrays may stand for {@code Object[]}
     */
    public static @Nullable ArrayReturnTypes install(Solver solver) {
        if (!solver.getOptions().getBoolean(OPTION)) {
            return null;
        }
        if (solver.getOptions().getInt("reflective-array-merge") >= 0
                && !solver.getOptions().getBoolean("reflective-array-merge-alone")) {
            throw new ConfigException(OPTION + " needs reflective-array-merge-alone beside reflective-array-merge");
        }
        ArrayReturnTypes plugin = new ArrayReturnTypes(solver);
        solver.setReturnGate(plugin);
        return plugin;
    }

    @Override
    public boolean holds(CSCallSite site, JMethod callee) {
        Invoke invoke = site.getCallSite();
        return covers(invoke) && (constantType(invoke, callee) != null
                || paramOf(invoke, callee) != ArrayReturnBodies.NONE);
    }

    @Override
    public boolean covers(Invoke invoke) {
        return !invoke.isDynamic()
                && ArrayReturnBodies.isReferenceArray(invoke.getMethodRef().getReturnType())
                && invoke.getMethodRef().getParameterTypes().stream()
                .anyMatch(ArrayReturnBodies::isReferenceArray);
    }

    private int paramOf(Invoke invoke, JMethod callee) {
        if (invoke.getInvokeExp().getArgCount() != callee.getParamCount()
                || passesIdentities && IdentityReturns.paramOf(callee) != IdentityReturns.NONE) {
            return ArrayReturnBodies.NONE;
        }
        return bodies.paramOf(callee);
    }

    private @Nullable ArrayType constantType(Invoke invoke, JMethod callee) {
        return ArrayReturnBodies.isTypedCopy(callee)
                ? constants.computeIfAbsent(invoke, ArrayReturnTypes::readConstant).orElse(null) : null;
    }

    /**
     * @return the array type {@code X[]} when the class argument of the
     * typed copy is the constant {@code X[].class} and nothing else
     */
    private static Optional<ArrayType> readConstant(Invoke invoke) {
        List<Var> args = invoke.getInvokeExp().getArgs();
        Var asked = args.get(args.size() - 1);
        Literal literal = null;
        if (asked.isConst()) {
            literal = asked.getConstValue();
        } else if (!invoke.getContainer().getIR().getParams().contains(asked)) {
            for (Stmt stmt : invoke.getContainer().getIR()) {
                if (stmt.getDef().orElse(null) == asked) {
                    if (literal != null || !(stmt instanceof AssignLiteral assign)) {
                        return Optional.empty();
                    }
                    literal = assign.getRValue();
                }
            }
        }
        return literal instanceof ClassLiteral of && ArrayReturnBodies.isReferenceArray(of.getTypeValue())
                ? Optional.of((ArrayType) of.getTypeValue()) : Optional.empty();
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        CSCallSite site = edge.getCallSite();
        JMethod callee = edge.getCallee().getMethod();
        Invoke invoke = site.getCallSite();
        Var result = invoke.isDynamic() ? null : invoke.getResult();
        if (result == null || edge.getKind() == CallKind.OTHER || !holds(site, callee)) {
            return;
        }
        Context context = site.getContext();
        CSVar to = csManager.getCSVar(context, result);
        InvokeExp exp = invoke.getInvokeExp();
        ArrayType constant = constantType(invoke, callee);
        if (constant != null) {
            if (copying.add(site)) {
                CSObj copy = csManager.getCSObj(context, solver.getHeapModel().getMockObj(
                        COPY_DESC, invoke, constant, invoke.getContainer()));
                CSVar from = csManager.getCSVar(context, exp.getArg(0));
                copies.computeIfAbsent(from, v -> new ArrayList<>()).add(copy);
                solver.addPointsTo(to, copy);
                copyElements(copy, solver.getPointsToSetOf(from));
            }
            return;
        }
        List<CSVar> returned = callee.getIR().getReturnVars().stream()
                .map(var -> csManager.getCSVar(edge.getCallee().getContext(), var)).toList();
        TypedCall call = new TypedCall(to, returned);
        ++typedCalls;
        CSVar argument = csManager.getCSVar(context, exp.getArg(paramOf(invoke, callee)));
        byArgument.computeIfAbsent(argument, v -> new ArrayList<>()).add(call);
        returned.forEach(var -> byReturn.computeIfAbsent(var, v -> new ArrayList<>()).add(call));
        onArgument(call, solver.getPointsToSetOf(argument));
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        List<CSObj> targets = copies.get(csVar);
        if (targets != null) {
            targets.forEach(copy -> copyElements(copy, pts));
        }
        List<TypedCall> asking = byArgument.get(csVar);
        if (asking != null) {
            asking.forEach(call -> onArgument(call, pts));
        }
        List<TypedCall> answered = byReturn.get(csVar);
        if (answered != null) {
            answered.forEach(call -> give(call, pts));
        }
    }

    private void copyElements(CSObj copy, PointsToSet sources) {
        Type element = ((ArrayType) copy.getObject().getType()).elementType();
        for (CSObj source : sources) {
            if (source.getObject().isFunctional()
                    && ArrayReturnBodies.isReferenceArray(source.getObject().getType())) {
                solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, csManager.getArrayIndex(source),
                        csManager.getArrayIndex(copy)), element);
            }
        }
    }

    /**
     * Gives the call the arrays returned so far again when its argument gets
     * an array of a type it did not have.
     */
    private void onArgument(TypedCall call, PointsToSet arrays) {
        boolean more = false;
        for (CSObj array : arrays) {
            if (MergedArrayObjs.isMerged(array.getObject())) {
                more |= !call.anyType;
                call.anyType = true;
            } else {
                more |= call.types.add(array.getObject().getType());
            }
        }
        if (more) {
            call.returned.forEach(var -> give(call, solver.getPointsToSetOf(var)));
        }
    }

    private void give(TypedCall call, PointsToSet returned) {
        PointsToSet passing = solver.makePointsToSet();
        for (CSObj array : returned) {
            if (passes(call, array)) {
                passing.addObject(array);
            }
        }
        if (!passing.isEmpty()) {
            solver.addPointsTo(call.result, passing);
        }
    }

    private boolean passes(TypedCall call, CSObj array) {
        if (call.anyType) {
            return true;
        }
        if (MergedArrayObjs.isMerged(array.getObject())) {
            return call.types.stream().anyMatch(type -> type != objectArray);
        }
        return call.types.contains(array.getObject().getType());
    }

    @Override
    public void onFinish() {
        logger.info("{}: {} calls take arrays by the types of their argument, {} calls copy into an array"
                + " of a constant type", OPTION, typedCalls, copying.size());
    }
}
