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
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;

import java.util.Map;
import java.util.Optional;

import static pascal.taie.analysis.graph.flowgraph.FlowKind.PARAMETER_PASSING;

/**
 * Option {@code reflection-args-positional}: where {@link ArgumentSlots}
 * finds what each element of the argument array of a
 * {@code Method.invoke} or {@code Constructor.newInstance} holds when the
 * call runs, element {@code i} reaches only parameter {@code i} of each
 * reflective callee with as many parameters as the array has elements:
 * the variable stored into it flows, in the caller's context, to that
 * parameter (with the parameter type's filter). The array's index pointer
 * is not read for those calls.
 * <p>
 * No premise: both methods pass element {@code i} to parameter {@code i}
 * (their specification), and throw {@code IllegalArgumentException} before
 * the callee runs when the array's length differs from its parameter count.
 * {@link ArgumentSlots} proves that the array the call gets is the one the
 * straight run before it creates, that no other code can reach it, and
 * that element {@code i} is the value of variable {@code stored(i)} at the
 * last store to index {@code i} (or {@code null} without one); that value
 * is in the points-to set of the variable. Every other call (the look does
 * not find the elements, or a callee has another parameter count) passes
 * its arguments as without the option.
 */
final class PositionalArgs {

    private static final Logger logger = LoggerFactory.getLogger(PositionalArgs.class);

    static final String OPTION = "reflection-args-positional";

    private final Solver solver;

    private final CSManager csManager;

    /** The elements of each call's argument array, when the look finds them. */
    private final Map<Invoke, Optional<ArgumentSlots>> slots = Maps.newMap();

    private PositionalArgs(Solver solver) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
    }

    /**
     * @return the rule, or {@code null} when the option is off
     */
    static @Nullable PositionalArgs forSolver(Solver solver) {
        if (!solver.getOptions().getBoolean(OPTION)) {
            return null;
        }
        logger.info("{}: on, a resolved argument array passes element i only to parameter i", OPTION);
        return new PositionalArgs(solver);
    }

    /**
     * Passes the elements of the argument array of {@code callSite} (its
     * last argument, {@link ReflectiveEdgeSource#argsOf}) in
     * {@code callerCtx} into the parameters of {@code callee} in
     * {@code calleeCtx}, each to the parameter of its index, when the look
     * finds the elements and their number is the callee's parameter count.
     *
     * @return whether it passed them; if not, the caller passes them
     */
    boolean pass(Context callerCtx, Invoke callSite, Context calleeCtx, JMethod callee) {
        ArgumentSlots elements = slots.computeIfAbsent(callSite, call -> {
            Var args = ReflectiveEdgeSource.argsOf(call);
            return Optional.ofNullable(args == null ? null : ArgumentSlots.of(call, args));
        }).orElse(null);
        if (elements == null || elements.size() != callee.getParamCount()) {
            return false;
        }
        if (elements.size() > 1) {
            // no element reaches the parameters of the others
            solver.getLeftOut().add(OPTION, callSite, callee);
        }
        for (int i = 0; i < elements.size(); ++i) {
            Var value = elements.stored(i);
            Var param = callee.getIR().getParam(i);
            Type type = param.getType();
            if (value != null && ReflectiveActionModel.isConcerned(type)) {
                CSVar csValue = csManager.getCSVar(callerCtx, value);
                CSVar csParam = csManager.getCSVar(calleeCtx, param);
                solver.addPFGEdge(new PointerFlowEdge(PARAMETER_PASSING, csValue, csParam), type);
            }
        }
        return true;
    }
}
