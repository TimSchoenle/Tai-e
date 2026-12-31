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

import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.Collection;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * {@link ClassUses} for the calls that one plugin asks about, on the call
 * graph of the running solver. The plugin tells it of every new call edge,
 * of the fields that reflection reads and of the end of a phase.
 */
final class UsesInSolver {

    private final Solver solver;

    private final CSManager csManager;

    private final ClassUses uses;

    /**
     * The call sites of each method that may return a class.
     */
    private final MultiMap<JMethod, Invoke> callers = Maps.newMultiMap();

    /**
     * @param opened told each call that turns out to be needed after
     *               {@link #isNeeded} was asked
     */
    UsesInSolver(Solver solver, Consumer<Invoke> opened) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        boolean onlyApp = solver.getOptions().getBoolean("only-app");
        uses = new ClassUses(solver.getHierarchy(), callers::get, this::calleesOf,
                method -> solver.isIgnoredMethod(method) || onlyApp && !method.isApplication(),
                this::hasReceiver, opened);
    }

    private Collection<JMethod> calleesOf(Invoke call) {
        Set<JMethod> callees = Sets.newLinkedSet();
        for (CSVar base : csManager.getCSVarsOf(baseOf(call))) {
            solver.getCallGraph().edgesOutOf(csManager.getCSCallSite(base.getContext(), call))
                    .map(edge -> edge.getCallee().getMethod()).forEach(callees::add);
        }
        return callees;
    }

    private boolean hasReceiver(Invoke call) {
        return csManager.getCSVarsOf(baseOf(call)).stream()
                .anyMatch(base -> !solver.getPointsToSetOf(base).isEmpty());
    }

    static Var baseOf(Invoke call) {
        return InvokeUtils.getVar(call, BASE);
    }

    boolean isNeeded(Invoke call) {
        return uses.isNeeded(call);
    }

    boolean mayHoldClass(Var var) {
        return uses.mayHoldClass(var.getType());
    }

    void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        JMethod callee = edge.getCallee().getMethod();
        Invoke call = edge.getCallSite().getCallSite();
        if (call.getResult() != null && uses.mayHoldClass(callee.getReturnType())) {
            callers.put(callee, call);
        }
        uses.onNewEdge(call, callee);
    }

    void onReflectiveRead(JField field) {
        uses.onReflectiveRead(field);
    }

    void onPhaseFinish() {
        uses.onPhaseFinish();
    }

    Map<Invoke, String> needed() {
        return uses.needed();
    }

    int asked() {
        return uses.asked();
    }
}
