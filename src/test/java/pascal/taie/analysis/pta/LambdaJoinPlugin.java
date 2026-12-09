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

package pascal.taie.analysis.pta;

import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.language.classes.JMethod;

/**
 * For the fixture {@code LambdaUseSites}: an unfiltered flow from the first
 * parameter of {@code join} and {@code joinG} to the second, which each
 * returns, so that a receiver holds objects its type rules out, as an
 * imprecise flow of the analysis would.
 */
public class LambdaJoinPlugin implements Plugin {

    private Solver solver;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        JMethod method = csMethod.getMethod();
        if (!method.getDeclaringClass().getName().equals("LambdaUseSites")
                || !(method.getName().equals("join") || method.getName().equals("joinG"))) {
            return;
        }
        CSManager csManager = solver.getCSManager();
        solver.addPFGEdge(
                csManager.getCSVar(csMethod.getContext(), method.getIR().getParam(0)),
                csManager.getCSVar(csMethod.getContext(), method.getIR().getParam(1)),
                FlowKind.OTHER);
    }
}
