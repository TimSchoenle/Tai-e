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

import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.StringLiteral;

/**
 * Fixture for {@link CallerClassNamesTest}: the virtual machine fills the
 * frames of a stack trace, so nothing in the code gives them a class name.
 * Here each {@code getClassName()} of an application method returns the name
 * of no class.
 */
public class FrameNamesPlugin implements Plugin {

    private Solver solver;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        if (!csMethod.getMethod().isApplication()) {
            return;
        }
        csMethod.getMethod().getIR().invokes(false)
                .filter(call -> call.getMethodRef().getName().equals("getClassName"))
                .forEach(call -> solver.addVarPointsTo(csMethod.getContext(), call.getResult(),
                        solver.getContextSelector().getEmptyContext(),
                        solver.getHeapModel().getConstantObj(StringLiteral.get("no.such.Name"))));
    }
}
