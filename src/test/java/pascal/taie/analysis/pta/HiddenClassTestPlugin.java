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

import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;

import java.util.Objects;

/**
 * Pollutes, as the client's analysis does, the result of every
 * {@code MethodHandles.Lookup#lookupClass()} call of a reached method with
 * the Class object of the world class {@value #VICTIM} (option
 * {@code reflection-hidden-constructors}); the analysed fixture has no JDK
 * bodies, so the call yields nothing otherwise.
 */
public class HiddenClassTestPlugin implements Plugin {

    static final String VICTIM = "HiddenCtor$Victim";

    private Solver solver;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        if (!csMethod.getMethod().getDeclaringClass().isApplication()) {
            return;
        }
        JClass victim = Objects.requireNonNull(solver.getHierarchy().getClass(VICTIM), VICTIM);
        for (Stmt stmt : csMethod.getMethod().getIR()) {
            if (stmt instanceof Invoke invoke && invoke.getResult() != null) {
                MethodRef ref = invoke.getMethodRef();
                if (ref.getName().equals("lookupClass")
                        && ref.getDeclaringClass().getName().equals("java.lang.invoke.MethodHandles$Lookup")) {
                    solver.addVarPointsTo(csMethod.getContext(), invoke.getResult(),
                            solver.getHeapModel().getConstantObj(ClassLiteral.get(victim.getType())));
                }
            }
        }
    }
}
