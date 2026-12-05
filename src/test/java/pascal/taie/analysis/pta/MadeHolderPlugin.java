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

import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;

import java.util.Objects;

/**
 * Puts into the static field {@code RelayJoptModelMade.made} an object of
 * jopt's MethodInvokingValueConverter that no {@code new} made, as a model of
 * the analysis makes objects (no constructor call edge comes with it).
 */
public class MadeHolderPlugin implements Plugin {

    private static final Descriptor MADE = () -> "MadeHolder";

    private Solver solver;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        ClassHierarchy hierarchy = solver.getHierarchy();
        JField made = Objects.requireNonNull(Objects.requireNonNull(
                hierarchy.getClass("RelayJoptModelMade")).getDeclaredField("made"));
        JClass converter = Objects.requireNonNull(
                hierarchy.getClass("joptsimple.internal.MethodInvokingValueConverter"));
        Obj obj = solver.getHeapModel().getMockObj(MADE, made, converter.getType());
        solver.addPointsTo(solver.getCSManager().getStaticField(made), obj);
    }
}
