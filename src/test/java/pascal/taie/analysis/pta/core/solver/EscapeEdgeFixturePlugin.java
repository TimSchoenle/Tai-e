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

import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.Type;

import java.util.Objects;

/**
 * Fixture for {@link EscapeEdgeTableTest}: at the start, puts the member
 * mock objects of {@code EscapeEdges.m1}, {@code m2} and {@code m3} (type
 * {@code java.lang.reflect.Method}) and a Method-typed mock object whose
 * allocation is a string (no member object) into the static field
 * {@code seedMethods}, and the member mock object of the field
 * {@code EscapeEdges.f1} (type {@code java.lang.reflect.Field}) into
 * {@code seedFields}.
 */
public class EscapeEdgeFixturePlugin implements Plugin {

    private static final String MAIN_CLASS = "EscapeEdges";

    private static final Descriptor MEMBER = () -> "EscapeFixtureMember";

    private Solver solver;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        JClass main = Objects.requireNonNull(solver.getHierarchy().getClass(MAIN_CLASS));
        HeapModel heap = solver.getHeapModel();
        Type method = solver.getTypeSystem().getClassType(ClassNames.METHOD);
        Type field = solver.getTypeSystem().getClassType(ClassNames.FIELD);
        JField methods = Objects.requireNonNull(main.getDeclaredField("seedMethods"));
        JField fields = Objects.requireNonNull(main.getDeclaredField("seedFields"));
        for (String name : new String[]{"m1", "m2", "m3"}) {
            solver.addPointsTo(solver.getCSManager().getStaticField(methods),
                    heap.getMockObj(MEMBER, Objects.requireNonNull(main.getDeclaredMethod(name)),
                            method));
        }
        solver.addPointsTo(solver.getCSManager().getStaticField(methods),
                heap.getMockObj(MEMBER, "not a member", method));
        solver.addPointsTo(solver.getCSManager().getStaticField(fields),
                heap.getMockObj(MEMBER, Objects.requireNonNull(main.getDeclaredField("f1")),
                        field));
    }
}
