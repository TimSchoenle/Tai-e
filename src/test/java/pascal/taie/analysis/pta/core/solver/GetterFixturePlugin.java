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

import pascal.taie.World;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.language.classes.JMethod;

import java.util.Objects;

/**
 * For fixture {@code getterinline}: takes over the getter
 * {@code Ignored#get()} as a plugin that models a method itself does (the
 * solver ignores it, {@link Solver#addIgnoredMethod}), and adds the instance
 * method {@code Ent#go()} as an entry point whose receiver and field objects
 * are entry objects ({@link DeclaredParamProvider} with field depth 1).
 */
public class GetterFixturePlugin implements Plugin {

    static final String IGNORED = "<Ignored: java.lang.Object get()>";

    static final String ENTRY = "<Ent: void go()>";

    private Solver solver;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        solver.addIgnoredMethod(method(IGNORED));
        JMethod entry = method(ENTRY);
        solver.addEntryPoint(new EntryPoint(entry,
                new DeclaredParamProvider(entry, solver.getHeapModel(), 1)));
    }

    private static JMethod method(String signature) {
        return Objects.requireNonNull(
                World.get().getClassHierarchy().getMethod(signature), signature);
    }
}
