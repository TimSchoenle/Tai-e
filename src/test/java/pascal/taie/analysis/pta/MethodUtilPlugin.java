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
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;

import java.util.Objects;

/**
 * Analyses, of the whole JDK, only the bodies of the classes of package
 * {@code sun.reflect.misc} (MethodUtil, its privileged action and its
 * trampoline) and of {@code AccessController}, besides the test class
 * {@code RelayMethodUtilJdk} and its nested classes.
 */
public class MethodUtilPlugin implements Plugin {

    private Solver solver;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    /**
     * Ignores the other methods, and lets the field {@code pollution} of the
     * test class flow into MethodUtil's field {@code bounce}: the pollution
     * of the client's analysis, which a test cannot make otherwise (the JVM
     * refuses reflective writes to a static final field).
     */
    @Override
    public void onStart() {
        solver.getHierarchy().allClasses()
                .filter(c -> !isAnalysed(c.getName()))
                .forEach(c -> c.getDeclaredMethods().forEach(solver::addIgnoredMethod));
        JField pollution = field("RelayMethodUtilJdk", "pollution");
        JField bounce = field("sun.reflect.misc.MethodUtil", "bounce");
        CSManager csManager = solver.getCSManager();
        solver.addPFGEdge(csManager.getStaticField(pollution), csManager.getStaticField(bounce),
                FlowKind.OTHER);
    }

    private JField field(String className, String fieldName) {
        JClass c = Objects.requireNonNull(solver.getHierarchy().getClass(className), className);
        return Objects.requireNonNull(c.getDeclaredField(fieldName), fieldName);
    }

    private static boolean isAnalysed(String name) {
        return name.startsWith("sun.reflect.misc.")
                || name.equals("java.security.AccessController")
                || name.startsWith("RelayMethodUtilJdk");
    }
}
