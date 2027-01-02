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
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.solver.EmptyParamProvider;
import pascal.taie.analysis.pta.core.solver.EntryPoint;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JMethod;

import java.util.List;
import java.util.Optional;

/**
 * Fixture for {@link OpenAllTriggersTest}: makes the site, the method of the
 * JDK that opens the methods of an annotation, an entry and gives the array
 * argument of its {@code setAccessible(AccessibleObject[], boolean)} call a
 * {@code Method[]} object, as a merged pool would.
 */
public class EmrOpenAllPlugin implements Plugin {

    /** The fed method: in JDK 25 the first one, in JDK 17 the action it runs. */
    private static final List<String> SITES = List.of(
            "<sun.reflect.annotation.AnnotationInvocationHandler: java.lang.reflect.Method[] computeMemberMethods()>",
            "<sun.reflect.annotation.AnnotationInvocationHandler$1: java.lang.reflect.Method[] run()>");

    private static final Descriptor ARRAY = () -> "EmrOpenAllMethodArray";

    private Solver solver;

    private JMethod site;

    /** @return the one method of {@link #SITES} that calls {@code setAccessible} */
    static JMethod siteOf(ClassHierarchy hierarchy) {
        List<JMethod> sites = SITES.stream()
                .map(hierarchy::getMethod)
                .filter(m -> m != null && setAccessibleOf(m).isPresent())
                .toList();
        if (sites.size() != 1) {
            throw new IllegalStateException("sites: " + sites);
        }
        return sites.get(0);
    }

    static Optional<Invoke> setAccessibleOf(JMethod method) {
        return method.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("setAccessible"))
                .findFirst();
    }

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        site = siteOf(solver.getHierarchy());
        solver.addEntryPoint(new EntryPoint(site, EmptyParamProvider.get()));
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        if (csMethod.getMethod() != site) {
            return;
        }
        Invoke call = setAccessibleOf(site).orElseThrow();
        solver.addVarPointsTo(csMethod.getContext(), call.getInvokeExp().getArg(0),
                solver.getContextSelector().getEmptyContext(),
                solver.getHeapModel().getMockObj(ARRAY, "methods", solver.getTypeSystem().getArrayType(
                        solver.getTypeSystem().getClassType("java.lang.reflect.Method"), 1)));
    }
}
