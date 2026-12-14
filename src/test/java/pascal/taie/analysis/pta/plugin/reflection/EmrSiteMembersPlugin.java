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
import pascal.taie.analysis.pta.core.solver.EmptyParamProvider;
import pascal.taie.analysis.pta.core.solver.EntryPoint;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;

import java.util.List;
import java.util.Objects;

/**
 * Fixture for {@link OpenerSiteMembersTest}: makes method {@link #target}
 * (by default {@code ObjectStreamClass.getExternalizableConstructor(Class)})
 * an entry and adds the member objects of {@link #members} to the receiver
 * of its {@code setAccessible} call, as a merged pool of Method objects
 * would.
 */
public class EmrSiteMembersPlugin implements Plugin {

    static final String SITE = "<java.io.ObjectStreamClass: java.lang.reflect.Constructor"
            + " getExternalizableConstructor(java.lang.Class)>";

    static final String FACTORY_SITE = "<jdk.internal.reflect.ReflectionFactory:"
            + " java.lang.reflect.Constructor newConstructorForExternalization(java.lang.Class)>";

    static final String PRIVATE_METHOD_SITE = "<java.io.ObjectStreamClass: java.lang.reflect.Method"
            + " getPrivateMethod(java.lang.Class,java.lang.String,java.lang.Class[],java.lang.Class)>";

    /** The signature of the method whose setAccessible call is fed. */
    static volatile String target = SITE;

    /** The members fed by default: a no-arg constructor and a method. */
    static final List<String> MEMBERS = List.of(
            "<java.util.Collections: void <init>()>",
            "<java.util.Collections: void swap(java.lang.Object[],int,int)>");

    /** The signatures of the members fed to the site. */
    static volatile List<String> members = MEMBERS;

    private Solver solver;

    private JMethod site;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        site = Objects.requireNonNull(solver.getHierarchy().getMethod(target), target);
        solver.addEntryPoint(new EntryPoint(site, EmptyParamProvider.get()));
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        if (csMethod.getMethod() != site) {
            return;
        }
        Invoke call = site.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("setAccessible"))
                .findFirst().orElseThrow();
        Var base = InvokeUtils.getVar(call, InvokeUtils.BASE);
        MetaObjHelper helper = new MetaObjHelper(solver);
        for (String member : members) {
            JMethod method = Objects.requireNonNull(solver.getHierarchy().getMethod(member), member);
            solver.addVarPointsTo(csMethod.getContext(), base,
                    solver.getContextSelector().getEmptyContext(), helper.getMetaObj(method));
        }
    }
}
