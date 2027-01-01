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

package pascal.taie.analysis.pta.plugin.util;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.OtherEdge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Objects;
import java.util.Set;

/**
 * Option {@code boxed-values}: a primitive value that becomes a reference on
 * its way through a call on a function object or by {@code Method.invoke}. No
 * bytecode of the program makes its box: the class spun for a function object
 * adapts the arguments and the return of its implementation method
 * ({@code LambdaMetafactory}), and {@code Method.invoke} wraps the value its
 * target returns. Both call {@code valueOf} of the box class, so the call site
 * gets a call edge to that method, and the parameter or the result gets what
 * the method returns.
 * <p>
 * Neither way widens before it boxes: an {@code int} becomes an
 * {@code Integer} and never a {@code Long}. A {@code void} target gives
 * {@code null}. The other direction, a box that becomes a primitive value,
 * loses no object: such a parameter or result holds none.
 */
public final class BoxedValues {

    public static final String OPTION = "boxed-values";

    private final Solver solver;

    private final CSManager csManager;

    private final TypeSystem typeSystem;

    private final Map<PrimitiveType, JMethod> valueOfs = Maps.newMap();

    /**
     * The types whose box each variable already gets, by the call site;
     * mostly one of each.
     */
    private final Map<CSCallSite, Set<Passed>> passed = Maps.newMap();

    private record Passed(PrimitiveType type, CSVar to) {
    }

    private BoxedValues(Solver solver) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.typeSystem = solver.getTypeSystem();
    }

    /**
     * @return the boxing of {@code solver}'s run, or null without the option
     */
    public static @Nullable BoxedValues forSolver(Solver solver) {
        return solver.getOptions().getBoolean(OPTION) ? new BoxedValues(solver) : null;
    }

    /**
     * Passes the box of a returned value to the result of {@code site}.
     *
     * @param returned the type the value has when it is boxed; nothing
     *                 happens unless it is primitive
     */
    public void passResult(CSCallSite site, Type returned) {
        Var result = site.getCallSite().getResult();
        if (result != null) {
            pass(site, returned, site.getContext(), result);
        }
    }

    /**
     * Passes the box of a value of type {@code given} that {@code site} hands
     * over to {@code variable}, unless one of the two types says that there is
     * none.
     */
    public void pass(CSCallSite site, Type given, Context context, Var variable) {
        if (!(given instanceof PrimitiveType primitive)
                || !(variable.getType() instanceof ReferenceType type)) {
            return;
        }
        ClassType box = typeSystem.getBoxedType(primitive);
        CSVar to = csManager.getCSVar(context, variable);
        if (!typeSystem.isSubtype(type, box)
                || !passed.computeIfAbsent(site, s -> Sets.newHybridSet())
                .add(new Passed(primitive, to))) {
            return;
        }
        JMethod valueOf = valueOfs.computeIfAbsent(primitive, p -> valueOf(box, p));
        CSMethod callee = csManager.getCSMethod(
                solver.getContextSelector().selectContext(site, valueOf), valueOf);
        solver.addCallEdge(new BoxEdge(site, callee));
        for (Var ret : valueOf.getIR().getReturnVars()) {
            solver.addPFGEdge(new PointerFlowEdge(FlowKind.RETURN,
                    csManager.getCSVar(callee.getContext(), ret), to));
        }
    }

    private JMethod valueOf(ClassType box, PrimitiveType primitive) {
        return Objects.requireNonNull(solver.getHierarchy().getMethod(
                "<" + box + ": " + box + " valueOf(" + primitive + ")>"),
                () -> "no valueOf of " + box);
    }

    /**
     * The call of {@code valueOf} that a function object or
     * {@code Method.invoke} makes on a value it hands over.
     */
    private static final class BoxEdge extends OtherEdge<CSCallSite, CSMethod> {

        private BoxEdge(CSCallSite site, CSMethod callee) {
            super(site, callee);
        }
    }
}
