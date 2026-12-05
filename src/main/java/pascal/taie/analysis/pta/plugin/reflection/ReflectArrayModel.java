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

import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.PrimitiveType;

/**
 * Models {@code java.lang.reflect.Array.get} and {@code set}, which move an
 * element of an array object.
 */
public class ReflectArrayModel extends AnalysisModelPlugin {

    /**
     * Descriptor for the boxes of the elements of primitive arrays.
     */
    private static final Descriptor ELEMENT_BOX_DESC = () -> "ReflectArrayElementObj";

    private final UnresolvedReflection unresolved;

    ReflectArrayModel(Solver solver, UnresolvedReflection unresolved) {
        super(solver);
        this.unresolved = unresolved;
    }

    @InvokeHandler(signature = "<java.lang.reflect.Array: java.lang.Object get(java.lang.Object,int)>",
            argIndexes = {0})
    public void get(Context context, Invoke invoke, PointsToSet arrays) {
        Var result = invoke.getResult();
        if (result == null) {
            return;
        }
        CSVar to = csManager.getCSVar(context, result);
        for (CSObj array : arrays) {
            if (array.getObject().getType() instanceof ArrayType type) {
                if (type.elementType() instanceof PrimitiveType primitive) {
                    solver.addVarPointsTo(context, result, heapModel.getMockObj(ELEMENT_BOX_DESC,
                            primitive.getName(), typeSystem.getBoxedType(primitive)));
                } else if (array.getObject().isFunctional()) {
                    solver.addPFGEdge(new PointerFlowEdge(
                            FlowKind.ARRAY_LOAD, csManager.getArrayIndex(array), to));
                }
            }
        }
    }

    @InvokeHandler(signature = "<java.lang.reflect.Array: void set(java.lang.Object,int,java.lang.Object)>",
            argIndexes = {0})
    public void set(Context context, Invoke invoke, PointsToSet arrays) {
        CSVar from = csManager.getCSVar(context, invoke.getInvokeExp().getArg(2));
        for (CSObj array : arrays) {
            if (array.getObject().getType() instanceof ArrayType type
                    && !(type.elementType() instanceof PrimitiveType)
                    && array.getObject().isFunctional()) {
                ArrayIndex element = csManager.getArrayIndex(array);
                solver.addPFGEdge(new PointerFlowEdge(
                        FlowKind.ARRAY_STORE, from, element), element.getType());
            }
        }
    }

    /**
     * A call that does not name the method moves no element here.
     */
    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (handlers.containsKey(edge.getCallee().getMethod())) {
            Invoke invoke = edge.getCallSite().getCallSite();
            JMethod target = invoke.isDynamic() ? null : invoke.getMethodRef().resolveNullable();
            if (target == null || !handlers.containsKey(target)) {
                unresolved.add(invoke);
            }
        }
    }
}
