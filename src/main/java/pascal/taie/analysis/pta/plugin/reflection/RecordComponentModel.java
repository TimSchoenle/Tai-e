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

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * Models {@code Class.getRecordComponents} of a known record class, with one
 * object for all its components, and what the component objects lead to.
 */
public class RecordComponentModel extends AnalysisModelPlugin {

    private static final Descriptor COMPONENTS_DESC = () -> "RecordComponentsObj";

    private static final Descriptor COMPONENT_DESC = () -> "RecordComponentObj";

    private static final String METHOD_INVOKE = "<java.lang.reflect.Method:"
            + " java.lang.Object invoke(java.lang.Object,java.lang.Object[])>";

    /**
     * A {@code Method.invoke} call that calls {@code api}.
     */
    private record Reflective(Invoke invoke, JMethod api) {
    }

    /**
     * The calls of the methods here by reflection, under the variable that
     * holds the receivers.
     */
    private final MultiMap<CSVar, Reflective> reflective = Maps.newMultiMap();

    private final MetaObjHelper helper;

    private final UnresolvedReflection unresolved;

    private final @Nullable ClassType component;

    RecordComponentModel(Solver solver, MetaObjHelper helper, UnresolvedReflection unresolved) {
        super(solver);
        this.helper = helper;
        this.unresolved = unresolved;
        JClass componentClass = hierarchy.getJREClass("java.lang.reflect.RecordComponent");
        this.component = componentClass == null ? null : componentClass.getType();
    }

    @InvokeHandler(signature = "<java.lang.Class: java.lang.reflect.RecordComponent[] getRecordComponents()>",
            argIndexes = {BASE})
    public void getRecordComponents(Context context, Invoke invoke, PointsToSet classes) {
        addComponents(context, invoke, classes);
    }

    private void addComponents(Context context, Invoke invoke, PointsToSet classes) {
        Var result = invoke.getResult();
        if (result == null || component == null) {
            return;
        }
        for (CSObj classObj : classes) {
            JClass record = CSObjs.toClass(classObj);
            if (record != null && record.getSuperClass() != null
                    && record.getSuperClass().getName().equals("java.lang.Record")) {
                CSObj array = csManager.getCSObj(context, heapModel.getMockObj(COMPONENTS_DESC, invoke,
                        typeSystem.getArrayType(component, 1), invoke.getContainer()));
                solver.addPointsTo(csManager.getArrayIndex(array),
                        heapModel.getMockObj(COMPONENT_DESC, record, component));
                solver.addVarPointsTo(context, result, array);
            }
        }
    }

    @InvokeHandler(signature = {
            "<java.lang.reflect.RecordComponent: java.lang.String getName()>",
            "<java.lang.reflect.RecordComponent: java.lang.reflect.Method getAccessor()>",
            "<java.lang.reflect.RecordComponent: java.lang.Class getType()>",
            "<java.lang.reflect.RecordComponent: java.lang.reflect.Type getGenericType()>",
            "<java.lang.reflect.RecordComponent: java.lang.Class getDeclaringRecord()>"},
            argIndexes = {BASE})
    public void componentGet(Context context, Invoke invoke, PointsToSet components) {
        addOfComponents(context, invoke, invoke.getMethodRef().getName(), components);
    }

    private void addOfComponents(Context context, Invoke invoke, String api, PointsToSet components) {
        Var result = invoke.getResult();
        if (result == null) {
            return;
        }
        for (CSObj obj : components) {
            // the components that the native method makes stand for the same
            // calls of getRecordComponents, so they add nothing
            if (!CSObjs.hasDescriptor(obj, COMPONENT_DESC)) {
                continue;
            }
            JClass record = (JClass) obj.getObject().getAllocation();
            if (api.equals("getDeclaringRecord")) {
                solver.addVarPointsTo(context, result, helper.getMetaObj(record));
                continue;
            }
            for (JField field : record.getDeclaredFields()) {
                if (!field.isStatic()) {
                    if (api.equals("getAccessor")) {
                        addAccessor(context, result, record, field);
                    } else if (api.equals("getName")) {
                        solver.addVarPointsTo(context, result,
                                heapModel.getConstantObj(StringLiteral.get(field.getName())));
                    } else {
                        solver.addVarPointsTo(context, result, typeObj(field.getType()));
                    }
                }
            }
        }
    }

    private void addAccessor(Context context, Var result, JClass record, JField field) {
        for (JMethod method : record.getDeclaredMethods()) {
            if (method.getName().equals(field.getName()) && method.getParamCount() == 0
                    && !method.isStatic()) {
                solver.addVarPointsTo(context, result, helper.getMetaObj(method));
            }
        }
    }

    private Obj typeObj(Type type) {
        return type instanceof ClassType classType && classType.getJClass().isPhantom()
                ? helper.getUnknownClass() : helper.getMetaObj(type);
    }

    /**
     * A call by {@code Method.invoke} gives what the call that names the
     * method gives; a library that also runs without records calls them so.
     * Any other call that does not name the method gives nothing here.
     */
    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (handlers.containsKey(edge.getCallee().getMethod())) {
            Invoke invoke = edge.getCallSite().getCallSite();
            JMethod target = invoke.isDynamic() ? null : invoke.getMethodRef().resolveNullable();
            if (target != null && handlers.containsKey(target)) {
                return;
            }
            if (edge instanceof ReflectiveCallEdge && target != null
                    && target.getSignature().equals(METHOD_INVOKE)) {
                JMethod api = edge.getCallee().getMethod();
                CSVar receiver = csManager.getCSVar(edge.getCallSite().getContext(),
                        InvokeUtils.getVar(invoke, 0));
                if (reflective.put(receiver, new Reflective(invoke, api))) {
                    addReflective(receiver, invoke, api, solver.getPointsToSetOf(receiver));
                }
            } else {
                unresolved.add(invoke);
            }
        }
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        super.onNewPointsToSet(csVar, pts);
        reflective.get(csVar).forEach(call -> addReflective(csVar, call.invoke(), call.api(), pts));
    }

    private void addReflective(CSVar receiver, Invoke invoke, JMethod api, PointsToSet receivers) {
        if (api.getName().equals("getRecordComponents")) {
            addComponents(receiver.getContext(), invoke, receivers);
        } else {
            addOfComponents(receiver.getContext(), invoke, api.getName(), receivers);
        }
    }
}
