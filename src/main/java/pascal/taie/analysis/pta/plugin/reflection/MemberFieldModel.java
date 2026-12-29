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
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.ReturnGate;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

/**
 * Option {@code reflection-member-fields}: what the fields of member objects
 * hold that the JVM fills ({@link MemberFieldValues}). With
 * {@code reflection-members-unify} all member objects of a kind share their
 * fields, so a value stored there would reach whoever asks any member.
 * The values are therefore given where a field is read:
 * <ul>
 * <li>a load of such a field gives the value of each member that its base
 * holds;</li>
 * <li>a call of a getter (a method that returns nothing but such a field of
 * {@code this}, or a clone of the array in it) gives the call's result
 * the value of each member that the call's own receiver holds. The body of a
 * getter runs for all calls together, so a getter of an array would return
 * the types of all members: its return is held back ({@link ReturnGate}),
 * and a receiver that is no member, such as a copy that {@code Method.copy}
 * makes, gives what its own field holds;</li>
 * <li>a method reference to a getter, whose receivers the call edge does
 * not tell, gives the values of all members in {@code this} of the getter.
 * </ul>
 * The array a call gets is the one of the member and no clone: a class
 * stored into it is seen by every call that asks this member, which is wider
 * and loses nothing.
 * <p>
 * A member that the analysis does not know has no value at any getter: one
 * looked up by an unknown name or on an unknown class, which only the lookup
 * reports ({@link UnresolvedReflection}), and the one that
 * {@code Class.getEnclosingMethod} or {@code getEnclosingConstructor} gives,
 * which nothing reports. The {@code Parameter} objects that
 * the JVM makes from the attribute {@code MethodParameters}, with the names in
 * it, are not modelled: those that the library makes when the attribute is
 * missing stand for them, except for their names.
 */
final class MemberFieldModel implements Plugin, ReturnGate {

    static final String OPTION = "reflection-member-fields";

    /**
     * A place that gets the values of {@code field}.
     */
    private record Reader(CSVar target, JField field, boolean isHeld) {
    }

    private final Solver solver;

    private final CSManager csManager;

    private final MetaObjHelper helper;

    private final MemberFieldValues values;

    /**
     * The field each method returns, if it is a getter.
     */
    private final Map<JMethod, Optional<JField>> getters = Maps.newMap();

    /**
     * Under the variable that holds the receivers.
     */
    private final MultiMap<CSVar, Reader> readers = Maps.newMultiMap();

    MemberFieldModel(Solver solver, MetaObjHelper helper) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.helper = helper;
        this.values = new MemberFieldValues(solver, helper);
    }

    @Override
    public void onStart() {
        values.check();
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        if (isMemberClass(csVar.getVar().getMethod())) {
            for (LoadField load : csVar.getVar().getLoadFields()) {
                JField field = load.getFieldRef().resolveNullable();
                if (field != null && values.contains(field)) {
                    give(new Reader(csManager.getCSVar(csVar.getContext(), load.getLValue()), field, false), pts);
                }
            }
        }
        for (Reader reader : List.copyOf(readers.get(csVar))) {
            give(reader, pts);
        }
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        JMethod callee = edge.getCallee().getMethod();
        JField field = fieldOf(callee);
        CSCallSite site = edge.getCallSite();
        Invoke invoke = site.getCallSite();
        Var result = invoke.getResult();
        if (field == null || result == null || !(result.getType() instanceof ReferenceType)) {
            return;
        }
        Context context = site.getContext();
        CSVar target = csManager.getCSVar(context, result);
        if (edge.getKind() != CallKind.OTHER && !invoke.isDynamic()
                && invoke.getInvokeExp() instanceof InvokeInstanceExp exp) {
            read(csManager.getCSVar(context, exp.getBase()),
                    new Reader(target, field, holds(site, callee)));
        } else if (solver.lambdaGetterField(callee) != null) {
            read(csManager.getCSVar(edge.getCallee().getContext(), callee.getIR().getThis()),
                    new Reader(target, field, false));
        }
    }

    private void read(CSVar receivers, Reader reader) {
        if (readers.put(receivers, reader)) {
            PointsToSet known = receivers.getPointsToSet();
            if (known != null) {
                give(reader, known);
            }
        }
    }

    private void give(Reader reader, PointsToSet receivers) {
        for (CSObj receiver : receivers) {
            if (receiver.getObject().getAllocation() instanceof ClassMember member) {
                CSObj value = values.valueOf(reader.field(), member);
                if (value != null) {
                    solver.addPointsTo(reader.target(), value);
                }
            } else if (reader.isHeld() && receiver.getObject().isFunctional()) {
                solver.addPFGEdge(new PointerFlowEdge(FlowKind.INSTANCE_LOAD,
                        csManager.getInstanceField(receiver, reader.field()), reader.target()));
            }
        }
    }

    private boolean isMemberClass(JMethod method) {
        ReferenceType owner = method.getDeclaringClass().getType();
        return owner.equals(helper.method) || owner.equals(helper.constructor) || owner.equals(helper.field);
    }

    private @Nullable JField fieldOf(JMethod callee) {
        return isMemberClass(callee) ? getters.computeIfAbsent(callee, this::computeField).orElse(null) : null;
    }

    private Optional<JField> computeField(JMethod method) {
        if (method.isStatic() || method.isAbstract() || method.isNative() || method.getParamCount() != 0
                || !(method.getReturnType() instanceof ReferenceType)) {
            return Optional.empty();
        }
        IR ir = method.getIR();
        Set<JField> fields = Sets.newSet();
        Set<Var> seen = Sets.newSet();
        boolean all = !ir.getReturnVars().isEmpty()
                && ir.getReturnVars().stream().allMatch(value -> comesFromField(ir, value, fields, seen));
        return all && fields.size() == 1 ? Optional.of(fields.iterator().next()) : Optional.empty();
    }

    /**
     * @return whether every definition of {@code value} loads one of these
     * fields from {@code this}, or hands on such a value or its clone
     */
    private boolean comesFromField(IR ir, Var value, Set<JField> fields, Set<Var> seen) {
        if (!seen.add(value)) {
            return true;
        }
        if (value.isConst() || ir.isThisOrParam(value)) {
            return false;
        }
        for (Stmt stmt : ir) {
            if (stmt.getDef().filter(value::equals).isEmpty()) {
                continue;
            }
            boolean good;
            if (stmt instanceof LoadField load) {
                JField field = load.getFieldRef().resolveNullable();
                good = field != null && values.contains(field)
                        && ((InstanceFieldAccess) load.getFieldAccess()).getBase().equals(ir.getThis());
                if (good) {
                    fields.add(field);
                }
            } else if (stmt instanceof Copy copy) {
                good = comesFromField(ir, copy.getRValue(), fields, seen);
            } else if (stmt instanceof Cast cast) {
                good = comesFromField(ir, cast.getRValue().getValue(), fields, seen);
            } else {
                good = stmt instanceof Invoke call && !call.isDynamic()
                        && call.getInvokeExp() instanceof InvokeInstanceExp exp
                        && exp.getBase().getType() instanceof ArrayType
                        && call.getMethodRef().getName().equals("clone")
                        && comesFromField(ir, exp.getBase(), fields, seen);
            }
            if (!good) {
                return false;
            }
        }
        return true;
    }

    // ---------- the return of a getter of an array ----------

    @Override
    public boolean holds(CSCallSite site, JMethod callee) {
        JField field = fieldOf(callee);
        return field != null && field.getType() instanceof ArrayType
                && covers(site.getCallSite());
    }

    /**
     * Any call that names such a getter or the method of {@code Executable}
     * that it overrides.
     */
    @Override
    public boolean covers(Invoke invoke) {
        if (invoke.isDynamic() || invoke.getResult() == null) {
            return false;
        }
        JMethod target = invoke.getMethodRef().resolveNullable();
        return target != null && target.getParamCount() == 0 && !target.isStatic()
                && target.getReturnType() instanceof ArrayType
                && (target.getDeclaringClass().getName().equals("java.lang.reflect.Executable")
                || fieldOf(target) != null);
    }
}
