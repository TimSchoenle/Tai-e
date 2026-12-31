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
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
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
import pascal.taie.config.ConfigException;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.JumpStmt;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.ir.stmt.Unary;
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
import java.util.Objects;
import java.util.Optional;
import java.util.Set;
import java.util.function.Predicate;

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
 * A getter that hands out a clone of its array gives each call a copy of its
 * own, by the statement and without the context: all callers of a method that
 * calls the getter share the copy, and so do members with equal types. A class
 * stored into it is seen by all of them, which is wider and loses nothing. Any
 * other getter hands out the array of the member.
 * <p>
 * A member that the analysis does not know has no value at any getter: one
 * looked up by an unknown name or on an unknown class, which only the lookup
 * reports ({@link UnresolvedReflection}). The {@code Parameter} objects that
 * the JVM makes from the attribute {@code MethodParameters}, with the names in
 * it, are not modelled: those that the library makes when the attribute is
 * missing stand for them, except for their names.
 * <p>
 * Option {@code reflection-member-field-uses}: a call of a getter that gives
 * one class ({@code getReturnType}, {@code getType}, {@code getDeclaringClass})
 * is answered only where the program does more with the class than to compare,
 * name or test it ({@link ClassUses}). Any other such call holds one object
 * that names it ({@link MetaObjHelper#getClassNotGiven}), and is answered once
 * it turns out to be needed. All other getters, and the loads in the bodies
 * of the member classes, are answered as without this option.
 */
final class MemberFieldModel implements Plugin, ReturnGate {

    static final String OPTION = "reflection-member-fields";

    static final String USES_OPTION = "reflection-member-field-uses";

    private static final Logger logger = LoggerFactory.getLogger(MemberFieldModel.class);

    /**
     * A place that gets the values of {@code field}.
     *
     * @param copiedAt the call, if it gets a copy of the array in the field
     */
    private record Reader(CSVar target, JField field, @Nullable Invoke copiedAt, boolean isHeld) {
    }

    /**
     * @param copies whether the method returns the array in {@code field}
     *               only if it is empty, and else a copy
     */
    private record Getter(JField field, boolean copies) {
    }

    /**
     * What a call that is not needed so far would read.
     */
    private record Unanswered(CSVar receivers, Reader reader) {
    }

    private final Solver solver;

    private final CSManager csManager;

    private final MetaObjHelper helper;

    private final MemberFieldValues values;

    /**
     * What each method returns, if it is a getter.
     */
    private final Map<JMethod, Optional<Getter>> getters = Maps.newMap();

    /**
     * Under the variable that holds the receivers.
     */
    private final MultiMap<CSVar, Reader> readers = Maps.newMultiMap();

    /**
     * Whether the class that a call gives is needed, or {@code null} when
     * every call is answered.
     */
    private final @Nullable UsesInSolver uses;

    private final MultiMap<Invoke, Unanswered> unanswered = Maps.newMultiMap();

    /**
     * The results that hold the object that names their call.
     */
    private final Set<CSVar> marked = Sets.newSet();

    MemberFieldModel(Solver solver, MetaObjHelper helper, boolean asksUses) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.helper = helper;
        this.values = new MemberFieldValues(solver, helper);
        this.uses = asksUses ? new UsesInSolver(solver, this::open) : null;
    }

    boolean asksUses() {
        return uses != null;
    }

    /**
     * To be called for each field that a reflective call reads.
     */
    void onReflectiveRead(JField field) {
        if (uses != null) {
            uses.onReflectiveRead(field);
        }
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
                    give(new Reader(csManager.getCSVar(csVar.getContext(), load.getLValue()), field, null, false), pts);
                }
            }
        }
        for (Reader reader : List.copyOf(readers.get(csVar))) {
            give(reader, pts);
        }
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (uses != null) {
            uses.onNewCallEdge(edge);
        }
        JMethod callee = edge.getCallee().getMethod();
        Getter getter = getterOf(callee);
        CSCallSite site = edge.getCallSite();
        Invoke invoke = site.getCallSite();
        Var result = invoke.getResult();
        if (getter == null || result == null || !(result.getType() instanceof ReferenceType)) {
            return;
        }
        Context context = site.getContext();
        CSVar target = csManager.getCSVar(context, result);
        Invoke copiedAt = getter.copies() ? invoke : null;
        if (edge.getKind() != CallKind.OTHER && !invoke.isDynamic()
                && invoke.getInvokeExp() instanceof InvokeInstanceExp exp) {
            CSVar receivers = csManager.getCSVar(context, exp.getBase());
            Reader reader = new Reader(target, getter.field(), copiedAt, holds(site, callee));
            if (uses == null || !getter.field().getType().equals(helper.clazz)
                    || !uses.mayHoldClass(result) || uses.isNeeded(invoke)) {
                read(receivers, reader);
            } else {
                unanswered.put(invoke, new Unanswered(receivers, reader));
            }
        } else if (solver.lambdaGetterField(callee) != null) {
            read(csManager.getCSVar(edge.getCallee().getContext(), callee.getIR().getThis()),
                    new Reader(target, getter.field(), copiedAt, false));
        }
    }

    /**
     * Answers a call that turned out to be needed, for all receivers it has.
     */
    private void open(Invoke invoke) {
        List<Unanswered> waiting = List.copyOf(unanswered.get(invoke));
        unanswered.removeAll(invoke);
        waiting.forEach(one -> read(one.receivers(), one.reader()));
    }

    /**
     * All calls that are unanswered when the solver has nothing left to do
     * get the object that names them together, so the order of the work does
     * not matter; a call that has it keeps it.
     */
    @Override
    public void onPhaseFinish() {
        if (uses == null) {
            return;
        }
        uses.onPhaseFinish();
        if (solver.hasPendingWork()) {
            return;
        }
        for (Invoke invoke : unanswered.keySet().stream().sorted().toList()) {
            for (Unanswered one : unanswered.get(invoke)) {
                if (!solver.getPointsToSetOf(one.receivers()).isEmpty() && marked.add(one.reader().target())) {
                    solver.addPointsTo(one.reader().target(), helper.getClassNotGiven(invoke));
                }
            }
        }
    }

    /**
     * Logs which calls got their classes, each once, in a fixed order.
     */
    @Override
    public void onFinish() {
        if (uses == null) {
            return;
        }
        if (unanswered.isEmpty()) {
            throw new ConfigException(USES_OPTION + " changes nothing: every reached getter"
                    + " of a member that gives one class is needed for more than a test");
        }
        Map<Invoke, String> needed = uses.needed();
        logger.info("member getters by use: {} calls looked at, {} needed, {} not answered",
                uses.asked(), needed.size(), unanswered.keySet().size());
        needed.keySet().stream().sorted().forEach(call ->
                logger.info("[class needed] {} for {}", call, needed.get(call)));
        unanswered.keySet().stream().sorted().forEach(call ->
                logger.info("[class not given] {}", call));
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
                    solver.addPointsTo(reader.target(), reader.copiedAt() == null ? value
                            : values.copyOf(value, reader.field(), member, reader.copiedAt()));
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

    private @Nullable Getter getterOf(JMethod callee) {
        return isMemberClass(callee) ? getters.computeIfAbsent(callee, this::computeGetter).orElse(null) : null;
    }

    private Optional<Getter> computeGetter(JMethod method) {
        if (method.isStatic() || method.isAbstract() || method.isNative() || method.getParamCount() != 0
                || !(method.getReturnType() instanceof ReferenceType)) {
            return Optional.empty();
        }
        IR ir = method.getIR();
        Set<JField> fields = Sets.newSet();
        Set<LoadField> direct = Sets.newSet();
        Set<LoadField> copied = Sets.newSet();
        Set<Var> seen = Sets.newSet();
        Set<Var> seenCopied = Sets.newSet();
        boolean all = !ir.getReturnVars().isEmpty()
                && ir.getReturnVars().stream().allMatch(value ->
                        comesFromField(ir, value, new Found(fields, direct, seen), new Found(fields, copied, seenCopied)));
        if (!all || fields.size() != 1) {
            return Optional.empty();
        }
        boolean copies = !copied.isEmpty() && direct.stream().allMatch(load -> isOfEmptyArray(ir, load));
        return Optional.of(new Getter(fields.iterator().next(), copies));
    }

    /**
     * The fields and loads a value comes from, and the variables looked at.
     */
    private record Found(Set<JField> fields, Set<LoadField> loads, Set<Var> seen) {
    }

    /**
     * @param found  for the value itself
     * @param copied for the arrays whose clone it is
     * @return whether every definition of {@code value} loads one of these
     * fields from {@code this}, or hands on such a value or its clone
     */
    private boolean comesFromField(IR ir, Var value, Found found, Found copied) {
        if (!found.seen().add(value)) {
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
                    found.fields().add(field);
                    found.loads().add(load);
                }
            } else if (stmt instanceof Copy copy) {
                good = comesFromField(ir, copy.getRValue(), found, copied);
            } else if (stmt instanceof Cast cast) {
                good = comesFromField(ir, cast.getRValue().getValue(), found, copied);
            } else {
                good = stmt instanceof Invoke call && !call.isDynamic()
                        && call.getInvokeExp() instanceof InvokeInstanceExp exp
                        && exp.getBase().getType() instanceof ArrayType
                        && call.getMethodRef().getName().equals("clone")
                        && comesFromField(ir, exp.getBase(), copied, copied);
            }
            if (!good) {
                return false;
            }
        }
        return true;
    }

    /**
     * @return whether {@code load} runs only after a test that the array in
     * its field has no elements: it stands behind {@code if (length != 0)},
     * and no jump leads to it. The field does not change in between
     * ({@link MemberFieldValues#check}).
     */
    private static boolean isOfEmptyArray(IR ir, LoadField load) {
        int index = load.getIndex();
        if (index == 0 || !(ir.getStmt(index - 1) instanceof If test)
                || ir.stmts().anyMatch(stmt -> stmt instanceof JumpStmt && jumpsTo(stmt, load))) {
            return false;
        }
        ConditionExp condition = test.getCondition();
        return condition.getOperator() == ConditionExp.Op.NE
                && condition.getOperand2().isConst()
                && condition.getOperand2().getConstValue() instanceof IntLiteral zero && zero.getValue() == 0
                && allDefs(ir, condition.getOperand1(), stmt -> stmt instanceof Unary unary
                        && unary.getRValue() instanceof ArrayLengthExp length
                        && allDefs(ir, length.getBase(), def -> def instanceof LoadField other
                                && other.getFieldAccess() instanceof InstanceFieldAccess access
                                && access.getBase().equals(ir.getThis())
                                && Objects.equals(other.getFieldRef().resolveNullable(),
                                        load.getFieldRef().resolveNullable())));
    }

    private static boolean jumpsTo(Stmt jump, Stmt target) {
        return jump instanceof If test ? test.getTarget() == target
                : jump instanceof Goto to ? to.getTarget() == target
                : !(jump instanceof SwitchStmt choice) || choice.getTargets().contains(target)
                || choice.getDefaultTarget() == target;
    }

    private static boolean allDefs(IR ir, Var value, Predicate<Stmt> good) {
        List<Stmt> defs = ir.stmts().filter(stmt -> stmt.getDef().filter(value::equals).isPresent()).toList();
        return !defs.isEmpty() && defs.stream().allMatch(good);
    }

    // ---------- the return of a getter ----------

    @Override
    public boolean holds(CSCallSite site, JMethod callee) {
        return getterOf(callee) != null && covers(site.getCallSite());
    }

    /**
     * Any call that names such a getter, or the method of {@code Executable}
     * or {@code Member} that it overrides. The returns of its body hold the
     * values of all receivers, so the call gets only those of its own from
     * here, with every value of option {@code getter-inlining}.
     */
    @Override
    public boolean covers(Invoke invoke) {
        if (invoke.isDynamic() || invoke.getResult() == null) {
            return false;
        }
        JMethod target = invoke.getMethodRef().resolveNullable();
        return target != null && target.getParamCount() == 0 && !target.isStatic()
                && target.getReturnType() instanceof ReferenceType
                && (target.getDeclaringClass().getName().equals("java.lang.reflect.Executable")
                || target.getDeclaringClass().getName().equals("java.lang.reflect.Member")
                || getterOf(target) != null);
    }
}
