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
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.InvokeStatic;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

/**
 * The tests that a {@code Method} has passed on every path to the
 * {@code Method.invoke} called on it (option
 * {@code reflection-tested-methods}): its name, and annotations it has.
 * <pre>
 * for (Method m : type.getDeclaredMethods()) {
 *     if (m.isAnnotationPresent(Factory.class)) return m;   // or
 *     if (m.getName().equals("create")) found = m;
 * }
 * </pre>
 * Every definition of the variable that {@code invoke} is called on must be
 * the {@code null} constant, a copy of a variable tested before the copy, or
 * a static call each of whose returns gives the {@code null} constant or a
 * variable tested before the return; or, with option
 * {@code reflection-named-lookups}, the method must have been looked up by a
 * constant name ({@link NamedLookups}). A variable is tested before a
 * statement when the straight run of statements from its last definition to
 * that statement ({@link TestedConstructors#startOfRun}) holds the test and
 * a branch on it: no jump or exception handler enters the run, so every
 * path to the statement took every branch in it the way that stays in it.
 * <p>
 * {@code Method.getName}, {@code Method.isAnnotationPresent} and
 * {@code Method.getAnnotation} (tested against {@code null}) answer from the
 * class file of the method, which the analysis reads too: a target with
 * another name, or whose class file has no such annotation, is not the
 * method that passed. {@code Method.invoke} on {@code null} throws.
 * <p>
 * Premise of the option, as for {@link TestedConstructors}: no code of the
 * client or its libraries overwrites the private fields of the classes of
 * java.base (the name and annotations a {@code Method} holds).
 */
final class TestedMethods {

    private static final Logger logger = LoggerFactory.getLogger(TestedMethods.class);

    /**
     * What a method must have: every annotation type, and one of no names
     * (not tested) or exactly the names given.
     */
    record Tests(Set<String> annotations, Set<String> names) {

        boolean admits(JMethod target) {
            return annotations.stream().allMatch(target::hasAnnotation)
                    && names.stream().allMatch(target.getName()::equals);
        }
    }

    private final Map<Invoke, Optional<List<Tests>>> byCall = Maps.newMap();

    /** The calls whose tests are the names of their lookups. */
    private final Set<Invoke> named = Sets.newSet();

    /** The rule of option {@code reflection-named-lookups}, or null. */
    private final @Nullable NamedLookups lookups;

    TestedMethods(@Nullable NamedLookups lookups) {
        this.lookups = lookups;
    }

    /**
     * @return whether {@code target} fails the tests that every method
     * {@code invoke} is called on has passed
     */
    boolean refuses(Invoke invoke, JMethod target) {
        Optional<List<Tests>> known = byCall.get(invoke);
        if (known == null) {
            known = Optional.ofNullable(compute(invoke));
            byCall.put(invoke, known);
        }
        return known.isPresent() && known.get().stream().noneMatch(tests -> tests.admits(target));
    }

    /**
     * @return the option by which {@link #refuses} refuses targets of the call
     */
    String optionOf(Invoke invoke) {
        return named.contains(invoke) ? NamedLookups.OPTION : "reflection-tested-methods";
    }

    private @Nullable List<Tests> compute(Invoke invoke) {
        if (!(invoke.getInvokeExp() instanceof InvokeInstanceExp exp)
                || !"invoke".equals(invoke.getMethodRef().getName())
                || !ClassNames.METHOD.equals(invoke.getMethodRef().getDeclaringClass().getName())) {
            return null;
        }
        IR ir = invoke.getContainer().getIR();
        Var method = exp.getBase();
        Tests direct = testsBefore(ir, invoke, method);
        List<Tests> tests = direct != null ? List.of(direct) : ofDefinitions(ir, method);
        if (tests != null || lookups == null) {
            return tests;
        }
        Set<String> names = lookups.namesOf(ir, method);
        if (names == null) {
            return null;
        }
        logger.info("{}: {} calls only methods named {}", NamedLookups.OPTION, invoke, names);
        named.add(invoke);
        return names.stream().map(name -> new Tests(Set.of(), Set.of(name))).toList();
    }

    /**
     * @return the tests passed by each definition of {@code method} that
     * can give an object, or {@code null} when one of them is not tested
     */
    private static @Nullable List<Tests> ofDefinitions(IR ir, Var method) {
        if (method.isConst() || ir.isParam(method) || method.equals(ir.getThis())) {
            return null;
        }
        List<Tests> all = new ArrayList<>();
        for (Stmt stmt : ir) {
            if (stmt.getDef().filter(method::equals).isEmpty()
                    || stmt instanceof AssignLiteral literal && literal.getRValue() instanceof NullLiteral) {
                continue;
            }
            if (stmt instanceof Copy copy) {
                if (!addTests(ir, copy, copy.getRValue(), all)) {
                    return null;
                }
            } else if (!(stmt instanceof Invoke call) || !addReturned(call, all)) {
                return null;
            }
        }
        return all.isEmpty() ? null : all;
    }

    private static boolean addReturned(Invoke call, List<Tests> all) {
        if (call.isDynamic() || !(call.getInvokeExp() instanceof InvokeStatic)) {
            return false;
        }
        JMethod callee = call.getMethodRef().resolveNullable();
        if (callee == null || !callee.isStatic() || callee.isNative()
                || callee.getDeclaringClass().isPhantom()) {
            return false;
        }
        IR ir = callee.getIR();
        for (Stmt stmt : ir) {
            if (stmt instanceof Return ret
                    && (ret.getValue() == null || !addTests(ir, ret, ret.getValue(), all))) {
                return false;
            }
        }
        return true;
    }

    /**
     * Adds the tests {@code value} has passed before {@code use}; nothing
     * for the {@code null} constant.
     *
     * @return false when it has passed none
     */
    private static boolean addTests(IR ir, Stmt use, Var value, List<Tests> all) {
        if (value.isConst() && value.getConstValue() instanceof NullLiteral) {
            return true;
        }
        Tests tests = testsBefore(ir, use, value);
        return tests != null && all.add(tests);
    }

    private static @Nullable Tests testsBefore(IR ir, Stmt use, Var method) {
        if (!isMethod(method)) {
            return null;
        }
        int from = TestedConstructors.startOfRun(ir, use, method);
        return from < 0 ? null : testsInRun(ir, from, use, method);
    }

    static boolean isMethod(Var value) {
        return ClassNames.METHOD.equals(value.getType().getName());
    }

    static boolean isMethod(CSObj obj) {
        return ClassNames.METHOD.equals(obj.getObject().getType().getName());
    }

    /**
     * The tests that the method {@code copy} copies has passed on every path
     * to it, as far as the run of statements right before it shows them.
     * <p>
     * The run starts at a statement where control can come in from elsewhere
     * (or behind a definition of the variable or a statement that never
     * falls through) and no jump or handler enters it after that statement.
     * So every path to the copy passes the whole run, and the variable is
     * not defined in it: the tests read there answered for the method that
     * is copied. Where the variable got it does not matter, so unlike
     * {@link TestedConstructors#startOfRun} the run need not reach a
     * definition (the second test of an else-if chain starts at a jump
     * target).
     *
     * @return the tests, or {@code null} when there are none
     */
    static @Nullable Tests testsBeforeCopy(Copy copy) {
        return testsBeforeUse(copy, copy.getRValue());
    }

    /**
     * As {@link #testsBeforeCopy}, for any statement that uses
     * {@code method}.
     */
    static @Nullable Tests testsBeforeUse(Stmt use, Var method) {
        IR ir = method.getMethod().getIR();
        int start = use.getIndex();
        while (start > 0 && !ArgumentSlots.isEnteredBetween(ir, start - 1, start)) {
            Stmt before = ir.getStmt(start - 1);
            if (!before.canFallThrough() || before.getDef().filter(method::equals).isPresent()) {
                break;
            }
            start--;
        }
        return testsInRun(ir, start - 1, use, method);
    }

    /**
     * @return the tests of {@code method} between statement {@code from}
     * and {@code use}, both exclusive, or {@code null} when there are none
     */
    private static @Nullable Tests testsInRun(IR ir, int from, Stmt use, Var method) {
        Set<String> annotations = Sets.newSet();
        Set<String> names = Sets.newSet();
        for (Stmt stmt : ir.getStmts().subList(from + 1, use.getIndex())) {
            Invoke test = stmt instanceof If branch ? answeredTrue(ir, from, branch) : null;
            if (test != null && test.getInvokeExp() instanceof InvokeInstanceExp exp
                    && exp.getArgCount() == 1) {
                addAnnotation(test, exp, method, annotations);
                addName(ir, from, test, exp, method, names);
            }
            Invoke found = stmt instanceof If branch ? answeredNotNull(ir, from, branch) : null;
            if (found != null && found.getInvokeExp() instanceof InvokeInstanceExp exp
                    && exp.getArgCount() == 1) {
                addFoundAnnotation(found, exp, method, annotations);
            }
        }
        return annotations.isEmpty() && names.isEmpty() ? null : new Tests(annotations, names);
    }

    /**
     * @return the call of the run whose answer is true when {@code branch}
     * does not jump, or {@code null}
     */
    private static @Nullable Invoke answeredTrue(IR ir, int from, If branch) {
        ConditionExp condition = branch.getCondition();
        return condition.getOperator() == ConditionExp.Op.EQ
                && ArgumentSlots.constantInt(condition.getOperand2()) == 0
                ? callInRun(ir, from, branch, condition.getOperand1()) : null;
    }

    /**
     * @return the call of the run whose answer, cast or not, is not null when
     * {@code branch} does not jump, or {@code null}
     */
    private static @Nullable Invoke answeredNotNull(IR ir, int from, If branch) {
        ConditionExp condition = branch.getCondition();
        Var answer = condition.getOperand1();
        if (condition.getOperator() != ConditionExp.Op.EQ
                || !condition.getOperand2().isConst()
                || !(condition.getOperand2().getConstValue() instanceof NullLiteral)) {
            return null;
        }
        Stmt use = branch;
        if (EmptyArrays.soleDefinition(ir, answer) instanceof Cast cast
                && from < cast.getIndex() && cast.getIndex() < branch.getIndex()) {
            use = cast;
            answer = cast.getRValue().getValue();
        }
        return callInRun(ir, from, use, answer);
    }

    /**
     * @return the call that gives {@code result}, its only definition, when
     * it stands between {@code from} and {@code use}, else {@code null}
     */
    private static @Nullable Invoke callInRun(IR ir, int from, Stmt use, Var result) {
        return EmptyArrays.soleDefinition(ir, result) instanceof Invoke call && !call.isDynamic()
                && from < call.getIndex() && call.getIndex() < use.getIndex() ? call : null;
    }

    private static void addAnnotation(Invoke test, InvokeInstanceExp exp, Var method, Set<String> annotations) {
        if ("isAnnotationPresent".equals(test.getMethodRef().getName())) {
            addTestedAnnotation(exp, method, annotations);
        }
    }

    private static void addFoundAnnotation(Invoke test, InvokeInstanceExp exp, Var method, Set<String> annotations) {
        if ("getAnnotation".equals(test.getMethodRef().getName())) {
            addTestedAnnotation(exp, method, annotations);
        }
    }

    private static void addTestedAnnotation(InvokeInstanceExp exp, Var method, Set<String> annotations) {
        if (exp.getBase().equals(method)
                && exp.getArg(0).isConst()
                && exp.getArg(0).getConstValue() instanceof ClassLiteral literal) {
            annotations.add(literal.getTypeValue().getName());
        }
    }

    /**
     * Adds the name when {@code test} is {@code method.getName().equals("name")}
     * or {@code "name".equals(method.getName())}.
     */
    private static void addName(IR ir, int from, Invoke test, InvokeInstanceExp exp, Var method,
                                Set<String> names) {
        if (!"equals".equals(test.getMethodRef().getName())) {
            return;
        }
        Var constant = exp.getBase().isConst() ? exp.getBase() : exp.getArg(0);
        Var name = exp.getBase().isConst() ? exp.getArg(0) : exp.getBase();
        Invoke getName = callInRun(ir, from, test, name);
        if (constant.isConst() && constant.getConstValue() instanceof StringLiteral text
                && getName != null && "getName".equals(getName.getMethodRef().getName())
                && ClassNames.METHOD.equals(getName.getMethodRef().getDeclaringClass().getName())
                && getName.getInvokeExp() instanceof InvokeInstanceExp receiver
                && receiver.getBase().equals(method)) {
            names.add(text.getString());
        }
    }
}
