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
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.Collection;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Option {@code class-tests}: a {@code Class} variable that every path to a
 * statement reaches only after a test of the class answered true holds, at
 * that statement, only classes that pass the test.
 * <pre>
 * Handler(Class&lt;?&gt; type) {
 *     if (!type.isAnnotation()) {
 *         throw new IllegalArgumentException();
 *     }
 *     this.type = type;                   // only annotation types
 * }
 * </pre>
 * The tests are those of {@link ClassTest}. A method that returns only if its
 * parameter passed one ({@code Handler} above) is a test, too, for the
 * variable given to it, where the call names that method exactly (a
 * constructor, a private or a static method). The result is used at these
 * statements:
 * <ul>
 * <li>a store of the variable into a field, static or not, hands on only the
 * classes that pass, and so does an argument of a call
 * ({@link TestedClasses});
 * <li>a lookup of members, or {@code newInstance()}, called on the variable
 * is asked only of the classes that pass;
 * <li>an interface of a proxy is made only from a class that passes, if the
 * tests stand before {@code newProxyInstance} ({@link ProxyModel}).
 * </ul>
 * These uses keep everything, so they lose no fact but can hand on a class
 * that fails the test: a value returned, copied, cast, stored into an array
 * or captured by a function, and the other calls on the variable, also
 * those that give further classes ({@code getInterfaces},
 * {@code getSuperclass}).
 * <p>
 * Read from the bytecode alone, by reachability: with the ways on which the
 * test answered true cut, the statement cannot be reached from the
 * definition of the variable (each one, if it has several; the entry of the
 * method for a parameter). What a method tells about the class it was given
 * holds only if no statement assigns the parameter: behind an assignment the
 * tests see another class than the caller has. Every handler counts as reached without a test, since
 * the exception table of the IR can leave out a range that holds no
 * statement of the IR.
 * <p>
 * The tests answer from the class file, which the analysis reads too, so no
 * premise is needed. The literal {@code getClass()} gives for an object
 * known by its declared type only stands for the subtypes, too: it stays if
 * one of them passes ({@link ClassTest#mayPass}). A {@code Class} object of
 * no known class, or of one that is not in the world, passes; so does an
 * object that names a call whose class is not given. Behind
 * {@code isAnnotation()} both are handed on as the unknown annotation type,
 * whose member arrays hold the members of the
 * annotation types of the world. A store has a filtered and an unfiltered
 * flow between the same pointers when two statements differ in their tests,
 * so the option needs {@code pfg-transfer-union}.
 */
final class ClassTests {

    static final String OPTION = "class-tests";

    /**
     * Adds the tests {@code isEnum()}, {@code isArray()} and
     * {@code isPrimitive()}.
     */
    static final String KINDS_OPTION = "class-tests-kinds";

    private final boolean withKinds;

    /**
     * @param withKinds whether the tests of {@link #KINDS_OPTION} count
     */
    ClassTests(boolean withKinds) {
        this.withKinds = withKinds;
    }

    /**
     * The tests a parameter has passed whenever its method returns. A method
     * that is being looked at has none, so a recursion proves nothing.
     */
    private final Map<Var, Set<ClassTest>> ofReturn = Maps.newMap();

    /**
     * @return the tests that the class given to {@code param}, a
     * parameter that is never assigned, has passed on every path to
     * {@code use}; none for any other variable
     */
    Set<ClassTest> passedByParamBefore(Stmt use, Var param) {
        IR ir = param.getMethod().getIR();
        return ir.isParam(param) && isClass(param) && !isAssigned(ir, param)
                ? passedBefore(ir, use, param) : Set.of();
    }

    private static boolean isAssigned(IR ir, Var param) {
        return ir.stmts().anyMatch(stmt -> stmt.getDef().filter(param::equals).isPresent());
    }

    static boolean isClass(Var value) {
        return ClassNames.CLASS.equals(value.getType().getName());
    }

    /**
     * @return the tests that {@code value} has passed on every
     * path to {@code use}
     */
    Set<ClassTest> passedBefore(IR ir, Stmt use, Var value) {
        return passed(ir, value, List.of(use));
    }

    private Set<ClassTest> passedAtReturn(JMethod method, int index) {
        if (method.isAbstract() || method.isNative() || method.getDeclaringClass().isPhantom()
                || !ClassNames.CLASS.equals(method.getParamType(index).getName())) {
            return Set.of();
        }
        IR ir = method.getIR();
        Var param = ir.getParam(index);
        if (isAssigned(ir, param)) {
            return Set.of();
        }
        Set<ClassTest> known = ofReturn.putIfAbsent(param, Set.of());
        if (known == null) {
            known = passed(ir, param, ir.getStmts().stream().filter(Return.class::isInstance).toList());
            ofReturn.put(param, known);
        }
        return known;
    }

    /**
     * @return the tests that {@code value} has passed on every path to each
     * of {@code uses}
     */
    private Set<ClassTest> passed(IR ir, Var value, List<Stmt> uses) {
        List<Stmt> starts = startsOf(ir, value);
        if (starts.isEmpty() || uses.isEmpty()) {
            return Set.of();
        }
        // the statements that a class can leave only one way, or not at all,
        // without having passed the test
        MultiMap<ClassTest, Stmt> cuts = Maps.newMultiMap(Maps.newLinkedHashMap());
        for (Stmt stmt : ir) {
            if (stmt instanceof If branch) {
                ClassTest test = answered(ir, starts, branch, value);
                if (test != null) {
                    cuts.put(test, stmt);
                }
            } else if (stmt instanceof Invoke call) {
                passedAtReturn(call, value).forEach(test -> cuts.put(test, stmt));
            }
        }
        Set<ClassTest> passed = Sets.newLinkedSet();
        for (ClassTest test : cuts.keySet()) {
            BitSet reached = reach(ir, starts, cuts.get(test));
            if (uses.stream().noneMatch(use -> reached.get(use.getIndex()))) {
                passed.add(test);
            }
        }
        return passed;
    }

    /**
     * @return where control can be with a new value in {@code value} that no
     * test has seen: behind each of its definitions, at the entry of the
     * method for a parameter, and in every handler
     */
    private static List<Stmt> startsOf(IR ir, Var value) {
        if (value.isConst() || value.equals(ir.getThis())) {
            return List.of();
        }
        List<Stmt> starts = new ArrayList<>();
        if (ir.isParam(value)) {
            starts.add(ir.getStmt(0));
        }
        for (Stmt stmt : ir) {
            if (stmt instanceof Catch
                    || stmt.getDef().filter(value::equals).isPresent() && !stmt.canFallThrough()) {
                starts.add(stmt);
            } else if (stmt.getDef().filter(value::equals).isPresent()) {
                starts.add(ir.getStmt(stmt.getIndex() + 1));
            }
        }
        return starts;
    }

    /**
     * @return the test whose answer on {@code value} as it is there
     * {@code branch} asks for, or null: the answer has one definition, the
     * call of the test, and no path from a new value of {@code value} leads
     * to the branch around that call
     */
    private @Nullable ClassTest answered(IR ir, Collection<Stmt> starts, If branch, Var value) {
        ConditionExp condition = branch.getCondition();
        ConditionExp.Op op = condition.getOperator();
        if ((op == ConditionExp.Op.EQ || op == ConditionExp.Op.NE)
                && ArgumentSlots.constantInt(condition.getOperand2()) == 0
                && EmptyArrays.soleDefinition(ir, condition.getOperand1()) instanceof Invoke call) {
            ClassTest test = testOf(ir, call, value);
            return test != null && !reach(ir, starts, Set.of(call)).get(branch.getIndex()) ? test : null;
        }
        return null;
    }

    /**
     * @return the test of {@code value} that {@code call} is, or null
     */
    private @Nullable ClassTest testOf(IR ir, Invoke call, Var value) {
        if (call.isDynamic() || !(call.getInvokeExp() instanceof InvokeInstanceExp exp)
                || !ClassNames.CLASS.equals(call.getMethodRef().getDeclaringClass().getName())) {
            return null;
        }
        return switch (call.getMethodRef().getSubsignature().toString()) {
            case "boolean isEnum()" -> withKinds && exp.getBase().equals(value) ? ClassTest.ENUM : null;
            case "boolean isArray()" -> withKinds && exp.getBase().equals(value) ? ClassTest.ARRAY : null;
            case "boolean isPrimitive()" -> withKinds && exp.getBase().equals(value) ? ClassTest.PRIMITIVE : null;
            case "boolean isAnnotation()" -> exp.getBase().equals(value) ? ClassTest.ANNOTATION : null;
            case "boolean isInterface()" -> exp.getBase().equals(value) ? ClassTest.INTERFACE : null;
            case "boolean isAssignableFrom(java.lang.Class)" -> {
                ClassLiteral bound = exp.getArg(0).equals(value) ? literalOf(ir, exp.getBase()) : null;
                yield bound == null ? null : ClassTest.assignableTo(bound.getTypeValue());
            }
            default -> null;
        };
    }

    private static @Nullable ClassLiteral literalOf(IR ir, Var value) {
        if (value.isConst()) {
            return value.getConstValue() instanceof ClassLiteral literal ? literal : null;
        }
        return EmptyArrays.soleDefinition(ir, value) instanceof AssignLiteral assign
                && assign.getRValue() instanceof ClassLiteral literal ? literal : null;
    }

    /**
     * @return the tests that {@code value} has passed whenever {@code call},
     * which is given it, returns
     */
    private Set<ClassTest> passedAtReturn(Invoke call, Var value) {
        if (call.isDynamic()) {
            return Set.of();
        }
        InvokeExp exp = call.getInvokeExp();
        JMethod callee = exp.getArgs().contains(value) ? call.getMethodRef().resolveNullable() : null;
        if (callee == null || exp.getArgCount() != callee.getParamCount()
                || !(callee.isConstructor() || callee.isPrivate() || callee.isStatic())) {
            return Set.of();
        }
        Set<ClassTest> passed = Sets.newLinkedSet();
        for (int i = 0; i < exp.getArgCount(); ++i) {
            if (exp.getArg(i).equals(value)) {
                passed.addAll(passedAtReturn(callee, i));
            }
        }
        return passed;
    }

    /**
     * @return the statements that can be reached from {@code starts}. A
     * branch in {@code cuts} is left only the way on which its test answered
     * false, a call in {@code cuts} never.
     */
    private static BitSet reach(IR ir, Collection<Stmt> starts, Collection<? extends Stmt> cuts) {
        BitSet reached = new BitSet(ir.getStmts().size());
        Deque<Stmt> work = new ArrayDeque<>(starts);
        while (!work.isEmpty()) {
            Stmt stmt = work.pop();
            if (reached.get(stmt.getIndex())) {
                continue;
            }
            reached.set(stmt.getIndex());
            boolean cut = cuts.contains(stmt);
            boolean falls = stmt.canFallThrough();
            if (stmt instanceof If branch) {
                boolean jumpsWhenFalse = branch.getCondition().getOperator() == ConditionExp.Op.EQ;
                if (!cut || jumpsWhenFalse) {
                    work.add(branch.getTarget());
                }
                falls = !cut || !jumpsWhenFalse;
            } else if (stmt instanceof Goto jump) {
                work.add(jump.getTarget());
            } else if (stmt instanceof SwitchStmt choice) {
                work.addAll(choice.getTargets());
                work.add(choice.getDefaultTarget());
            } else if (cut) {
                falls = false;
            }
            if (falls) {
                work.add(ir.getStmt(stmt.getIndex() + 1));
            }
        }
        return reached;
    }
}
