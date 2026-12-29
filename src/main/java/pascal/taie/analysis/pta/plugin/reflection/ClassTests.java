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

import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.BitSet;
import java.util.Collection;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Predicate;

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
 * The tests are those of {@link #TESTS}. A method that returns only if its
 * parameter passed one ({@code Handler} above) is a test, too, for the
 * variable given to it, where the call names that method exactly (a
 * constructor, a private or a static method). The result is used at two
 * kinds of statements:
 * <ul>
 * <li>a store of the variable into a field, static or not, hands on only the
 * classes that pass ({@link TestedClassStores});
 * <li>an interface of a proxy is made only from a class that passes, if the
 * tests stand before {@code newProxyInstance} ({@link ProxyModel}).
 * </ul>
 * Other uses (arguments, copies, returns, array elements, calls on the
 * variable) keep everything.
 * <p>
 * Read from the bytecode alone, by reachability: with the ways on which the
 * test answered true cut, the statement cannot be reached from the
 * definition of the variable (the entry of the method for a parameter that
 * is never assigned). Every handler counts as reached without a test, since
 * the exception table of the IR can leave out a range that holds no
 * statement of the IR.
 * <p>
 * The tests answer from the class file, which the analysis reads too, so no
 * premise is needed. The literal {@code getClass()} gives for an object
 * known by its declared type only stands for the subtypes, too; but no
 * object has an interface as its class, so it never stands for one that
 * passes. A {@code Class} object of no known class, or of one that is not in
 * the world, passes; a store behind {@code isAnnotation()} hands on both as
 * the unknown annotation type, whose member arrays hold the members of the
 * annotation types of the world. A store has a filtered and an unfiltered
 * flow between the same pointers when two statements differ in their tests,
 * so the option needs {@code pfg-transfer-union}.
 */
final class ClassTests {

    static final String OPTION = "class-tests";

    static final String IS_ANNOTATION = "isAnnotation";

    /**
     * The tests by the name of the method of {@code Class}. Only tests that
     * no class of an object passes: see the class comment.
     */
    private static final Map<String, Predicate<JClass>> TESTS = Map.of(
            IS_ANNOTATION, c -> Modifier.hasAnnotation(c.getModifiers()),
            "isInterface", JClass::isInterface);

    /**
     * The tests a parameter has passed whenever its method returns. A method
     * that is being looked at has none, so a recursion proves nothing.
     */
    private final Map<Var, Set<String>> ofReturn = Maps.newMap();

    /**
     * @return the names of the tests that the class in {@code param}, a
     * parameter that is never assigned, has passed on every path to
     * {@code use}; none for any other variable
     */
    Set<String> passedByParamBefore(Stmt use, Var param) {
        IR ir = param.getMethod().getIR();
        return ir.isParam(param) && isClass(param) ? passedBefore(ir, use, param) : Set.of();
    }

    /**
     * @return whether a class of type {@code type} passes {@code tests}; an
     * array class and a primitive type pass none of them
     */
    static boolean admits(Set<String> tests, Type type) {
        return isMissing(type) || type instanceof ClassType classType
                && tests.stream().allMatch(test -> TESTS.get(test).test(classType.getJClass()));
    }

    /**
     * @return whether {@code type} is a class that is not in the world
     */
    static boolean isMissing(Type type) {
        return type instanceof ClassType classType
                && (classType.getJClass() == null || classType.getJClass().isPhantom());
    }

    static boolean isClass(Var value) {
        return ClassNames.CLASS.equals(value.getType().getName());
    }

    /**
     * @return the names of the tests that {@code value} has passed on every
     * path to {@code use}
     */
    Set<String> passedBefore(IR ir, Stmt use, Var value) {
        return passed(ir, value, List.of(use));
    }

    private Set<String> passedAtReturn(JMethod method, int index) {
        if (method.isAbstract() || method.isNative() || method.getDeclaringClass().isPhantom()
                || !ClassNames.CLASS.equals(method.getParamType(index).getName())) {
            return Set.of();
        }
        IR ir = method.getIR();
        Var param = ir.getParam(index);
        Set<String> known = ofReturn.putIfAbsent(param, Set.of());
        if (known == null) {
            known = passed(ir, param, ir.getStmts().stream().filter(Return.class::isInstance).toList());
            ofReturn.put(param, known);
        }
        return known;
    }

    /**
     * @return the names of the tests that {@code value} has passed on every
     * path to each of {@code uses}
     */
    private Set<String> passed(IR ir, Var value, List<Stmt> uses) {
        List<Stmt> starts = startsOf(ir, value);
        if (starts.isEmpty() || uses.isEmpty()) {
            return Set.of();
        }
        Set<String> passed = new TreeSet<>();
        for (String test : TESTS.keySet()) {
            Set<Stmt> cuts = Sets.newSet();
            for (Stmt stmt : ir) {
                if (stmt instanceof If branch && answers(ir, starts, branch, value, test)
                        || stmt instanceof Invoke call && returnsOnlyFor(call, value, test)) {
                    cuts.add(stmt);
                }
            }
            if (!cuts.isEmpty()) {
                BitSet reached = reach(ir, starts, cuts);
                if (uses.stream().noneMatch(use -> reached.get(use.getIndex()))) {
                    passed.add(test);
                }
            }
        }
        return passed;
    }

    /**
     * @return where control can be with a new value in {@code value} that no
     * test has seen, or nothing if its definition is not the only one
     */
    private static List<Stmt> startsOf(IR ir, Var value) {
        int first;
        if (ir.isParam(value)) {
            if (ir.getStmts().stream().anyMatch(s -> s.getDef().filter(value::equals).isPresent())) {
                return List.of();
            }
            first = 0;
        } else {
            Stmt definition = EmptyArrays.soleDefinition(ir, value);
            if (definition == null || !definition.canFallThrough()) {
                return List.of();
            }
            first = definition.getIndex() + 1;
        }
        Deque<Stmt> starts = new ArrayDeque<>();
        starts.add(ir.getStmt(first));
        ir.getStmts().stream().filter(Catch.class::isInstance).forEach(starts::add);
        return List.copyOf(starts);
    }

    /**
     * @return whether {@code branch} asks for the answer of {@code test} on
     * {@code value} as it is there: its answer has one definition, the call
     * of the test, and no path from a new value of {@code value} leads to the
     * branch around that call
     */
    private static boolean answers(IR ir, Collection<Stmt> starts, If branch, Var value, String test) {
        ConditionExp condition = branch.getCondition();
        ConditionExp.Op op = condition.getOperator();
        return (op == ConditionExp.Op.EQ || op == ConditionExp.Op.NE)
                && ArgumentSlots.constantInt(condition.getOperand2()) == 0
                && EmptyArrays.soleDefinition(ir, condition.getOperand1()) instanceof Invoke call
                && !call.isDynamic()
                && call.getInvokeExp() instanceof InvokeInstanceExp exp
                && exp.getBase().equals(value)
                && exp.getArgCount() == 0
                && test.equals(call.getMethodRef().getName())
                && ClassNames.CLASS.equals(call.getMethodRef().getDeclaringClass().getName())
                && !reach(ir, starts, Set.of(call)).get(branch.getIndex());
    }

    private boolean returnsOnlyFor(Invoke call, Var value, String test) {
        if (call.isDynamic()) {
            return false;
        }
        InvokeExp exp = call.getInvokeExp();
        JMethod callee = exp.getArgs().contains(value) ? call.getMethodRef().resolveNullable() : null;
        if (callee == null || exp.getArgCount() != callee.getParamCount()
                || !(callee.isConstructor() || callee.isPrivate() || callee.isStatic())) {
            return false;
        }
        for (int i = 0; i < exp.getArgCount(); ++i) {
            if (exp.getArg(i).equals(value) && passedAtReturn(callee, i).contains(test)) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return the statements that can be reached from {@code starts}. A
     * branch in {@code cuts} is left only the way on which its test answered
     * false, a call in {@code cuts} never.
     */
    private static BitSet reach(IR ir, Collection<Stmt> starts, Set<? extends Stmt> cuts) {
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
