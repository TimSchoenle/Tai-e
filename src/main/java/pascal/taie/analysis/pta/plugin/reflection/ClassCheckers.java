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
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.BitSet;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

/**
 * Finds the methods that return only if a {@code Class} parameter is
 * identical to one of a set of class literals.
 * <pre>
 * static void check(Class&lt;?&gt; c) {
 *     if (c != A.class &amp;&amp; c != B.class) {
 *         throw new IllegalArgumentException();
 *     }
 * }
 * </pre>
 * Read from the bytecode alone: the parameter is never assigned, and no
 * {@code return} can be reached from the entry without passing the equal side
 * of a comparison {@code parameter == literal}. Every handler of the method
 * counts as reached without it: the exception table of the IR can leave out
 * a range that holds only the last statement, or no statement of the IR.
 */
final class ClassCheckers {

    private final Map<Var, Optional<Set<ClassLiteral>>> byParam = Maps.newMap();

    /**
     * @return the literals argument {@code index} is identical to one of when
     * {@code method} returns, or {@code null} when that is not proven
     */
    @Nullable Set<ClassLiteral> literalsOf(JMethod method, int index) {
        if (method.isAbstract() || method.isNative() || method.getDeclaringClass().isPhantom()
                || !ClassNames.CLASS.equals(method.getParamType(index).getName())) {
            return null;
        }
        IR ir = method.getIR();
        return byParam.computeIfAbsent(ir.getParam(index), param -> Optional.ofNullable(compute(ir, param)))
                .orElse(null);
    }

    private static @Nullable Set<ClassLiteral> compute(IR ir, Var param) {
        List<Stmt> stmts = ir.getStmts();
        if (stmts.stream().anyMatch(s -> s.getDef().filter(param::equals).isPresent())) {
            return null;
        }
        Set<ClassLiteral> literals = Sets.newLinkedSet();
        // the statements reached while the parameter may still be any class
        BitSet reached = new BitSet(stmts.size());
        Deque<Stmt> work = new ArrayDeque<>();
        work.add(ir.getStmt(0));
        stmts.stream().filter(Catch.class::isInstance).forEach(work::add);
        while (!work.isEmpty()) {
            Stmt stmt = work.pop();
            int index = stmt.getIndex();
            if (reached.get(index)) {
                continue;
            }
            reached.set(index);
            if (stmt instanceof Return) {
                return null;
            }
            ClassLiteral literal = stmt instanceof If branch ? comparedWith(branch, param) : null;
            if (literal != null) {
                literals.add(literal);
                If branch = (If) stmt;
                boolean jumpsWhenEqual = branch.getCondition().getOperator() == ConditionExp.Op.EQ;
                work.add(jumpsWhenEqual ? stmts.get(index + 1) : branch.getTarget());
            } else {
                addSuccessors(stmts, stmt, work);
            }
        }
        return literals.isEmpty() ? null : literals;
    }

    private static void addSuccessors(List<Stmt> stmts, Stmt stmt, Deque<Stmt> work) {
        if (stmt instanceof If branch) {
            work.add(branch.getTarget());
        } else if (stmt instanceof Goto jump) {
            work.add(jump.getTarget());
        } else if (stmt instanceof SwitchStmt choice) {
            work.addAll(choice.getTargets());
            work.add(choice.getDefaultTarget());
        }
        if (stmt.canFallThrough()) {
            work.add(stmts.get(stmt.getIndex() + 1));
        }
    }

    /**
     * @return the literal {@code branch} compares {@code param} with, or
     * {@code null} when it does something else
     */
    private static @Nullable ClassLiteral comparedWith(If branch, Var param) {
        ConditionExp condition = branch.getCondition();
        ConditionExp.Op op = condition.getOperator();
        if (op != ConditionExp.Op.EQ && op != ConditionExp.Op.NE) {
            return null;
        }
        Var left = condition.getOperand1();
        Var right = condition.getOperand2();
        Var other = left.equals(param) ? right : right.equals(param) ? left : null;
        return other != null && other.isConst() && other.getConstValue() instanceof ClassLiteral literal
                ? literal : null;
    }
}
