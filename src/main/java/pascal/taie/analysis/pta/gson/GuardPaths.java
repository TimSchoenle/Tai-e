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

package pascal.taie.analysis.pta.gson;

import org.jspecify.annotations.Nullable;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.Literal;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.ExceptionEntry;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.JumpStmt;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;
import java.util.Set;
import java.util.function.Predicate;

/**
 * Paths through the statements of one method for option
 * {@code gson-reflect-guards}: which statements run when a variable is
 * known to be zero (false) or non-zero (true) at every test of it, and the
 * int constant a variable holds. Edges: jumps, fall-through, and from every
 * statement in the range of an exception entry to its handler.
 */
final class GuardPaths {

    private GuardPaths() {
    }

    /**
     * @param assumed  the variable whose value is assumed at every
     *                 {@code if (assumed == 0)} or {@code if (assumed != 0)},
     *                 or null for none
     * @param nonZero  the assumed value: non-zero (true) or zero (false)
     * @param barrier  statements whose successors are not followed
     * @return the statements reachable from the first statement of the
     * method under the assumption
     */
    static Set<Stmt> reachable(IR ir, @Nullable Var assumed, boolean nonZero,
                               Predicate<Stmt> barrier) {
        List<Stmt> stmts = ir.getStmts();
        return stmts.isEmpty() ? Sets.newSet()
                : reachableFrom(ir, stmts.get(0), assumed, nonZero, barrier);
    }

    /**
     * As {@link #reachable}, from {@code start} (included) instead of the
     * first statement.
     */
    static Set<Stmt> reachableFrom(IR ir, Stmt start, @Nullable Var assumed, boolean nonZero,
                                   Predicate<Stmt> barrier) {
        Set<Stmt> seen = Sets.newSet();
        Deque<Stmt> work = new ArrayDeque<>();
        work.add(start);
        while (true) {
            while (!work.isEmpty()) {
                Stmt stmt = work.poll();
                if (!seen.add(stmt) || barrier.test(stmt)) {
                    continue;
                }
                work.addAll(successors(ir, stmt, assumed, nonZero));
            }
            for (ExceptionEntry entry : ir.getExceptionEntries()) {
                if (!seen.contains(entry.handler()) && covers(entry, seen)) {
                    work.add(entry.handler());
                }
            }
            if (work.isEmpty()) {
                return seen;
            }
        }
    }

    private static boolean covers(ExceptionEntry entry, Set<Stmt> seen) {
        int start = entry.start().getIndex();
        int end = entry.end().getIndex();
        for (Stmt stmt : seen) {
            int i = stmt.getIndex();
            if (i >= start && i < end) {
                return true;
            }
        }
        return false;
    }

    private static List<Stmt> successors(IR ir, Stmt stmt, @Nullable Var assumed, boolean nonZero) {
        List<Stmt> out = new ArrayList<>();
        Stmt next = stmt.getIndex() + 1 < ir.getStmts().size()
                ? ir.getStmt(stmt.getIndex() + 1) : null;
        if (stmt instanceof If ifStmt && assumed != null) {
            Boolean jumps = jumps(ir, ifStmt.getCondition(), assumed, nonZero);
            if (jumps != null) {
                if (jumps) {
                    out.add(ifStmt.getTarget());
                } else if (next != null) {
                    out.add(next);
                }
                return out;
            }
        }
        if (stmt instanceof JumpStmt jump) {
            out.addAll(jump.getTargets());
        }
        if (stmt.canFallThrough() && next != null) {
            out.add(next);
        }
        return out;
    }

    /**
     * @return whether the test jumps under the assumption, or null if it
     * is not a test of the variable against 0
     */
    private static @Nullable Boolean jumps(IR ir, ConditionExp cond, Var assumed, boolean nonZero) {
        Var other;
        if (cond.getOperand1() == assumed) {
            other = cond.getOperand2();
        } else if (cond.getOperand2() == assumed) {
            other = cond.getOperand1();
        } else {
            return null;
        }
        Integer value = intConstant(ir, other);
        if (value == null || value != 0) {
            return null;
        }
        return switch (cond.getOperator()) {
            case EQ -> !nonZero;
            case NE -> nonZero;
            default -> null;
        };
    }

    /**
     * @return the int constant the variable always holds, or null
     */
    static @Nullable Integer intConstant(IR ir, Var var) {
        if (var.isConst()) {
            Literal literal = var.getConstValue();
            return literal instanceof IntLiteral i ? i.getValue() : null;
        }
        Integer value = null;
        for (Stmt stmt : defs(ir, var)) {
            if (!(stmt instanceof AssignLiteral assign)
                    || !(assign.getRValue() instanceof IntLiteral literal)
                    || value != null && value != literal.getValue()) {
                return null;
            }
            value = literal.getValue();
        }
        return value;
    }

    /**
     * @return the statements that define the variable
     */
    static List<Stmt> defs(IR ir, Var var) {
        List<Stmt> out = new ArrayList<>();
        for (Stmt stmt : ir.getStmts()) {
            if (stmt.getDef().orElse(null) == var) {
                out.add(stmt);
            }
        }
        return out;
    }
}
