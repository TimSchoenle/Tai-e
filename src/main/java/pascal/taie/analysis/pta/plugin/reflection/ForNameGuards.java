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
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.ExceptionEntry;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.JumpStmt;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.ClassType;
import pascal.taie.util.collection.Maps;

import java.util.ArrayDeque;
import java.util.BitSet;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Optional;

/**
 * Option {@code service-loader-providers} (lane s118 sl4, B): the bound of
 * the class that a {@code Class.forName} call gives when the program uses
 * its result only after checking it with {@code L.isAssignableFrom}, read
 * from the IR (the bytecode) of the calling method at analysis time:
 * <pre>
 *   c = Class.forName(...);          // the only definition of c
 *   r = L.class.isAssignableFrom(c);  // L a class literal of a non-phantom class
 *   if (r ...) ...                    // the only use of r
 * </pre>
 * with nothing between them but literal assignments and no jump into them,
 * and no use of {@code c} reachable from the call except through the edge
 * of the branch on which {@code r} is true. Any other shape gives no bound
 * (the call keeps the unknown class).
 * <p>
 * Soundness: the unknown class that the call gives stands for the values of
 * {@code c}. A value flows on only through a use of {@code c}; every use
 * but the check is reached from the definition only through the true edge
 * of the branch, and on that path {@code c} is not redefined (one
 * definition, no jump into the straight run from the definition to the
 * branch), so the value used there is one for which
 * {@code L.isAssignableFrom} returned true: {@code L} itself or a subtype of
 * it. The check itself reads its argument and lets nothing flow on. The
 * successors are over-approximated: every handler that covers a reached
 * statement is reached, so the search may reject a sound shape but never
 * accepts an unsound one.
 */
final class ForNameGuards {

    static final String IS_ASSIGNABLE_FROM = "<java.lang.Class: boolean isAssignableFrom(java.lang.Class)>";

    /**
     * The bound read for each call, empty for a call of another shape.
     */
    private final Map<Invoke, Optional<JClass>> bounds = Maps.newMap();

    /**
     * @return the bound of the class that {@code forName} gives, or
     * {@code null} when its result is not used only behind a check
     */
    @Nullable JClass boundOf(Invoke forName) {
        return bounds.computeIfAbsent(forName, ForNameGuards::readBound).orElse(null);
    }

    static Optional<JClass> readBound(Invoke forName) {
        Var c = forName.getResult();
        if (c == null) {
            return Optional.empty();
        }
        IR ir = forName.getContainer().getIR();
        List<Stmt> stmts = ir.getStmts();
        if (ir.getParams().contains(c) || c == ir.getThis() || defs(stmts, c) != 1) {
            return Optional.empty();
        }
        int i = forName.getIndex() + 1;
        while (i < stmts.size() && stmts.get(i) instanceof AssignLiteral) {
            i++;
        }
        if (i + 1 >= stmts.size() || !(stmts.get(i) instanceof Invoke check)
                || !(stmts.get(i + 1) instanceof If branch)) {
            return Optional.empty();
        }
        JClass bound = guardBound(check, c);
        Var r = check.getResult();
        if (bound == null || r == null || defs(stmts, r) != 1 || uses(stmts, r) != 1) {
            return Optional.empty();
        }
        Boolean trueOnJump = jumpsWhenTrue(branch.getCondition(), r);
        int branchIndex = branch.getIndex();
        if (trueOnJump == null || branchIndex + 1 >= stmts.size()) {
            return Optional.empty();
        }
        int entered = jumpTargets(ir).nextSetBit(forName.getIndex() + 1);
        if (entered != -1 && entered <= branchIndex) {
            return Optional.empty();
        }
        Stmt onTrue = trueOnJump ? branch.getTarget() : stmts.get(branchIndex + 1);
        Stmt onFalse = trueOnJump ? stmts.get(branchIndex + 1) : branch.getTarget();
        if (onTrue == onFalse) {
            return Optional.empty();
        }
        Deque<Stmt> work = new ArrayDeque<>();
        work.add(onFalse);
        for (int k = forName.getIndex(); k <= branchIndex; k++) {
            addHandlers(ir, k, work);
        }
        return usedAvoidingTrueEdge(ir, forName, c, work) ? Optional.empty() : Optional.of(bound);
    }

    /**
     * @return {@code L} when {@code check} is {@code L.isAssignableFrom(c)}
     * with {@code L} the class literal of a non-phantom class, else
     * {@code null}
     */
    private static @Nullable JClass guardBound(Invoke check, Var c) {
        if (check.isDynamic() || !check.isVirtual()
                || !check.getMethodRef().toString().equals(IS_ASSIGNABLE_FROM)
                || !(check.getInvokeExp() instanceof InvokeInstanceExp exp)
                || exp.getArgs().size() != 1 || exp.getArg(0) != c) {
            return null;
        }
        Var base = exp.getBase();
        if (base.isConst() && base.getConstValue() instanceof ClassLiteral literal
                && literal.getTypeValue() instanceof ClassType type
                && type.getJClass() != null && !type.getJClass().isPhantom()) {
            return type.getJClass();
        }
        return null;
    }

    /**
     * @return whether the branch on {@code condition} jumps when {@code r}
     * is true ({@code r != 0}), falls through when it is true
     * ({@code r == 0}), or {@code null} for another condition
     */
    private static @Nullable Boolean jumpsWhenTrue(ConditionExp condition, Var r) {
        Var other;
        if (condition.getOperand1() == r) {
            other = condition.getOperand2();
        } else if (condition.getOperand2() == r) {
            other = condition.getOperand1();
        } else {
            return null;
        }
        if (!other.isConst() || !(other.getConstValue() instanceof IntLiteral zero) || zero.getValue() != 0) {
            return null;
        }
        return switch (condition.getOperator()) {
            case NE -> Boolean.TRUE;
            case EQ -> Boolean.FALSE;
            default -> null;
        };
    }

    /**
     * @return whether a statement that uses {@code c} is reachable from
     * {@code work}, not passing through {@code forName} (which redefines
     * {@code c}: the uses after it are those of a new value, checked again)
     */
    private static boolean usedAvoidingTrueEdge(IR ir, Invoke forName, Var c, Deque<Stmt> work) {
        List<Stmt> stmts = ir.getStmts();
        BitSet seen = new BitSet(stmts.size());
        while (!work.isEmpty()) {
            Stmt s = work.poll();
            int k = s.getIndex();
            if (s == forName || seen.get(k)) {
                continue;
            }
            seen.set(k);
            if (s.getUses().contains(c)) {
                return true;
            }
            if (s instanceof JumpStmt jump) {
                work.addAll(jump.getTargets());
            }
            if (s.canFallThrough() && k + 1 < stmts.size()) {
                work.add(stmts.get(k + 1));
            }
            addHandlers(ir, k, work);
        }
        return false;
    }

    private static void addHandlers(IR ir, int k, Deque<Stmt> work) {
        for (ExceptionEntry entry : ir.getExceptionEntries()) {
            if (entry.start().getIndex() <= k && k < entry.end().getIndex()) {
                work.add(entry.handler());
            }
        }
    }

    /**
     * @return the indexes of the statements that a jump or a handler enters
     */
    private static BitSet jumpTargets(IR ir) {
        BitSet targets = new BitSet(ir.getStmts().size());
        for (Stmt s : ir) {
            if (s instanceof JumpStmt jump) {
                jump.getTargets().forEach(t -> targets.set(t.getIndex()));
            }
        }
        ir.getExceptionEntries().forEach(entry -> targets.set(entry.handler().getIndex()));
        return targets;
    }

    private static int defs(List<Stmt> stmts, Var var) {
        int defs = 0;
        for (Stmt s : stmts) {
            if (s.getDef().filter(def -> def == var).isPresent()) {
                defs++;
            }
        }
        return defs;
    }

    private static int uses(List<Stmt> stmts, Var var) {
        int uses = 0;
        for (Stmt s : stmts) {
            if (s.getUses().contains(var)) {
                uses++;
            }
        }
        return uses;
    }
}
