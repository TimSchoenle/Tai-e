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

package pascal.taie.analysis.pta.core.solver;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.LValue;
import pascal.taie.ir.exp.RValue;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.AnalysisException;

import java.util.Collection;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;

/**
 * The option {@code cast-operand-filter}: the edges into a variable whose
 * only use is a cast pass only what the cast passes.
 * <p>
 * The result of {@code x = (T) v} receives the objects of {@code v} that
 * {@code T} admits, a test of each object alone. If nothing else reads
 * {@code v}, the objects that {@code T} rejects are of no use in {@code v},
 * and without them every other set is the same at the fixed point. An edge
 * into {@code v} with {@link Identity}, or with the filter of {@code Object},
 * which passes every object of a reference type, gets the filter of
 * {@code T}. Any other transfer stays, as that of {@code T} in its place
 * could add objects.
 * <p>
 * A variable counts only if no one but the solver's own rules reads its set
 * ({@link #scan}), by the IR alone, so that the answer does not change during
 * a solve. What the IR does not show ends the run: statements added to a
 * method that use such a variable ({@link #checkAdded}), and out edges other
 * than the cast's ({@link #checkOutEdges}). A plugin that reads the set of
 * such a variable is not seen.
 */
final class CastOperandFilter {

    /**
     * A variable whose only use is a cast.
     *
     * @param var    the variable
     * @param result the variable the cast defines
     * @param filter the filter of the cast's type
     */
    private record Operand(Var var, Var result, TypeFilter filter) {
    }

    private static final Operand[] NONE = new Operand[0];

    private final Function<Type, TypeFilter> filters;

    /**
     * Per method whose variables were asked for, its operands at the
     * indexes of their variables, {@link #NONE} if it has none. Its order,
     * which is that of identity hashes, is never read: nothing walks it.
     */
    private final Map<JMethod, Operand[]> operands = new HashMap<>();

    /**
     * The target asked for last and its answer: many edges into one variable
     * are added in a row, those of the return variables of the callees of a
     * call site.
     */
    private @Nullable Pointer lastTarget;

    private @Nullable Operand lastOperand;

    /**
     * @param filters gives the solver's filter of a type
     */
    CastOperandFilter(Function<Type, TypeFilter> filters) {
        this.filters = filters;
    }

    /**
     * @return the transfer of an edge offered with {@code transfer}.
     */
    Transfer transferOf(PointerFlowEdge edge, Transfer transfer) {
        Pointer target = edge.target();
        if (target != lastTarget) {
            lastOperand = target instanceof CSVar csVar ? operandOf(csVar.getVar()) : null;
            lastTarget = target;
        }
        Operand operand = lastOperand;
        return operand == null ? transfer : rewrite(operand, transfer);
    }

    private static Transfer rewrite(Operand operand, Transfer transfer) {
        if (transfer == Identity.INSTANCE
                || transfer instanceof TypeFilter filter && filter.isOfObject()) {
            return operand.filter;
        }
        return transfer;
    }

    /**
     * @return whether the edges into the variable pass only what its cast
     * passes.
     */
    boolean isOperand(Var var) {
        return operandOf(var) != null;
    }

    private @Nullable Operand operandOf(Var var) {
        int index = var.getIndex();
        if (index < 0) {
            // made by a plugin, in no IR
            return null;
        }
        JMethod method = var.getMethod();
        Operand[] known = operands.get(method);
        if (known == null) {
            known = method.isAbstract() ? NONE : scan(method.getIR());
            operands.put(method, known);
        }
        Operand operand = index < known.length ? known[index] : null;
        return operand != null && operand.var == var ? operand : null;
    }

    /**
     * An operand is used by one statement, a cast to a type of {@link
     * #isEligible}, of another variable. It is no parameter, {@code this}
     * or return variable and no constant, and no statement defines it that
     * gives it objects outside the edges or makes others read it: a catch,
     * an allocation (which may register a finalizer) or an invokedynamic
     * (whose result shows in the result of the analysis).
     *
     * @return the operands at the indexes of their variables
     */
    private Operand[] scan(IR ir) {
        List<Var> vars = ir.getVars();
        Cast[] casts = new Cast[vars.size()];
        boolean[] refused = new boolean[vars.size()];
        for (Stmt stmt : ir) {
            if (refusesItsDef(stmt)) {
                stmt.getDef().ifPresent(def -> refuse(def, vars, refused));
            }
            for (RValue use : stmt.getUses()) {
                int index = use instanceof Var var ? indexOf(var, vars) : -1;
                if (index < 0) {
                    continue;
                }
                if (casts[index] == null && stmt instanceof Cast cast
                        && cast.getLValue() != use
                        && isEligible(cast.getRValue().getCastType())) {
                    casts[index] = cast;
                } else {
                    refused[index] = true;
                }
            }
        }
        ir.getParams().forEach(param -> refuse(param, vars, refused));
        // also one that no return statement of the IR uses: the IR's return
        // variables are given beside its statements (IRBuildHelper)
        ir.getReturnVars().forEach(ret -> refuse(ret, vars, refused));
        if (ir.getThis() != null) {
            refuse(ir.getThis(), vars, refused);
        }
        Operand[] found = NONE;
        for (int i = 0; i < casts.length; ++i) {
            if (casts[i] != null && !refused[i] && !vars.get(i).isConst()) {
                if (found == NONE) {
                    found = new Operand[casts.length];
                }
                found[i] = new Operand(vars.get(i), casts[i].getLValue(),
                        filters.apply(casts[i].getRValue().getCastType()));
            }
        }
        return found;
    }

    private static boolean refusesItsDef(Stmt stmt) {
        return stmt instanceof Catch || stmt instanceof New
                || stmt instanceof Invoke invoke
                && invoke.getInvokeExp() instanceof InvokeDynamic;
    }

    private static void refuse(LValue def, List<Var> vars, boolean[] refused) {
        int index = def instanceof Var var ? indexOf(var, vars) : -1;
        if (index >= 0) {
            refused[index] = true;
        }
    }

    /**
     * @return the index of the variable in {@code vars}, or -1 if it is not
     * one of them.
     */
    private static int indexOf(Var var, List<Var> vars) {
        int index = var.getIndex();
        return index >= 0 && index < vars.size() && vars.get(index) == var ? index : -1;
    }

    /**
     * Whether the type, or the base type of an array type, is a class other
     * than {@code Object}. A cast to an interface may pass objects that its
     * type does not admit (a lambda object with a marker interface), which a
     * plugin reads in the operand; what a phantom class admits is not known.
     */
    private static boolean isEligible(Type castType) {
        Type base = castType instanceof ArrayType array ? array.baseType() : castType;
        if (!(base instanceof ClassType classType)) {
            return false;
        }
        JClass jClass = classType.getJClass();
        return jClass != null && !jClass.isPhantom() && !jClass.isInterface()
                && !jClass.getName().equals(ClassNames.OBJECT);
    }

    /**
     * Checks statements that are added to a method besides its IR.
     *
     * @throws AnalysisException if one uses an operand
     */
    void checkAdded(Collection<Stmt> stmts) {
        for (Stmt stmt : stmts) {
            for (RValue use : stmt.getUses()) {
                if (use instanceof Var var && operandOf(var) != null) {
                    throw new AnalysisException("cast-operand-filter: an added statement uses "
                            + var + " of " + var.getMethod() + ", of which only the objects"
                            + " that its cast passes are known: " + stmt);
                }
            }
        }
    }

    /**
     * Checks the out edges of the variables.
     *
     * @throws AnalysisException if an operand has one that is not its cast's
     */
    void checkOutEdges(Collection<CSVar> variables) {
        for (CSVar variable : variables) {
            Operand operand = operandOf(variable.getVar());
            if (operand != null) {
                variable.forEachOutTransfer((edge, target, transfer) -> {
                    if (!(target instanceof CSVar result && result.getVar() == operand.result
                            && result.getContext().equals(variable.getContext())
                            && transfer.equals(operand.filter))) {
                        throw new AnalysisException("cast-operand-filter: " + variable
                                + ", of which only the objects that its cast passes are known,"
                                + " flows to " + target);
                    }
                });
            }
        }
    }
}
