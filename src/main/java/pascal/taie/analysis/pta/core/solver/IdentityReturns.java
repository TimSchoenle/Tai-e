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

import pascal.taie.ir.IR;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.util.collection.Sets;

import java.util.Set;

/**
 * The parameter a method returns unchanged, for option
 * {@code identity-call-passthrough} (px/s118 cx2), read from the method's IR
 * when the analysis first needs it.
 */
final class IdentityReturns {

    /** {@link #paramOf} of a method that is no identity. */
    static final int NONE = -1;

    /** In place of a parameter: the receiver ({@link #isReceiver}). */
    static final int RECEIVER = -2;

    private IdentityReturns() {
    }

    /**
     * @return {@code i} when {@code method} has a body, returns a reference,
     * has at least one return, returns its parameter {@code i} (never
     * {@code this}) at every return and no statement of it assigns that
     * parameter; else {@link #NONE}. Such a method, when it returns, returns
     * the very value its caller passed as argument {@code i}: the IR's
     * variables are locals of one invocation, so nothing but a statement of
     * the method can change the parameter.
     */
    static int paramOf(JMethod method) {
        if (method.isAbstract() || method.isNative()
                || !(method.getReturnType() instanceof ReferenceType)) {
            return NONE;
        }
        IR ir = method.getIR();
        int param = NONE;
        for (Stmt stmt : ir) {
            if (stmt instanceof Return ret) {
                Var value = ret.getValue();
                int i = value == null ? NONE : ir.getParams().indexOf(value);
                if (i < 0 || param >= 0 && i != param) {
                    return NONE;
                }
                param = i;
            }
        }
        if (param < 0) {
            return NONE;
        }
        return isAssigned(ir, ir.getParam(param)) ? NONE : param;
    }

    /**
     * @return {@code i} when {@code method}, which no class can override,
     * returns its parameter {@code i} or the constant null at every return
     * and can return the parameter, and no statement of it assigns that
     * parameter, for option {@code identity-call-or-null}; else
     * {@link #NONE}, also when {@link #paramOf} knows the method. As null is
     * no object, each object that such a method returns is the one its
     * caller passed.
     */
    static int paramOrNullOf(JMethod method) {
        if (method.isAbstract() || method.isNative() || !isOnlyBody(method)
                || !(method.getReturnType() instanceof ReferenceType)) {
            return NONE;
        }
        IR ir = method.getIR();
        Set<Integer> params = Sets.newHybridSet();
        boolean returnsNull = false;
        for (Stmt stmt : ir) {
            if (stmt instanceof Return ret) {
                if (ret.getValue() == null) {
                    return NONE;
                }
                int i = ir.getParams().indexOf(ret.getValue());
                if (i >= 0) {
                    params.add(i);
                } else {
                    returnsNull = true;
                    if (!addSources(ir, ret.getValue(), params)) {
                        return NONE;
                    }
                }
            }
        }
        if (!returnsNull || params.size() != 1) {
            return NONE;
        }
        int param = params.iterator().next();
        return isAssigned(ir, ir.getParam(param)) ? NONE : param;
    }

    /**
     * Adds to {@code params} the parameters that are copied to {@code value}.
     *
     * @return whether nothing but parameters and the constant null is
     * assigned to {@code value}
     */
    private static boolean addSources(IR ir, Var value, Set<Integer> params) {
        boolean assigned = isNull(value);
        for (Stmt stmt : ir) {
            if (stmt.getDef().filter(def -> def == value).isEmpty()) {
                continue;
            }
            assigned = true;
            if (stmt instanceof AssignLiteral literal && literal.getRValue() instanceof NullLiteral
                    || stmt instanceof Copy source && isNull(source.getRValue())) {
                continue;
            }
            int i = stmt instanceof Copy copy ? ir.getParams().indexOf(copy.getRValue()) : NONE;
            if (i < 0) {
                return false;
            }
            params.add(i);
        }
        return assigned;
    }

    private static boolean isNull(Var value) {
        return value.isConst() && value.getConstValue() instanceof NullLiteral;
    }

    /**
     * @return whether no class can override {@code method}
     */
    private static boolean isOnlyBody(JMethod method) {
        return method.isStatic() || method.isPrivate() || method.isFinal()
                || method.getDeclaringClass().isFinal();
    }

    private static boolean isAssigned(IR ir, Var var) {
        for (Stmt stmt : ir) {
            if (stmt.getDef().filter(def -> def == var).isPresent()) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return whether {@code method} is an instance method that no class can
     * override, and gives back its receiver at every return, at least one,
     * for option {@code identity-call-receiver}. No statement of it assigns
     * {@code this}.
     */
    static boolean isReceiver(JMethod method) {
        if (method.isStatic() || method.isAbstract() || method.isNative()
                || !isOnlyBody(method)
                || !(method.getReturnType() instanceof ReferenceType)) {
            return false;
        }
        IR ir = method.getIR();
        Var self = ir.getThis();
        boolean returns = false;
        for (Stmt stmt : ir) {
            if (stmt instanceof Return ret) {
                if (ret.getValue() != self) {
                    return false;
                }
                returns = true;
            }
        }
        return returns && !isAssigned(ir, self);
    }
}
