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
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Reads from its body whether each array a method returns has the run-time
 * type of the array passed as one parameter (option
 * {@code array-returns-by-argument}): {@code toArray(T[])} and the helpers
 * that fill or enlarge the array they get.
 * <p>
 * A value has the type of the parameter when every statement that assigns
 * its variable gives it: a copy or a cast of such a value, {@code null},
 * {@code clone()} of such an array, {@code Arrays.copyOf} or
 * {@code copyOfRange} of such an array, or of any array with the class of
 * such an array as the new type, {@code Array.newInstance} with the component
 * type of the class of such an array, or a call of one known body that itself
 * returns an array of the type of an argument. Variables are locals of one
 * run of the body, so nothing else can assign them.
 */
final class ArrayReturnBodies {

    static final int NONE = -1;

    private static final String COPY = "<java.util.Arrays: java.lang.Object[] copyOf(java.lang.Object[],int)>";

    private static final String COPY_RANGE =
            "<java.util.Arrays: java.lang.Object[] copyOfRange(java.lang.Object[],int,int)>";

    private static final Set<String> TYPED_COPIES = Set.of(
            "<java.util.Arrays: java.lang.Object[] copyOf(java.lang.Object[],int,java.lang.Class)>",
            "<java.util.Arrays: java.lang.Object[] copyOfRange(java.lang.Object[],int,int,java.lang.Class)>");

    private static final String NEW_ARRAY =
            "<java.lang.reflect.Array: java.lang.Object newInstance(java.lang.Class,int)>";

    private static final String CLONE = "<java.lang.Object: java.lang.Object clone()>";

    private static final String GET_CLASS = "<java.lang.Object: java.lang.Class getClass()>";

    private static final Set<String> COMPONENT = Set.of(
            "<java.lang.Class: java.lang.Class getComponentType()>",
            "<java.lang.Class: java.lang.Class componentType()>");

    /**
     * The parameter by method; {@link #NONE} while the body is being read.
     */
    private final Map<JMethod, Integer> params = Maps.newMap();

    /**
     * @return whether {@code type} is an array of references
     */
    static boolean isReferenceArray(Type type) {
        return type instanceof ArrayType array && array.elementType() instanceof ReferenceType;
    }

    /**
     * @return whether {@code method} is {@code Arrays.copyOf} or
     * {@code copyOfRange} with the class of the new array as last argument
     */
    static boolean isTypedCopy(JMethod method) {
        return TYPED_COPIES.contains(method.getSignature());
    }

    /**
     * @return the parameter whose run-time type every array has that
     * {@code method} returns, or {@link #NONE}
     */
    int paramOf(JMethod method) {
        Integer known = params.get(method);
        if (known != null) {
            return known;
        }
        params.put(method, NONE);
        int param = read(method);
        params.put(method, param);
        return param;
    }

    private int read(JMethod method) {
        if (method.isAbstract() || method.isNative() || isTypedCopy(method)
                || !isReferenceArray(method.getReturnType())) {
            return NONE;
        }
        IR ir = null;
        for (int i = 0; i < method.getParamCount(); ++i) {
            if (isReferenceArray(method.getParamType(i))) {
                ir = ir == null ? method.getIR() : ir;
                if (new Body(ir, i).returnsItsType()) {
                    return i;
                }
            }
        }
        return NONE;
    }

    /**
     * One body, read for one parameter.
     */
    private final class Body {

        private final IR ir;

        private final Var param;

        private final Map<Var, List<Stmt>> definitions = Maps.newMap();

        private final Set<Var> arrays = Sets.newSet();

        private Body(IR ir, int param) {
            this.ir = ir;
            this.param = ir.getParam(param);
            for (Stmt stmt : ir) {
                stmt.getDef().ifPresent(def -> {
                    if (def instanceof Var var) {
                        definitions.computeIfAbsent(var, v -> new ArrayList<>()).add(stmt);
                    }
                });
            }
        }

        private boolean returnsItsType() {
            boolean returns = false;
            for (Stmt stmt : ir) {
                if (stmt instanceof Return ret) {
                    Var value = ret.getValue();
                    if (value == null || !isArray(value)) {
                        return false;
                    }
                    returns = true;
                }
            }
            return returns;
        }

        /**
         * A variable that is being read counts as right: it is, unless one of
         * its other assignments says no, and then the whole body is refused.
         */
        private boolean isArray(Var var) {
            if (var.isConst()) { // no statement assigns it
                return var.getConstValue() instanceof NullLiteral;
            }
            if (!arrays.add(var)) {
                return true;
            }
            List<Stmt> assigned = definitions.getOrDefault(var, List.of());
            if (var != param && (assigned.isEmpty() || ir.getParams().contains(var)
                    || var == ir.getThis())) {
                return false;
            }
            return assigned.stream().allMatch(this::givesArray);
        }

        private boolean givesArray(Stmt stmt) {
            if (stmt instanceof Copy copy) {
                return isArray(copy.getRValue());
            } else if (stmt instanceof Cast cast) {
                CastExp exp = cast.getRValue();
                return isArray(exp.getValue());
            } else if (stmt instanceof AssignLiteral literal) {
                return literal.getRValue() instanceof NullLiteral;
            }
            JMethod target = targetOf(stmt);
            if (target == null) {
                return false;
            }
            Invoke invoke = (Invoke) stmt;
            List<Var> args = invoke.getInvokeExp().getArgs();
            String signature = target.getSignature();
            if (signature.equals(CLONE)) {
                return isArray(((InvokeInstanceExp) invoke.getInvokeExp()).getBase());
            } else if (signature.equals(COPY) || signature.equals(COPY_RANGE)) {
                return isArray(args.get(0));
            } else if (isTypedCopy(target)) {
                return isClass(args.get(args.size() - 1));
            } else if (signature.equals(NEW_ARRAY)) {
                return isComponent(args.get(0));
            }
            boolean one = target.isStatic() || target.isPrivate() || target.isFinal()
                    || target.getDeclaringClass().isFinal();
            int passed = one && args.size() == target.getParamCount() ? paramOf(target) : NONE;
            return passed != NONE && isArray(args.get(passed));
        }

        private boolean isClass(Var var) {
            List<Stmt> assigned = definitions.getOrDefault(var, List.of());
            return !ir.getParams().contains(var) && !assigned.isEmpty()
                    && assigned.stream().allMatch(stmt -> {
                        JMethod target = targetOf(stmt);
                        return target != null && target.getSignature().equals(GET_CLASS)
                                && isArray(((InvokeInstanceExp) ((Invoke) stmt).getInvokeExp()).getBase());
                    });
        }

        private boolean isComponent(Var var) {
            List<Stmt> assigned = definitions.getOrDefault(var, List.of());
            return !ir.getParams().contains(var) && !assigned.isEmpty()
                    && assigned.stream().allMatch(stmt -> {
                        JMethod target = targetOf(stmt);
                        return target != null && COMPONENT.contains(target.getSignature())
                                && isClass(((InvokeInstanceExp) ((Invoke) stmt).getInvokeExp()).getBase());
                    });
        }

        private @Nullable JMethod targetOf(Stmt stmt) {
            return stmt instanceof Invoke invoke && !invoke.isDynamic()
                    ? invoke.getMethodRef().resolveNullable() : null;
        }
    }
}
