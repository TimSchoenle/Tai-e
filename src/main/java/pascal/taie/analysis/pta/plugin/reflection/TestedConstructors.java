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
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.InvokeStatic;
import pascal.taie.ir.exp.InvokeVirtual;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.ir.stmt.Throw;
import pascal.taie.ir.stmt.Unary;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Optional;

/**
 * The parameter types of the constructors that a method returns only after it
 * has tested them (option {@code reflection-tested-constructors}):
 * <pre>
 * for (Constructor c : type.getConstructors()) {
 *     Class[] p = c.getParameterTypes();
 *     if (p.length == 1 &amp;&amp; p[0].equals(Pointer.class)) return c;
 * }
 * return null;
 * </pre>
 * The variable that {@code newInstance} is called on must have one definition,
 * a static call, and every return of the called method must return the
 * {@code null} constant or a variable tested in the straight run of statements
 * before the return that begins at a definition of the variable. No jump or
 * exception handler targets a statement inside the run, and a condition inside
 * it is false, as its jump leaves the run. The array {@code p} is a fresh one
 * by the specification of {@code getParameterTypes}; the method uses it only
 * to read its length and elements, so nothing changes it.
 * <p>
 * Premise of the option: no code of the client or its libraries overwrites
 * the private fields of the classes of java.base (the parameter types a
 * {@code Constructor} holds), nor changes the elements of the parameter type
 * array that all copies of a {@code Constructor} share.
 */
final class TestedConstructors {

    private final Map<Invoke, Optional<List<String>>> byCall = Maps.newMap();

    private final Map<JMethod, Optional<List<String>>> byMethod = Maps.newMap();

    /**
     * @return the names of the parameter types of every constructor that
     * {@code newInstance} may be called on, or {@code null} when not known
     */
    @Nullable List<String> paramTypes(Invoke newInstance) {
        Optional<List<String>> known = byCall.get(newInstance);
        if (known == null) {
            known = Optional.ofNullable(compute(newInstance));
            byCall.put(newInstance, known);
        }
        return known.orElse(null);
    }

    private @Nullable List<String> compute(Invoke newInstance) {
        if (!(newInstance.getInvokeExp() instanceof InvokeInstanceExp exp)
                || !ClassNames.CONSTRUCTOR.equals(
                newInstance.getMethodRef().getDeclaringClass().getName())) {
            return null;
        }
        Stmt def = EmptyArrays.soleDefinition(newInstance.getContainer().getIR(), exp.getBase());
        if (!(def instanceof Invoke call) || !(call.getInvokeExp() instanceof InvokeStatic)) {
            return null;
        }
        JMethod callee = call.getMethodRef().resolveNullable();
        if (callee == null || !callee.isStatic() || callee.isNative()
                || callee.getDeclaringClass().isPhantom()) {
            return null;
        }
        Optional<List<String>> known = byMethod.get(callee);
        if (known == null) {
            known = Optional.ofNullable(returned(callee.getIR()));
            byMethod.put(callee, known);
        }
        return known.orElse(null);
    }

    /**
     * @return the parameter types that all constructors the method returns
     * have, or {@code null} when not known
     */
    private static @Nullable List<String> returned(IR ir) {
        List<String> all = null;
        for (Stmt stmt : ir) {
            if (!(stmt instanceof Return ret)) {
                continue;
            }
            Var value = ret.getValue();
            if (value == null) {
                return null;
            }
            if (value.isConst() && value.getConstValue() instanceof NullLiteral) {
                continue;
            }
            List<String> types = tested(ir, ret, value);
            if (types == null || all != null && !all.equals(types)) {
                return null;
            }
            all = types;
        }
        return all;
    }

    private static @Nullable List<String> tested(IR ir, Return ret, Var constructor) {
        int from = startOfRun(ir, ret, constructor);
        if (from < 0) {
            return null;
        }
        List<Stmt> run = ir.getStmts().subList(from + 1, ret.getIndex());
        Var params = null;
        Stmt read = null;
        for (Stmt stmt : run) {
            if (stmt instanceof Invoke invoke && isGetParameterTypes(invoke, constructor)
                    && invoke.getResult() != null) {
                params = invoke.getResult();
                read = invoke;
            }
        }
        if (params == null || EmptyArrays.soleDefinition(ir, params) == null
                || !isOnlyRead(ir, params)) {
            return null;
        }
        int length = -1;
        Map<Integer, String> elements = Maps.newMap();
        for (Stmt stmt : run) {
            if (stmt instanceof If test) {
                length = Math.max(length, testedLength(ir, read, test, params));
                addTestedElement(ir, read, test, params, elements);
            }
        }
        List<String> types = new ArrayList<>();
        for (int i = 0; i < length; ++i) {
            types.add(elements.get(i));
        }
        return length < 0 || types.contains(null) ? null : types;
    }

    /**
     * @return the index of the last definition of {@code value} before
     * {@code ret} if every path to {@code ret} runs all statements from there
     * on in order, else -1
     */
    private static int startOfRun(IR ir, Return ret, Var value) {
        for (int i = ret.getIndex() - 1; i >= 0; --i) {
            Stmt stmt = ir.getStmt(i);
            if (stmt.getDef().filter(value::equals).isPresent()) {
                return ArgumentSlots.isEnteredBetween(ir, i, ret.getIndex()) ? -1 : i;
            }
            if (stmt instanceof Goto || stmt instanceof SwitchStmt
                    || stmt instanceof Return || stmt instanceof Throw) {
                return -1;
            }
        }
        return -1;
    }

    private static boolean isGetParameterTypes(Invoke invoke, Var constructor) {
        return invoke.getInvokeExp() instanceof InvokeVirtual exp
                && exp.getBase().equals(constructor)
                && "getParameterTypes".equals(invoke.getMethodRef().getName())
                && exp.getArgCount() == 0
                && ClassNames.CONSTRUCTOR.equals(
                invoke.getMethodRef().getDeclaringClass().getName());
    }

    /**
     * @return whether every use of {@code array} reads its length or an
     * element
     */
    private static boolean isOnlyRead(IR ir, Var array) {
        for (Stmt stmt : ir) {
            if (stmt.getUses().contains(array)
                    && !(stmt instanceof Unary unary
                    && unary.getRValue() instanceof ArrayLengthExp)
                    && !(stmt instanceof LoadArray)) {
                return false;
            }
        }
        return true;
    }

    /**
     * @return the length of {@code params} when {@code test} is the jump
     * taken for every other length, else -1
     */
    private static int testedLength(IR ir, Stmt read, If test, Var params) {
        ConditionExp condition = test.getCondition();
        Stmt def = EmptyArrays.soleDefinition(ir, condition.getOperand1());
        return condition.getOperator() == ConditionExp.Op.NE
                && def instanceof Unary unary && isOrdered(read, def, test)
                && unary.getRValue() instanceof ArrayLengthExp lengthExp
                && lengthExp.getBase().equals(params)
                ? ArgumentSlots.constantInt(condition.getOperand2()) : -1;
    }

    /**
     * Adds the class that an element of {@code params} is when {@code test}
     * is the jump taken if {@code element.equals(constant)} answers false.
     * The element is a {@code Class} by the declared type of the array, and
     * {@code Class} has the {@code equals} of {@code Object}.
     */
    private static void addTestedElement(IR ir, Stmt read, If test, Var params,
                                         Map<Integer, String> elements) {
        ConditionExp condition = test.getCondition();
        if (condition.getOperator() == ConditionExp.Op.EQ
                && ArgumentSlots.constantInt(condition.getOperand2()) == 0
                && EmptyArrays.soleDefinition(ir, condition.getOperand1()) instanceof Invoke equals
                && isOrdered(read, equals, test)
                && equals.getInvokeExp() instanceof InvokeVirtual exp
                && "equals".equals(equals.getMethodRef().getName())
                && exp.getArgCount() == 1
                && ClassNames.OBJECT.equals(
                equals.getMethodRef().getDeclaringClass().getName())
                && exp.getArg(0).isConst()
                && exp.getArg(0).getConstValue() instanceof ClassLiteral literal
                && EmptyArrays.soleDefinition(ir, exp.getBase()) instanceof LoadArray load
                && isOrdered(read, load, equals)
                && load.getArrayAccess().getBase().equals(params)) {
            int index = ArgumentSlots.constantInt(load.getArrayAccess().getIndex());
            if (index >= 0) {
                elements.put(index, literal.getTypeValue().getName());
            }
        }
    }

    /**
     * A statement of the run that stands before the read it needs would see
     * the value of an earlier pass through a loop.
     */
    private static boolean isOrdered(Stmt first, Stmt second, Stmt third) {
        return first.getIndex() < second.getIndex() && second.getIndex() < third.getIndex();
    }
}
