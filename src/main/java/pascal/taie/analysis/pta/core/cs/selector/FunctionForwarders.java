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

package pascal.taie.analysis.pta.core.cs.selector;

import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.RValue;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Sets;

import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;

/**
 * The methods that only run the functions they are handed or hand them on:
 * each parameter of a functional interface is only the receiver of calls,
 * the argument of calls that take a functional interface there, compared, or
 * passed to {@code Objects.requireNonNull}. The function is not kept, returned
 * or captured, so no call of the method needs what another call was handed.
 * Read from the code of the method alone.
 */
final class FunctionForwarders {

    private static final String REQUIRE_NON_NULL = "java.util.Objects";

    private final Predicate<Type> isFunctional;

    private final Map<JMethod, Boolean> forwarders = new IdentityHashMap<>();

    FunctionForwarders(Predicate<Type> isFunctional) {
        this.isFunctional = isFunctional;
    }

    boolean contains(JMethod method) {
        Boolean answer = forwarders.get(method);
        if (answer == null) {
            answer = !method.isAbstract() && !method.isNative() && !method.isConstructor()
                    && method.getParamTypes().stream().anyMatch(isFunctional)
                    && onlyForwards(method);
            forwarders.put(method, answer);
        }
        return answer;
    }

    private boolean onlyForwards(JMethod method) {
        List<Stmt> stmts = method.getIR().getStmts();
        Set<Var> functions = Sets.newSet();
        for (int i = 0; i < method.getParamCount(); ++i) {
            if (isFunctional.test(method.getParamType(i))) {
                functions.add(method.getIR().getParam(i));
            }
        }
        boolean grown = true;
        while (grown) {
            grown = false;
            for (Stmt stmt : stmts) {
                if (stmt instanceof Copy copy && functions.contains(copy.getRValue())) {
                    grown |= functions.add(copy.getLValue());
                }
            }
        }
        boolean passes = false;
        for (Stmt stmt : stmts) {
            if (stmt instanceof Copy || stmt instanceof If || !uses(stmt, functions)) {
                continue;
            }
            if (!(stmt instanceof Invoke invoke)) {
                return false;
            }
            if (!isNullCheck(invoke)) {
                if (!passesOn(invoke.getInvokeExp(), functions)) {
                    return false;
                }
                passes = true;
            }
        }
        return passes;
    }

    private static boolean uses(Stmt stmt, Set<Var> functions) {
        for (RValue used : stmt.getUses()) {
            if (used instanceof Var var && functions.contains(var)) {
                return true;
            }
        }
        return false;
    }

    private static boolean isNullCheck(Invoke invoke) {
        return invoke.isStatic() && invoke.getResult() == null
                && invoke.getMethodRef().getName().equals("requireNonNull")
                && invoke.getMethodRef().getDeclaringClass().getName().equals(REQUIRE_NON_NULL);
    }

    /**
     * @return whether each function among the arguments goes to a parameter
     * of a functional interface. A constructor may keep it, a call of
     * {@code invokedynamic} captures it.
     */
    private boolean passesOn(InvokeExp call, Set<Var> functions) {
        if (call instanceof InvokeDynamic || call.getMethodRef().getName().equals("<init>")) {
            return false;
        }
        for (int i = 0; i < call.getArgCount(); ++i) {
            if (functions.contains(call.getArg(i))
                    && !isFunctional.test(call.getMethodRef().getParameterTypes().get(i))) {
                return false;
            }
        }
        return call instanceof InvokeInstanceExp instance && functions.contains(instance.getBase())
                || call.getArgs().stream().anyMatch(functions::contains);
    }
}
