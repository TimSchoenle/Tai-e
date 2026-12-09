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
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.util.collection.Maps;

import java.util.Map;
import java.util.Set;

/**
 * Option {@code reflection-hidden-constructors}: a
 * {@code Constructor.newInstance} whose Constructor is, in the same method,
 * the result of {@code getDeclaredConstructor} or {@code getConstructor} on
 * the {@code lookupClass()} of the Lookup that
 * {@code MethodHandles.Lookup#defineHiddenClass} or
 * {@code #defineHiddenClassWithClassData} returned gets no target.
 * <p>
 * No premise (JDK 25 semantics): both define methods return "the Lookup
 * object on the hidden class" they just created; {@code Lookup} and
 * {@code Class} are final, so {@code lookupClass()} answers that hidden
 * class and the two lookups answer a constructor it declares. A hidden class
 * is created at run time from the given bytes and is no class of the analysed
 * world, so no constructor of the world is what the call runs, and the object
 * it makes is of no class of the world either. The run-time code of the
 * hidden class is not analysed with or without the option.
 * <p>
 * Each link is a variable with exactly one definition in the method, so the
 * value at the use is the value of that definition; a parameter, a field
 * load, a copy or a variable defined twice ends the match.
 */
final class HiddenClassConstructors {

    private static final String CLASS = "java.lang.Class";

    private static final String LOOKUP = "java.lang.invoke.MethodHandles$Lookup";

    private static final Set<String> CONSTRUCTOR_LOOKUPS = Set.of("getDeclaredConstructor", "getConstructor");

    private static final Set<String> HIDDEN_DEFINES = Set.of("defineHiddenClass", "defineHiddenClassWithClassData");

    /** The verdict per {@code Constructor.newInstance} call site. */
    private final Map<Invoke, Boolean> verdicts = Maps.newMap();

    /**
     * @return whether {@code newInstance}, a call of
     * {@code Constructor.newInstance}, runs a constructor of a hidden class
     * just defined in its method
     */
    boolean constructsHidden(Invoke newInstance) {
        return verdicts.computeIfAbsent(newInstance, HiddenClassConstructors::matches);
    }

    private static boolean matches(Invoke newInstance) {
        if (!(newInstance.getInvokeExp() instanceof InvokeInstanceExp exp)) {
            return false;
        }
        IR ir = newInstance.getContainer().getIR();
        Invoke constructor = definingCall(ir, exp.getBase(), CLASS, CONSTRUCTOR_LOOKUPS);
        if (constructor == null) {
            return false;
        }
        Invoke lookupClass = definingCall(ir, base(constructor), LOOKUP, Set.of("lookupClass"));
        if (lookupClass == null) {
            return false;
        }
        return definingCall(ir, base(lookupClass), LOOKUP, HIDDEN_DEFINES) != null;
    }

    private static @Nullable Var base(Invoke invoke) {
        return invoke.getInvokeExp() instanceof InvokeInstanceExp exp ? exp.getBase() : null;
    }

    /**
     * @return the call that is the only definition of {@code var}, if it
     * calls a method named one of {@code names} declared by {@code owner};
     * {@code null} otherwise
     */
    private static @Nullable Invoke definingCall(IR ir, @Nullable Var var, String owner, Set<String> names) {
        if (var != null && onlyDefinition(ir, var) instanceof Invoke invoke) {
            MethodRef ref = invoke.getInvokeExp().getMethodRef();
            return ref.getDeclaringClass().getName().equals(owner) && names.contains(ref.getName())
                    ? invoke : null;
        }
        return null;
    }

    private static @Nullable Stmt onlyDefinition(IR ir, Var var) {
        if (ir.isParam(var) || var == ir.getThis()) {
            return null;
        }
        Stmt found = null;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt.getDef().filter(var::equals).isPresent()) {
                if (found != null) {
                    return null;
                }
                found = stmt;
            }
        }
        return found;
    }
}
