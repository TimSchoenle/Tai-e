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
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.StaticFieldAccess;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.util.Map;

/**
 * The static final fields that hold an array without elements, or
 * {@code null} before it is stored (option {@code reflection-empty-arrays}).
 * A reflective call or a member lookup takes both for no argument and no
 * parameter type. The length of an array never changes, so it does not matter
 * where else the array goes.
 * <p>
 * Only code of the declaring class can store into a static final field (the
 * JVM refuses any other {@code putstatic}), so all its methods are looked at:
 * they must have exactly one store, of a variable whose only definition is
 * {@code new T[0]}. {@code Field.set}, setter handles and {@code VarHandle}s
 * refuse a static final field by their specification.
 * <p>
 * Premise of the option: no code overwrites a static final field through
 * {@code Unsafe} or native code.
 */
final class EmptyArrays {

    private final Map<JField, Boolean> empty = Maps.newMap();

    /**
     * @return whether the only definition of {@code array} in the container
     * of {@code call} loads a field that holds an array without elements
     */
    boolean isEmptyArray(Invoke call, Var array) {
        IR ir = call.getContainer().getIR();
        return soleDefinition(ir, array) instanceof LoadField load
                && load.getFieldAccess() instanceof StaticFieldAccess access
                && holdsEmptyArray(access);
    }

    /**
     * @return whether the field of {@code access} holds an array without
     * elements or {@code null} whenever it is read
     */
    boolean holdsEmptyArray(StaticFieldAccess access) {
        JField field = access.getFieldRef().resolveNullable();
        return field != null && field.isStatic() && field.isFinal()
                && empty.computeIfAbsent(field, EmptyArrays::computeEmpty);
    }

    private static boolean computeEmpty(JField field) {
        JClass clazz = field.getDeclaringClass();
        if (clazz.isPhantom()) {
            return false;
        }
        int stores = 0;
        for (JMethod method : clazz.getDeclaredMethods()) {
            if (method.isAbstract() || method.isNative()) {
                continue;
            }
            IR ir = method.getIR();
            for (Stmt stmt : ir) {
                if (stmt instanceof StoreField store
                        && store.getFieldAccess() instanceof StaticFieldAccess access
                        && mayBe(access, field)) {
                    ++stores;
                    if (!isNewEmptyArray(soleDefinition(ir, store.getRValue()))) {
                        return false;
                    }
                }
            }
        }
        return stores == 1;
    }

    private static boolean mayBe(StaticFieldAccess access, JField field) {
        return access.getFieldRef().getName().equals(field.getName());
    }

    private static boolean isNewEmptyArray(@Nullable Stmt definition) {
        return definition instanceof New newStmt
                && newStmt.getRValue() instanceof NewArray array
                && ArgumentSlots.constantInt(array.getLength()) == 0;
    }

    /**
     * @return the only definition of {@code value} in {@code ir}, or
     * {@code null} if it has none or several, or a value on entry
     */
    static @Nullable Stmt soleDefinition(IR ir, Var value) {
        if (value.isConst() || ir.isParam(value) || value.equals(ir.getThis())) {
            return null;
        }
        Stmt definition = null;
        for (Stmt stmt : ir) {
            if (stmt.getDef().filter(value::equals).isPresent()) {
                if (definition != null) {
                    return null;
                }
                definition = stmt;
            }
        }
        return definition;
    }
}
