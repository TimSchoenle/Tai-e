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

package pascal.taie.analysis.pta.core.heap;

import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;

/**
 * The merged array objects of option {@code reflective-array-merge}
 * (s120 fx61). One merged object of an {@code Array.newInstance(Class, int)}
 * site stands for the arrays of every reference component class that the
 * site makes there, once they are more than its threshold (the classes up to
 * the threshold keep their own arrays too). Its type is {@code Object[]}, which
 * gives it the element slot of an {@code Object[]} (it takes every element)
 * and the methods of an array; a type check does not use that type but
 * {@link #admits}: the object passes a check that an array of some
 * reference component passes. So a cast to a component's array type keeps
 * the object, as it keeps each array the object stands for.
 */
public final class MergedArrayObjs {

    /**
     * Descriptor of the merged array objects.
     */
    public static final Descriptor DESC = () -> "MergedReflectiveArray";

    private MergedArrayObjs() {
    }

    /**
     * @return whether {@code obj} is a merged array object
     */
    public static boolean isMerged(Obj obj) {
        return obj instanceof MockObj mockObj && mockObj.getDescriptor() == DESC;
    }

    /**
     * @return whether {@code obj} passes a check against {@code guard}: by
     * {@link #admits} for a merged array object, else whether its type is
     * a subtype of {@code guard}
     */
    public static boolean isSubtype(TypeSystem typeSystem, Type guard, Obj obj) {
        return isMerged(obj) ? admits(typeSystem, guard) : typeSystem.isSubtype(guard, obj.getType());
    }

    /**
     * @return whether a merged array object passes a check against
     * {@code guard}: an array type of reference elements, or a type that
     * {@code Object[]} is assignable to ({@code Object}, {@code Cloneable},
     * {@code Serializable}). An array of reference component {@code C}
     * passes exactly the checks against these types whose element type is
     * a supertype of {@code C}; this answers for any component, so it
     * passes at least what each array of the object passes, also for the
     * components that join the object later.
     */
    public static boolean admits(TypeSystem typeSystem, Type guard) {
        if (guard instanceof ArrayType arrayType) {
            return arrayType.elementType() instanceof ReferenceType;
        }
        return typeSystem.isAssignable(guard,
                typeSystem.getArrayType(typeSystem.objectType(), 1));
    }
}
