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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import java.lang.reflect.Field;
import java.lang.reflect.Method;

/**
 * Tells whether the identity hash code of an object was drawn, without
 * drawing it: HotSpot keeps a drawn code in the header word of an unlocked
 * object. The position of the code in the word is found by an object of a
 * known code.
 */
final class IdentityHashes {

    private static final Object UNSAFE;

    private static final Method GET_LONG;

    private static final int SHIFT;

    static {
        try {
            Class<?> type = Class.forName("sun.misc.Unsafe");
            Field field = type.getDeclaredField("theUnsafe");
            field.setAccessible(true);
            UNSAFE = field.get(null);
            GET_LONG = type.getMethod("getLong", Object.class, long.class);
            SHIFT = findShift();
        } catch (ReflectiveOperationException e) {
            throw new ExceptionInInitializerError(e);
        }
        if (isDrawn(new Object())) {
            throw new IllegalStateException("a new object has a code");
        }
    }

    private IdentityHashes() {
    }

    private static int findShift() {
        Object o = new Object();
        int code = System.identityHashCode(o);
        for (int shift = 0; shift < Long.SIZE - Integer.SIZE; ++shift) {
            if (codeAt(o, shift) == code) {
                return shift;
            }
        }
        throw new IllegalStateException("no identity hash code in the header word");
    }

    private static int codeAt(Object o, int shift) {
        try {
            return (int) ((long) GET_LONG.invoke(UNSAFE, o, 0L) >>> shift) & Integer.MAX_VALUE;
        } catch (ReflectiveOperationException e) {
            throw new IllegalStateException(e);
        }
    }

    static boolean isDrawn(Object o) {
        return codeAt(o, SHIFT) != 0;
    }
}
