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

package pascal.taie.language.classes;

import org.jspecify.annotations.Nullable;
import pascal.taie.ir.proginfo.MethodRef;

/**
 * A direct-mapped cache in front of the final dispatch answers of {@link ClassHierarchyImpl}
 * (option {@code perf-dispatch-fastpath}): one slot per hash of (method reference, receiver class),
 * matched by the identity of both, holding the answer the hierarchy keeps for that pair. A later
 * pair of the same hash overwrites the slot, so a lookup may miss where the hierarchy's map would
 * answer; it never answers differently.
 * <p>
 * {@link #clear()} replaces the epoch token that every slot written since carries, so it costs
 * no pass over the slots: a slot of an earlier epoch never matches again. The hierarchy clears
 * it wherever it drops its own answers. Like those answers, it is for one thread; a slot read while another
 * thread writes it could pair a key with the answer of another key.
 */
final class DispatchFastPath {

    /**
     * The table has {@code 1 << BITS} slots.
     */
    static final int BITS = 16;

    /**
     * Each slot takes four entries: epoch token, method reference, receiver class, answer.
     */
    private static final int STRIDE = 4;

    private final Object[] slots = new Object[STRIDE << BITS];

    /**
     * The token of the current epoch; a fresh object per {@link #clear()}, compared by identity.
     */
    private Object epoch = new Object();

    /**
     * @return the answer kept for {@code receiverClass} and this very {@code methodRef} instance
     * in the current epoch, or null if the slot holds none
     */
    @Nullable Object get(JClass receiverClass, MethodRef methodRef) {
        Object[] s = slots;
        int base = slotOf(receiverClass, methodRef);
        if (s[base] == epoch && s[base + 1] == methodRef && s[base + 2] == receiverClass) {
            return s[base + 3];
        }
        return null;
    }

    /**
     * Keeps {@code answer} for {@code receiverClass} and {@code methodRef} in the current epoch;
     * the caller passes the answer that the hierarchy keeps for that pair now.
     */
    void put(JClass receiverClass, MethodRef methodRef, Object answer) {
        Object[] s = slots;
        int base = slotOf(receiverClass, methodRef);
        s[base] = epoch;
        s[base + 1] = methodRef;
        s[base + 2] = receiverClass;
        s[base + 3] = answer;
    }

    /**
     * Drops every answer kept so far.
     */
    void clear() {
        epoch = new Object();
    }

    /**
     * @return the first entry of the slot of the pair: the reference's content hash (cached by
     * {@link MethodRef}) mixed with the class's hierarchy index
     */
    private static int slotOf(JClass receiverClass, MethodRef methodRef) {
        int h = (methodRef.hashCode() * 0x9E3779B9 + receiverClass.getIndex()) * 0x85EBCA6B;
        return (h >>> (Integer.SIZE - BITS)) * STRIDE;
    }
}
