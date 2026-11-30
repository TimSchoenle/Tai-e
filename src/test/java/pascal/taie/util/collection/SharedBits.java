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

package pascal.taie.util.collection;

import java.util.Collection;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Set;

/**
 * Lets tests of other packages see which sets share their bits.
 */
public final class SharedBits {

    private SharedBits() {
    }

    /**
     * @return whether two of the given sets, which are all different
     * objects, have the same bit set object.
     */
    public static boolean anyTwoShare(Collection<? extends Set<?>> sets) {
        Map<Object, Object> ownerOfBits = new IdentityHashMap<>();
        for (Set<?> set : sets) {
            if (set instanceof CopyOnWriteIndexerBitSet<?> cow && cow.isShared()) {
                Object owner = ownerOfBits.put(cow.bits(), set);
                if (owner != null && owner != set) {
                    return true;
                }
            }
        }
        return false;
    }

    /**
     * @return the number of words of the bits of a set that shares them, or
     * 0 for another set.
     */
    public static int sharedWords(Set<?> set) {
        return set instanceof CopyOnWriteIndexerBitSet<?> cow && cow.isShared()
                ? cow.bits().size() / Long.SIZE : 0;
    }
}
