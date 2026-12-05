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

import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/**
 * The sequence of identity hash codes a thread draws. HotSpot's default
 * generator (hashCode=5, a thread-local xorshift of four words) returns the
 * low 31 bits of each new word, so a few consecutive codes give its state,
 * and the codes after them can be computed.
 */
final class IdentityHashSequence {

    /**
     * The consecutive codes at the start of a list of codes.
     */
    static final int PREFIX = 8;

    private static final int WORDS = 4;

    /**
     * More draws between two codes than any solve of a test makes.
     */
    private static final long LIMIT = 100_000_000;

    private IdentityHashSequence() {
    }

    /**
     * @param codes codes drawn by one thread, the first {@link #PREFIX}
     *              consecutively
     * @return the positions in the thread's sequence of the codes after
     * those, counted from the first one
     */
    static List<Long> positions(List<Integer> codes) {
        int[] state = stateAfterPrefix(codes);
        List<Long> positions = new ArrayList<>();
        long position = PREFIX;
        for (int code : codes.subList(PREFIX, codes.size())) {
            long end = position + LIMIT;
            while (next(state) != code) {
                if (++position > end) {
                    throw new IllegalStateException("code " + code + " not in the sequence");
                }
            }
            positions.add(position++);
        }
        return positions;
    }

    /**
     * @param codes  codes drawn by one thread, the first {@link #PREFIX}
     *               consecutively
     * @param sought codes of any thread, in any order
     * @return per sought code, its position in the thread's sequence before
     * {@code end}, or -1 if it is not there
     */
    static List<Long> find(List<Integer> codes, List<Integer> sought, long end) {
        Map<Integer, Long> found = Maps.newMap();
        sought.forEach(code -> found.put(code, -1L));
        int[] state = stateAfterPrefix(codes);
        for (long position = PREFIX; position < end; ++position) {
            found.replace(next(state), -1L, position);
        }
        return sought.stream().map(found::get).toList();
    }

    /**
     * Finds the top bits of the words of the first codes, which the codes
     * do not show, by the codes that follow.
     */
    private static int[] stateAfterPrefix(List<Integer> codes) {
        for (int bits = 0; bits < 1 << WORDS; ++bits) {
            int[] state = new int[WORDS];
            for (int i = 0; i < WORDS; ++i) {
                state[i] = codes.get(i) | (bits >>> i & 1) << 31;
            }
            boolean same = true;
            for (int i = WORDS; i < PREFIX; ++i) {
                same &= next(state) == codes.get(i);
            }
            if (same) {
                return state;
            }
        }
        throw new IllegalStateException("not the sequence of hashCode=5: " + codes);
    }

    private static int next(int[] state) {
        int t = state[0] ^ state[0] << 11;
        int w = state[3];
        w = w ^ w >>> 19 ^ t ^ t >>> 8;
        System.arraycopy(state, 1, state, 0, WORDS - 1);
        state[WORDS - 1] = w;
        return w & Integer.MAX_VALUE;
    }
}
