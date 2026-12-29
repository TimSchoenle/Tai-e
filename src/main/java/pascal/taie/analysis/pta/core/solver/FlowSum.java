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

/**
 * How many pairs were counted, and the sum of a hash of each: two counts of
 * the same pairs are equal in any order, and a pair that one of them lacks,
 * has twice or has with another partner shows in the sum. So whoever stores
 * the pairs can prove that none was lost on the way, without a second copy.
 */
public final class FlowSum {

    private long count;

    private long sum;

    /**
     * Counts a pair of indexes.
     */
    public void add(int first, int second) {
        count++;
        sum += hash((long) first << 32 | second & 0xFFFF_FFFFL);
    }

    void add(FlowSum other) {
        count += other.count;
        sum += other.sum;
    }

    public long count() {
        return count;
    }

    /** Mixes all bits, so that sums of neighbouring pairs do not cancel out. */
    private static long hash(long pair) {
        long mixed = pair + 0x9E37_79B9_7F4A_7C15L;
        mixed = (mixed ^ mixed >>> 30) * 0xBF58_476D_1CE4_E5B9L;
        mixed = (mixed ^ mixed >>> 27) * 0x94D0_49BB_1331_11EBL;
        return mixed ^ mixed >>> 31;
    }

    @Override
    public boolean equals(Object o) {
        return o instanceof FlowSum other && count == other.count && sum == other.sum;
    }

    @Override
    public int hashCode() {
        return Long.hashCode(sum);
    }

    @Override
    public String toString() {
        return count + "/" + Long.toHexString(sum);
    }
}
