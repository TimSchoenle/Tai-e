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

import java.util.Arrays;

/**
 * A counting-only histogram of non-negative sizes by power of two: bucket
 * {@code b} counts the sizes in {@code [2^(b-1), 2^b)}, bucket 0 the size 0.
 * It also sums the sizes per bucket. Sizing data for later work; it changes
 * nothing it counts.
 */
public final class Log2Histogram {

    private static final int BUCKETS = Integer.SIZE;

    private final long[] counts = new long[BUCKETS];

    private final long[] sums = new long[BUCKETS];

    /**
     * Counts {@code size}.
     *
     * @throws IllegalArgumentException if {@code size} is negative
     */
    public void record(int size) {
        if (size < 0) {
            throw new IllegalArgumentException("size must be >= 0, got " + size);
        }
        int bucket = bucketOf(size);
        counts[bucket]++;
        sums[bucket] += size;
    }

    /**
     * @return the bucket of {@code size}: 0 for 0, else one more than the
     * index of its highest bit.
     */
    static int bucketOf(int size) {
        return Integer.SIZE - Integer.numberOfLeadingZeros(size);
    }

    /**
     * @return the number of sizes counted in {@code bucket}.
     */
    public long count(int bucket) {
        return counts[bucket];
    }

    /**
     * @return the sum of the sizes counted in {@code bucket}.
     */
    public long sum(int bucket) {
        return sums[bucket];
    }

    public void clear() {
        Arrays.fill(counts, 0);
        Arrays.fill(sums, 0);
    }

    /**
     * @return the non-empty buckets as {@code <2^b: count (sum)}, separated
     * by {@code "; "}; {@code "none"} if nothing was counted.
     */
    @Override
    public String toString() {
        StringBuilder sb = new StringBuilder();
        for (int b = 0; b < BUCKETS; b++) {
            if (counts[b] != 0) {
                sb.append(sb.isEmpty() ? "" : "; ")
                        .append("<").append(1L << b).append(": ")
                        .append(counts[b]).append(" (").append(sums[b]).append(")");
            }
        }
        return sb.isEmpty() ? "none" : sb.toString();
    }
}
