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

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * The walks that read the other set block by block (the operand cursor of
 * {@link SparseBitSet}) give the results of two unpacked sets, for every
 * combination of packed and unpacked sides: {@code andCardinality} with and
 * without stored bits, {@code forEachAnd} in its order, and
 * {@code intersection}.
 */
class SparseBitSetOperandCursorTest {

    private static final int BLOCK_BITS = 1 << (SparseBitSet.SHIFT2 + SparseBitSet.SHIFT3);

    /** One block, a few blocks, many blocks and areas. */
    private static final int[] RANGES = {BLOCK_BITS, 4 * BLOCK_BITS, 1 << 18, 1 << 22};

    private static final int SEQUENCES = 600;

    /**
     * A random set of the range: empty at times, scattered or clustered
     * bits, at times a run of one bit per word over many words or a block
     * that only one side holds.
     */
    private static SparseBitSet randomSet(Random random, int range) {
        SparseBitSet set = new SparseBitSet();
        int shape = random.nextInt(8);
        if (shape == 0) {
            return set;
        }
        int n = 1 + random.nextInt(120);
        int base = random.nextInt(range);
        for (int i = 0; i < n; i++) {
            set.set(shape <= 3
                    ? Math.min(range - 1, base + random.nextInt(3 * BLOCK_BITS))
                    : random.nextInt(range));
        }
        if (shape == 7) {
            int start = random.nextInt(range) >> 6;
            for (int word = start; word < Math.min(range >> 6, start + 500); word++) {
                set.set((word << 6) + random.nextInt(64));
            }
        }
        return set;
    }

    private static SparseBitSet copyOf(SparseBitSet set, boolean pack) {
        SparseBitSet copy = SparseBitSet.ofPacked(set.toPacked());
        if (pack) {
            copy.pack();
        }
        return copy;
    }

    private static List<Integer> forEachAnd(SparseBitSet a, IBitSet b) {
        List<Integer> bits = new ArrayList<>();
        a.forEachAnd(b, bits::add);
        return bits;
    }

    @Test
    void walksOverEveryPackingMatchTheUnpackedSets() {
        Random random = new Random(20261128L);
        for (int s = 0; s < SEQUENCES; s++) {
            int range = RANGES[s % RANGES.length];
            SparseBitSet a = randomSet(random, range);
            // a share of b equal to bits of a, so that blocks coincide
            SparseBitSet b = random.nextBoolean() ? randomSet(random, range) : a.copy();
            for (int i = random.nextInt(40); i > 0; i--) {
                b.set(random.nextInt(range));
            }
            int expectedCount = a.copy().andCardinality(b.copy());
            List<Integer> expectedBits = forEachAnd(a.copy(), b.copy());
            assertEquals(expectedCount, expectedBits.size());
            SparseBitSet expectedAnd = a.copy();
            expectedAnd.and(b);
            for (int combination = 0; combination < 4; combination++) {
                SparseBitSet x = copyOf(a, (combination & 1) != 0);
                SparseBitSet y = copyOf(b, (combination & 2) != 0);
                String at = "sequence " + s + " combination " + combination;
                assertEquals(expectedCount, x.andCardinality(y), at);
                assertEquals(expectedCount, y.andCardinality(x), at);
                assertEquals(expectedBits, forEachAnd(x, y), at);
                assertEquals(expectedBits, forEachAnd(y, x), at);
                assertArrayEquals(expectedAnd.toPacked(), x.intersection(y).toPacked(), at);
                assertArrayEquals(expectedAnd.toPacked(), y.intersection(x).toPacked(), at);
                assertStores(expectedBits, x, y, at);
                assertStores(expectedBits, y, x, at);
            }
        }
    }

    /**
     * The stored bits are the first {@code limit} bits of the intersection
     * in ascending order, at limits below, at and above the count.
     */
    private static void assertStores(List<Integer> expected, SparseBitSet x, IBitSet y, String at) {
        int count = expected.size();
        for (int limit : new int[]{0, 1, Math.max(0, count - 1), count, count + 1, count + 7}) {
            int[] indexes = new int[limit + 1];
            Arrays.fill(indexes, -2);
            assertEquals(count, x.andCardinality(y, indexes, limit), at + " limit " + limit);
            int stored = Math.min(count, limit);
            for (int i = 0; i < stored; i++) {
                assertEquals(expected.get(i).intValue(), indexes[i], at + " limit " + limit + " at " + i);
            }
            // nothing is written past the stored bits
            for (int i = stored; i < indexes.length; i++) {
                assertEquals(-2, indexes[i], at + " limit " + limit + " past " + i);
            }
        }
    }

    @Test
    void storedBitsWithAnArgumentOfAnotherKindMatchForEachAnd() {
        Random random = new Random(7L);
        for (int s = 0; s < 100; s++) {
            SparseBitSet a = randomSet(random, RANGES[s % 3]);
            RegularBitSet b = new RegularBitSet();
            for (int i = random.nextInt(200); i > 0; i--) {
                b.set(random.nextInt(RANGES[s % 3]));
            }
            List<Integer> expected = new ArrayList<>();
            a.forEachAnd(b, expected::add);
            assertStores(expected, a, b, "sparse sequence " + s);
            List<Integer> fromRegular = new ArrayList<>();
            b.forEachAnd(a, fromRegular::add);
            assertStores(fromRegular, copyOf(a, true), b, "packed sequence " + s);
        }
    }
}
