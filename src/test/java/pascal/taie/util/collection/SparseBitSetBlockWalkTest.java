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

import java.util.Arrays;
import java.util.BitSet;
import java.util.Random;
import java.util.function.Supplier;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The walks of {@link SparseBitSet} that read a block of both sets once
 * ({@code contains}, {@code orSummary}, {@code minus} and
 * {@code andCardinality} with stored bits) answer as {@link BitSet} does,
 * for every combination of packed sides, all-zero blocks, absent blocks and
 * areas, and tables and areas of different lengths.
 */
class SparseBitSetBlockWalkTest {

    private static final int BLOCK_BITS = 1 << (SparseBitSet.SHIFT2 + SparseBitSet.SHIFT3);

    private static final int AREA_BITS = SparseBitSet.BLOCKS_PER_AREA * BLOCK_BITS;

    private static final int SEQUENCES = 2000;

    /**
     * The bits of a random set: absent areas and blocks, areas that end at
     * different blocks, blocks of few and of many words.
     */
    private static BitSet randomBits(Random random) {
        BitSet bits = new BitSet();
        int areas = random.nextInt(5);
        for (int w1 = 0; w1 < areas; ++w1) {
            if (random.nextInt(3) == 0) {
                continue;
            }
            int blocks = 1 << random.nextInt(8);
            for (int i = random.nextInt(8); i > 0; --i) {
                int block = w1 * AREA_BITS + random.nextInt(blocks) * BLOCK_BITS;
                for (int n = 1 + random.nextInt(12); n > 0; --n) {
                    bits.set(block + random.nextInt(BLOCK_BITS));
                }
            }
        }
        return bits;
    }

    /** A subset of {@code bits} or bits of its own, at times both. */
    private static BitSet otherBits(BitSet bits, Random random) {
        int kind = random.nextInt(4);
        BitSet other = kind == 0 ? randomBits(random) : (BitSet) bits.clone();
        if (kind >= 2) {
            for (int i = bits.nextSetBit(0); i >= 0; i = bits.nextSetBit(i + 1)) {
                if (random.nextInt(4) == 0) {
                    other.clear(i);
                }
            }
        }
        if (kind == 3 && !bits.isEmpty()) {
            // one more bit in a block that the first set may hold
            other.set(bits.nextSetBit(random.nextInt(bits.length())) ^ random.nextInt(BLOCK_BITS));
        }
        return other;
    }

    /** Form 0: blocks, 1: blocks with all-zero ones, 2: packed. */
    private static SparseBitSet inForm(BitSet bits, int form, Random random) {
        SparseBitSet set = new SparseBitSet();
        bits.stream().forEach(set::set);
        if (form == 1) {
            for (int i = random.nextInt(6); i >= 0; --i) {
                int bit = random.nextInt(6 * AREA_BITS);
                if (set.set(bit)) {
                    set.clear(bit);
                }
            }
        } else if (form == 2) {
            set.pack();
            assertTrue(set.isPacked());
        }
        return set;
    }

    private static boolean contains(BitSet bits, BitSet other) {
        BitSet rest = (BitSet) other.clone();
        rest.andNot(bits);
        return rest.isEmpty();
    }

    private static SparseBitSet built(BitSet bits) {
        SparseBitSet set = new SparseBitSet();
        bits.stream().forEach(set::set);
        return set;
    }

    /** {@code addShape}, which leaves all-zero blocks where they are. */
    private static long[] shapeOf(SparseBitSet set) {
        long[] shape = new long[SparseBitSet.SHAPE_LENGTH];
        set.addShape(shape);
        return shape;
    }

    /**
     * Checks the operations of a set of {@code x} with one of {@code y}. Each
     * operation gets sets of its own, as some remove the all-zero blocks of
     * their receiver.
     */
    private static void assertMatches(BitSet x, BitSet y, int formX, int formY,
                                      Random random, String at) {
        SparseBitSet a = inForm(x, formX, random);
        SparseBitSet b = inForm(y, formY, random);
        assertEquals(contains(x, y), a.contains(b), at + " contains");
        assertContents(x, formX, a, at);
        assertContents(y, formY, b, at);

        a = inForm(x, formX, random);
        b = inForm(y, formY, random);
        long[] shapeB = shapeOf(b);
        assertSummary(x, y, a, b, at);
        assertArrayEquals(shapeB, shapeOf(b), at + " argument of orSummary");
        assertContents(x, formX, a, at);

        assertDifference(x, y, inForm(x, formX, random), inForm(y, formY, random), at);
        assertIntersection(x, y, () -> inForm(x, formX, random), () -> inForm(y, formY, random), at);
    }

    /** Checks the operations of a set of {@code x} with itself. */
    private static void assertMatchesItself(BitSet x, int form, Random random, String at) {
        SparseBitSet a = inForm(x, form, random);
        assertTrue(a.contains(a), at + " contains");
        a = inForm(x, form, random);
        assertSummary(x, x, a, a, at);
        assertContents(x, form, a, at);
        a = inForm(x, form, random);
        assertDifference(x, x, a, a, at);
        SparseBitSet same = inForm(x, form, random);
        assertIntersection(x, x, () -> same, () -> same, at);
    }

    private static void assertContents(BitSet bits, int form, SparseBitSet set, String at) {
        assertEquals(form == 2, set.isPacked(), at);
        assertArrayEquals(bits.stream().toArray(), bitsOf(set), at);
    }

    private static void assertSummary(BitSet x, BitSet y, SparseBitSet a, SparseBitSet b, String at) {
        BitSet union = (BitSet) x.clone();
        union.or(y);
        long summary = a.orSummary(b);
        assertEquals(built(union).hashCode(), SparseBitSet.unionHash(summary), at + " union hash");
        assertEquals(union.cardinality(), SparseBitSet.unionCardinality(summary), at + " union size");
    }

    private static void assertDifference(BitSet x, BitSet y, SparseBitSet a, SparseBitSet b, String at) {
        BitSet added = (BitSet) x.clone();
        added.andNot(y);
        long[] shapeA = shapeOf(a);
        long[] shapeB = shapeOf(b);
        SparseBitSet difference = a.minus(b);
        assertArrayEquals(shapeA, shapeOf(a), at + " receiver of minus");
        assertArrayEquals(shapeB, shapeOf(b), at + " argument of minus");
        assertFalse(difference.isPacked(), at);
        SparseBitSet builtDifference = built(added);
        assertArrayEquals(shapeOf(builtDifference), shapeOf(difference), at + " difference shape");
        assertArrayEquals(builtDifference.toPacked(), difference.toPacked(), at + " difference");
    }

    private static void assertIntersection(BitSet x, BitSet y, Supplier<SparseBitSet> first,
                                           Supplier<SparseBitSet> second, String at) {
        BitSet both = (BitSet) x.clone();
        both.and(y);
        int[] common = both.stream().toArray();
        for (int limit : new int[]{-1, 0, 1, common.length - 1, common.length, common.length + 2}) {
            SparseBitSet a = first.get();
            SparseBitSet b = second.get();
            long[] shapeA = shapeOf(a);
            long[] shapeB = shapeOf(b);
            int stored = Math.max(0, Math.min(common.length, limit));
            int[] expected = Arrays.copyOf(common, common.length + 3);
            Arrays.fill(expected, stored, expected.length, -2);
            int[] indexes = new int[expected.length];
            Arrays.fill(indexes, -2);
            String where = at + " limit " + limit;
            assertEquals(common.length, a.andCardinality(b, indexes, limit), where);
            assertArrayEquals(expected, indexes, where);
            assertArrayEquals(shapeA, shapeOf(a), where + " receiver");
            assertArrayEquals(shapeB, shapeOf(b), where + " argument");
        }
    }

    @Test
    void everyPairOfFormsMatchesBitSet() {
        Random random = new Random(20261130L);
        int contained = 0;
        for (int s = 0; s < SEQUENCES; ++s) {
            BitSet x = randomBits(random);
            BitSet y = otherBits(x, random);
            contained += !y.isEmpty() && contains(x, y) ? 1 : 0;
            for (int forms = 0; forms < 9; ++forms) {
                String at = "sequence " + s + " forms " + forms;
                assertMatches(x, y, forms % 3, forms / 3, random, at);
                assertMatches(y, x, forms / 3, forms % 3, random, at + " swapped");
            }
            for (int form = 0; form < 3; ++form) {
                assertMatchesItself(x, form, random, "sequence " + s + " itself, form " + form);
            }
        }
        assertTrue(contained > SEQUENCES / 5, "contained: " + contained);
    }

    private static int[] bitsOf(SparseBitSet set) {
        BitSet bits = new BitSet();
        for (int i = set.nextSetBit(0); i >= 0; i = set.nextSetBit(i + 1)) {
            bits.set(i);
        }
        return bits.stream().toArray();
    }

    /** One set holds a word, a block or an area that the other one lacks. */
    @Test
    void missingPartsAreNotContained() {
        int[] missing = {
                64, // a word of a common block, below another word of it
                BLOCK_BITS, // a block between two common blocks
                2 * BLOCK_BITS + 3, // another one, not at its first bit
                AREA_BITS, // an area between two common areas
                9 * AREA_BITS // past the end of the table
        };
        for (int bit : missing) {
            BitSet x = new BitSet();
            x.set(5);
            x.set(130);
            x.set(AREA_BITS - 1);
            x.set(2 * AREA_BITS + 7);
            x.clear(bit);
            BitSet y = (BitSet) x.clone();
            y.set(bit);
            for (int forms = 0; forms < 4; ++forms) {
                int formX = (forms & 1) * 2;
                int formY = forms & 2;
                Random random = new Random(1);
                String at = "bit " + bit + " forms " + forms;
                assertFalse(inForm(x, formX, random).contains(inForm(y, formY, random)), at);
                assertTrue(inForm(y, formY, random).contains(inForm(x, formX, random)), at);
                assertMatches(x, y, formX, formY, random, at);
                assertMatches(y, x, formY, formX, random, at + " swapped");
            }
        }
    }
}
