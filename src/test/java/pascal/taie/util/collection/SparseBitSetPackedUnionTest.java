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
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link SparseBitSet#packedUnion} and {@link SparseBitSet#packedOrInPlace}:
 * on the words of {@link SparseBitSet#toPacked()} (and, for the union, on a
 * snapshot of a packed set), for a merged set in blocks or packed and for
 * single bits, the result holds the words {@code toPacked()} gives of the
 * set after {@link SparseBitSet#or}; the union writes neither side, the
 * in-place or writes only when every bit falls into a non-zero word and
 * then only those words, and never the merged set's words.
 */
class SparseBitSetPackedUnionTest {

    @Test
    void packedUnionEqualsTheWordsOfOr() {
        int newBlocks = 0;
        for (int seed = 0; seed < 2000; ++seed) {
            Random random = new Random(seed);
            SparseBitSet self = randomSet(random);
            SparseBitSet other = random.nextInt(4) == 0 ? subset(self, random) : randomSet(random);
            SparseBitSet expected = self.copy();
            expected.or(other);
            long[] expectedWords = expected.toPacked();
            if (blocks(expectedWords) > blocks(self.toPacked())) {
                ++newBlocks;
            }
            long[] words = self.toPacked();
            long[] wordsBefore = words.clone();
            SparseBitSet stored = self.copy();
            stored.pack();
            SparseBitSet.PackedSnapshot snapshot = stored.packedSnapshot();
            assertTrue(snapshot != null);
            for (boolean otherPacked : new boolean[]{false, true}) {
                SparseBitSet merged = other.copy();
                if (otherPacked) {
                    merged.pack();
                }
                SparseBitSet mergedBefore = merged.copy();
                assertArrayEquals(expectedWords, SparseBitSet.packedUnion(words, merged),
                        "seed " + seed);
                assertArrayEquals(expectedWords, SparseBitSet.packedUnion(snapshot, merged),
                        "seed " + seed);
                assertEquals(mergedBefore, merged, "seed " + seed);
                assertEquals(otherPacked, merged.isPacked(), "seed " + seed);
            }
            int[] shuffled = shuffle(bits(other), random);
            assertArrayEquals(expectedWords, SparseBitSet.packedUnion(words, shuffled.clone()),
                    "seed " + seed);
            assertArrayEquals(expectedWords, SparseBitSet.packedUnion(snapshot, shuffled),
                    "seed " + seed);
            assertArrayEquals(wordsBefore, words, "seed " + seed);
            assertEquals(self, SparseBitSet.ofSnapshot(snapshot), "seed " + seed);
            assertEquals(expected, SparseBitSet.ofPacked(SparseBitSet.packedUnion(words, other)),
                    "seed " + seed);
        }
        assertTrue(newBlocks > 300, "unions with a new block: " + newBlocks);
        // empty on either side
        SparseBitSet empty = new SparseBitSet();
        SparseBitSet one = new SparseBitSet();
        one.set(70);
        one.set(1 << 20);
        assertArrayEquals(one.toPacked(), SparseBitSet.packedUnion(one.toPacked(), empty));
        assertArrayEquals(one.toPacked(), SparseBitSet.packedUnion(empty.toPacked(), one));
        assertArrayEquals(one.toPacked(), SparseBitSet.packedUnion(empty.toPacked(), new int[]{70, 1 << 20}));
        assertArrayEquals(new long[0], SparseBitSet.packedUnion(empty.toPacked(), new int[0]));
        // a set whose blocks hold zero words only
        SparseBitSet cleared = new SparseBitSet();
        cleared.set(5000);
        cleared.clear(5000);
        assertArrayEquals(one.toPacked(), SparseBitSet.packedUnion(one.toPacked(), cleared));
    }

    @Test
    void packedOrInPlaceWritesOnlyWhenEveryBitFallsIntoANonZeroWord() {
        int inPlace = 0;
        int refused = 0;
        for (int seed = 0; seed < 2000; ++seed) {
            Random random = new Random(seed);
            SparseBitSet self = randomSet(random);
            SparseBitSet other = random.nextInt(2) == 0 ? sameWords(self, random) : randomSet(random);
            boolean fits = fitsWords(self, other);
            SparseBitSet expected = self.copy();
            expected.or(other);
            long[] before = self.toPacked();
            for (boolean otherPacked : new boolean[]{false, true}) {
                SparseBitSet merged = other.copy();
                if (otherPacked) {
                    merged.pack();
                }
                SparseBitSet mergedBefore = merged.copy();
                long[] words = self.toPacked();
                boolean done = SparseBitSet.packedOrInPlace(words, merged);
                assertEquals(fits, done, "seed " + seed);
                assertArrayEquals(fits ? expected.toPacked() : before, words, "seed " + seed);
                assertEquals(mergedBefore, merged, "seed " + seed);
                if (fits) {
                    assertOnlyMergedWordsChanged(before, words, other, seed);
                }
            }
            long[] words = self.toPacked();
            assertEquals(fits, SparseBitSet.packedOrInPlace(words, shuffle(bits(other), random)),
                    "seed " + seed);
            assertArrayEquals(fits ? expected.toPacked() : before, words, "seed " + seed);
            if (fits) {
                ++inPlace;
            } else {
                ++refused;
            }
        }
        assertTrue(inPlace > 300, "in place: " + inPlace);
        assertTrue(refused > 300, "refused: " + refused);
        // empty on either side; a bit in a new word of a present block, in a new block
        SparseBitSet one = new SparseBitSet();
        one.set(70);
        long[] words = one.toPacked();
        assertTrue(SparseBitSet.packedOrInPlace(words, new SparseBitSet()));
        assertTrue(SparseBitSet.packedOrInPlace(words, new int[0]));
        assertTrue(SparseBitSet.packedOrInPlace(new long[0], new int[0]));
        assertTrue(SparseBitSet.packedOrInPlace(words, new int[]{71, 127}));
        assertFalse(SparseBitSet.packedOrInPlace(words, new int[]{72, 128}));
        assertFalse(SparseBitSet.packedOrInPlace(words, new int[]{1 << 20}));
        assertFalse(SparseBitSet.packedOrInPlace(new long[0], new int[]{3}));
        SparseBitSet expected = new SparseBitSet();
        expected.set(70);
        expected.set(71);
        expected.set(127);
        assertArrayEquals(expected.toPacked(), words);
    }

    /**
     * The words that changed are words that {@code other} has bits in.
     */
    private static void assertOnlyMergedWordsChanged(long[] before, long[] after,
                                                     SparseBitSet other, int seed) {
        SparseBitSet was = SparseBitSet.ofPacked(before);
        SparseBitSet now = SparseBitSet.ofPacked(after);
        for (int bit = now.nextSetBit(0); bit >= 0; bit = now.nextSetBit(bit + 1)) {
            if (!was.get(bit)) {
                assertTrue(other.get(bit), "seed " + seed + " bit " + bit);
            }
        }
    }

    /**
     * @return whether every non-zero word of {@code other} is a non-zero
     * word of {@code self}
     */
    private static boolean fitsWords(SparseBitSet self, SparseBitSet other) {
        for (int bit : bits(other)) {
            int word = bit & ~63;
            boolean present = false;
            for (int b = word; b < word + 64; ++b) {
                present |= self.get(b);
            }
            if (!present) {
                return false;
            }
        }
        return true;
    }

    /**
     * Bits in the non-zero words of {@code set}, some of them not in it,
     * and now and then one bit elsewhere.
     */
    private static SparseBitSet sameWords(SparseBitSet set, Random random) {
        SparseBitSet result = new SparseBitSet();
        for (int bit : bits(set)) {
            if (random.nextBoolean()) {
                result.set((bit & ~63) + random.nextInt(64));
            }
        }
        if (random.nextInt(4) == 0) {
            result.set(random.nextInt(1 << 13));
        }
        return result;
    }

    private static int blocks(long[] toPacked) {
        int blocks = 0;
        for (int at = 0; at < toPacked.length; at += 1 + Long.bitCount(toPacked[at] & 0xFF)) {
            ++blocks;
        }
        return blocks;
    }

    /**
     * Bits in few blocks, several per word, some blocks far apart.
     */
    private static SparseBitSet randomSet(Random random) {
        SparseBitSet set = new SparseBitSet();
        int n = random.nextInt(40);
        for (int i = 0; i < n; ++i) {
            int base = random.nextInt(4) == 0 ? random.nextInt(1 << 20) : 0;
            set.set(base + random.nextInt(1 << 12));
        }
        return set;
    }

    private static SparseBitSet subset(SparseBitSet set, Random random) {
        SparseBitSet subset = new SparseBitSet();
        for (int bit : bits(set)) {
            if (random.nextBoolean()) {
                subset.set(bit);
            }
        }
        return subset;
    }

    private static int[] bits(SparseBitSet set) {
        int[] bits = new int[set.cardinality()];
        int i = 0;
        for (int bit = set.nextSetBit(0); bit >= 0; bit = set.nextSetBit(bit + 1)) {
            bits[i++] = bit;
        }
        return bits;
    }

    private static int[] shuffle(int[] bits, Random random) {
        int[] shuffled = Arrays.copyOf(bits, bits.length);
        for (int i = shuffled.length - 1; i > 0; --i) {
            int j = random.nextInt(i + 1);
            int t = shuffled[i];
            shuffled[i] = shuffled[j];
            shuffled[j] = t;
        }
        return shuffled;
    }
}
