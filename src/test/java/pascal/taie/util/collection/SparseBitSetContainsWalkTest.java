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

import java.lang.reflect.Field;
import java.util.Arrays;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The block walk of {@link SparseBitSet#packedContains} answers as the word
 * walk it replaced, and the cheap answers before it are taken.
 */
class SparseBitSetContainsWalkTest {

    private static final int BLOCK_BITS = 512;

    @Test
    void answersAsTheWordWalk() {
        int contained = 0;
        int notContained = 0;
        for (int seed = 0; seed < 4000; ++seed) {
            Random random = new Random(seed);
            SparseBitSet self = randomSet(random);
            SparseBitSet other = testedSet(self, random);
            long[] words = self.toPacked();
            long[] wordsBefore = words.clone();
            long[] tested = other.toPacked();
            boolean expected = ReferencePackedContains.toPackedContains(words, tested);
            assertEquals(expected, ReferencePackedContains.packContains(words, tested));
            contained += expected ? 1 : 0;
            notContained += expected ? 0 : 1;
            SparseBitSet stored = self.copy();
            stored.pack();
            SparseBitSet.PackedSnapshot snapshot = stored.packedSnapshot();
            assertNotNull(snapshot);
            // the set of the snapshot itself, and one of equal words in another array
            SparseBitSet equal = SparseBitSet.ofPacked(words);
            equal.pack();
            assertSame(snapshot.key(), stored.packedKey());
            assertNotSame(snapshot.key(), equal.packedKey());
            assertTrue(SparseBitSet.packedContains(snapshot, stored), "seed " + seed);
            assertTrue(SparseBitSet.packedContains(snapshot, equal), "seed " + seed);
            // of an invalid state, then of a valid one, then packed
            SparseBitSet invalid = SparseBitSet.ofPacked(tested);
            SparseBitSet valid = SparseBitSet.ofPacked(tested);
            valid.cardinality();
            SparseBitSet packed = SparseBitSet.ofPacked(tested);
            packed.pack();
            for (SparseBitSet o : new SparseBitSet[]{invalid, valid, packed, other}) {
                String at = "seed " + seed;
                assertEquals(expected, SparseBitSet.packedContains(words, o), at);
                assertEquals(expected, SparseBitSet.packedContains(snapshot, o), at);
            }
            assertArrayEquals(wordsBefore, words);
            assertArrayEquals(tested, packed.toPacked());
            assertArrayEquals(tested, invalid.toPacked());
        }
        assertTrue(contained > 800, "contained: " + contained);
        assertTrue(notContained > 800, "not contained: " + notContained);
    }

    /** All-zero blocks and a count that a clear made stale reject nothing. */
    @Test
    void clearedBlocksAreNotTested() {
        SparseBitSet self = new SparseBitSet();
        self.set(BLOCK_BITS);
        SparseBitSet other = self.copy();
        for (int block = 2; block < 40; ++block) {
            other.set(block * BLOCK_BITS);
        }
        other.cardinality();
        for (int block = 2; block < 40; ++block) {
            other.clear(block * BLOCK_BITS);
        }
        assertTrue(SparseBitSet.packedContains(self.toPacked(), other));
        SparseBitSet stored = self.copy();
        stored.pack();
        assertTrue(SparseBitSet.packedContains(stored.packedSnapshot(), other));
        other.cardinality();
        assertTrue(SparseBitSet.packedContains(self.toPacked(), other));
    }

    /** Eight words to a block: the bound of an unpacked set is its length. */
    @Test
    void fullBlocksCoverThemselves() {
        SparseBitSet set = new SparseBitSet();
        for (int bit = 0; bit < 20 * BLOCK_BITS; bit += 64) {
            set.set(bit);
        }
        set.cardinality();
        assertTrue(SparseBitSet.packedContains(set.toPacked(), set));
    }

    /** A walk would run past the cut words: only the length answers. */
    @Test
    void longerSetIsRejectedByItsLength() {
        SparseBitSet set = new SparseBitSet();
        for (int bit = 0; bit < 8 * 64; bit += 64) {
            set.set(bit);
        }
        set.cardinality();
        long[] words = set.toPacked();
        long[] cut = Arrays.copyOf(words, words.length - 1);
        assertFalse(SparseBitSet.packedContains(cut, set));
        SparseBitSet packed = set.copy();
        packed.pack();
        assertFalse(SparseBitSet.packedContains(cut, packed));
    }

    /** The headers are swapped, so a walk would not find the second one. */
    @Test
    void snapshotOfTheTestedSetNeedsNoWalk() throws ReflectiveOperationException {
        SparseBitSet set = twoBlocks(3, 5);
        long[] words = packedWords(set);
        swapHeaders(words);
        SparseBitSet.PackedSnapshot snapshot = set.packedSnapshot();
        assertNotNull(snapshot);
        assertTrue(SparseBitSet.packedContains(snapshot, set));
    }

    /** The first header is made the larger one, so a walk would find it. */
    @Test
    void setPastTheLastBlockOfTheSnapshotIsRejected() throws ReflectiveOperationException {
        SparseBitSet set = twoBlocks(3, 9);
        swapHeaders(packedWords(set));
        SparseBitSet.PackedSnapshot snapshot = set.packedSnapshot();
        assertNotNull(snapshot);
        SparseBitSet other = new SparseBitSet();
        other.set(9 * BLOCK_BITS);
        other.pack();
        assertFalse(SparseBitSet.packedContains(snapshot, other));
    }

    @Test
    void keyIsTheIdentityOfTheWords() {
        SparseBitSet set = twoBlocks(1, 2);
        Object key = set.packedKey();
        assertNotNull(key);
        SparseBitSet.PackedSnapshot snapshot = set.packedSnapshot();
        assertNotNull(snapshot);
        assertSame(key, snapshot.key());
        set.set(7);
        assertEquals(null, set.packedKey());
        set.pack();
        assertNotSame(key, set.packedKey());
        assertSame(key, snapshot.key());
        assertNotSame(key, twoBlocks(1, 2).packedKey());
    }

    private static SparseBitSet twoBlocks(int a, int b) {
        SparseBitSet set = new SparseBitSet();
        set.set(a * BLOCK_BITS);
        set.set(b * BLOCK_BITS);
        set.pack();
        return set;
    }

    private static long[] packedWords(SparseBitSet set) throws ReflectiveOperationException {
        Field field = SparseBitSet.class.getDeclaredField("packed");
        field.setAccessible(true);
        return (long[]) field.get(set);
    }

    private static void swapHeaders(long[] words) {
        long first = words[0];
        words[0] = words[1];
        words[1] = first;
    }

    /** Up to 200 blocks, dense or far apart, of one to eight words. */
    private static SparseBitSet randomSet(Random random) {
        SparseBitSet set = new SparseBitSet();
        int blocks = new int[]{0, 1, 5, 17, 40, 200}[random.nextInt(6)];
        int gap = new int[]{1, 3, 400}[random.nextInt(3)];
        int wordsOfBlock = 1 + random.nextInt(8);
        int block = -1;
        for (int i = 0; i < blocks; ++i) {
            block += 1 + random.nextInt(gap);
            for (int w = 0; w < wordsOfBlock; ++w) {
                int word = random.nextInt(8);
                for (int b = 0; b < 3; ++b) {
                    set.set(block * BLOCK_BITS + word * 64 + random.nextInt(64));
                }
            }
        }
        return set;
    }

    /** Another set, or the same one, part of its bits or blocks, with a bit more or not. */
    private static SparseBitSet testedSet(SparseBitSet self, Random random) {
        int kind = random.nextInt(5);
        if (kind == 0) {
            return randomSet(random);
        }
        SparseBitSet tested = new SparseBitSet();
        int every = 1 + random.nextInt(30);
        int last = 0;
        for (int bit = self.nextSetBit(0); bit >= 0; bit = self.nextSetBit(bit + 1)) {
            if (kind == 1 || (kind == 2 ? random.nextBoolean() : bit / BLOCK_BITS % every == 0)) {
                tested.set(bit);
                last = bit;
            }
        }
        switch (random.nextInt(5)) {
            case 0 -> tested.set(last / 64 * 64 + random.nextInt(64));
            case 1 -> tested.set(last / BLOCK_BITS * BLOCK_BITS + random.nextInt(BLOCK_BITS));
            case 2 -> tested.set(last + BLOCK_BITS * (1 + random.nextInt(3)));
            default -> {
                // no bit more
            }
        }
        return tested;
    }
}
