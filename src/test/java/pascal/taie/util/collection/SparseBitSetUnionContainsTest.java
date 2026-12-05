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

import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link SparseBitSet#packedContains} on the words that a chain of
 * {@link SparseBitSet#packedUnion} and {@link SparseBitSet#packedOrInPlace}
 * makes, as a pending delta of the work list gets them: the links that a
 * union leaves as they were, or rewrites from an insertion on, lead the
 * containment test to the answer of the word walk.
 */
class SparseBitSetUnionContainsTest {

    @Test
    void containsOnTheWordsOfUnions() {
        int contained = 0;
        int inPlace = 0;
        int unions = 0;
        for (int seed = 0; seed < 400; ++seed) {
            Random random = new Random(seed);
            SparseBitSet model = randomSet(random, 1 + random.nextInt(200));
            long[] words = model.toPacked();
            for (int step = 0; step < 24; ++step) {
                String at = "seed " + seed + " step " + step;
                SparseBitSet added = added(model, random);
                if (random.nextBoolean()) {
                    added.pack();
                }
                boolean expected =
                        ReferencePackedContains.toPackedContains(words, added.toPacked());
                assertEquals(expected, SparseBitSet.packedContains(words, added), at);
                assertEquals(expected, SparseBitSet.packedContains(words, bits(added)), at);
                long[] before = words.clone();
                long[] union = random.nextBoolean() ? SparseBitSet.packedUnion(words, added)
                        : SparseBitSet.packedUnion(words, bits(added));
                assertNotSame(words, union, at);
                assertArrayEquals(before, words, at);
                assertArrayEquals(OldPackedUnion.union(words, added.toPacked()), union, at);
                model.or(added);
                if (random.nextBoolean() && SparseBitSet.packedOrInPlace(words, added)) {
                    ++inPlace;
                } else {
                    words = union;
                    ++unions;
                }
                assertArrayEquals(model.toPacked(), words, at);
                assertArrayEquals(union, words, at);
                assertTrue(SparseBitSet.packedContains(words, added), at);
                assertTrue(SparseBitSet.packedContains(words, model), at);
                contained += expected ? 1 : 0;
            }
        }
        assertTrue(contained > 500, "contained: " + contained);
        assertTrue(inPlace > 500, "in place: " + inPlace);
        assertTrue(unions > 3000, "unions: " + unions);
    }

    private static SparseBitSet randomSet(Random random, int blocks) {
        SparseBitSet set = new SparseBitSet();
        int gap = new int[]{1, 3, 400}[random.nextInt(3)];
        int block = random.nextInt(50);
        for (int i = 0; i < blocks; ++i) {
            block += 1 + random.nextInt(gap);
            for (int n = 1 + random.nextInt(5); n > 0; --n) {
                set.set(block * 512 + random.nextInt(512));
            }
        }
        return set;
    }

    /** Bits of the set, bits of its words, or others. */
    private static SparseBitSet added(SparseBitSet model, Random random) {
        int kind = random.nextInt(4);
        if (kind == 0) {
            return randomSet(random, 1 + random.nextInt(8));
        }
        SparseBitSet added = new SparseBitSet();
        int every = 1 + random.nextInt(40);
        for (int bit = model.nextSetBit(0); bit >= 0; bit = model.nextSetBit(bit + 1)) {
            if (random.nextInt(every) == 0) {
                added.set(kind == 1 ? bit : bit / 64 * 64 + random.nextInt(64));
            }
        }
        if (kind == 3) {
            // one block or word more
            int bit = model.nextSetBit(0);
            added.set(Math.max(bit, 0) + random.nextInt(200_000));
        }
        return added;
    }

    private static int[] bits(SparseBitSet set) {
        int[] bits = new int[set.cardinality()];
        int n = 0;
        for (int bit = set.nextSetBit(0); bit >= 0; bit = set.nextSetBit(bit + 1)) {
            bits[n++] = bit;
        }
        return bits;
    }
}
