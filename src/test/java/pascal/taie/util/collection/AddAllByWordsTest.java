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
import pascal.taie.util.Indexer;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link HybridBitSet#addAllByWords} against {@link HybridBitSet#addAll} on
 * random sets: result, form, elements in order, state and later changes.
 */
class AddAllByWordsTest {

    /** Counts the lookups of indexes, which the word path does not make. */
    private static final class CountingIndexer implements Indexer<Integer> {

        private final int shift;

        private long lookups;

        private CountingIndexer(int shift) {
            this.shift = shift;
        }

        @Override
        public int getIndex(Integer o) {
            ++lookups;
            return o + shift;
        }

        @Override
        public Integer getObject(int index) {
            return index - shift;
        }
    }

    private static HybridBitSet<Integer> random(Random random, Indexer<Integer> indexer,
                                                boolean sparse, int size, int bound) {
        HybridBitSet<Integer> set = new HybridBitSet<>(indexer, sparse);
        for (int i = 0; i < size; ++i) {
            set.add(random.nextInt(bound));
        }
        return set;
    }

    private static void assertSame(HybridBitSet<Integer> expected, HybridBitSet<Integer> actual,
                                   String at) {
        assertTrue(actual.sameSequence(expected), at);
        assertEquals(expected.size(), actual.size(), at);
        assertEquals(expected.sequenceHash(), actual.sequenceHash(), at);
        assertEquals(List.copyOf(expected), List.copyOf(actual), at);
    }

    @Test
    void randomSetsGiveTheResultOfAddAll() {
        Random random = new Random(5);
        CountingIndexer own = new CountingIndexer(0);
        // the same bits for the same elements, another context
        CountingIndexer equal = new CountingIndexer(0);
        int byWords = 0;
        int[] bounds = {10, 700, 70_000, 3_000_000};
        for (int round = 0; round < 20_000; ++round) {
            String at = "round " + round;
            int bound = bounds[random.nextInt(bounds.length)];
            Indexer<Integer> otherIndexer = random.nextInt(8) == 0 ? equal : own;
            boolean sparse = random.nextInt(8) != 0;
            boolean otherSparse = random.nextInt(8) != 0;
            HybridBitSet<Integer> a = random(random, own, sparse, random.nextInt(12), bound);
            HybridBitSet<Integer> c = random(random, otherIndexer, otherSparse,
                    random.nextInt(5) == 0 ? random.nextInt(9) : 9 + random.nextInt(60), bound);
            if (random.nextInt(4) == 0 && otherIndexer == own && sparse == otherSparse) {
                c.addAll(a);
            }
            if (random.nextInt(6) == 0) {
                // a large set of few elements, or of none
                int keep = random.nextInt(3);
                for (Integer e : List.copyOf(c)) {
                    if (c.size() > keep) {
                        c.remove(e);
                    }
                }
            }
            if (random.nextInt(3) == 0) {
                c.packLarge();
            }
            boolean packed = c.isPackedLarge();
            List<Integer> before = List.copyOf(c);
            HybridBitSet<Integer> expected = a.copy();
            boolean wasLarge = a.isLarge();
            boolean differentContext = otherIndexer != own;
            if (differentContext && c.isLarge() && (wasLarge || !sparse || !otherSparse)) {
                // addAll of large sets asserts one context
                continue;
            }
            boolean change = expected.addAll(c);
            own.lookups = 0;
            int aSize = a.size();
            boolean turns = a.addAllTurnsLarge(c);
            assertEquals(change, a.addAllByWords(c), at);
            if (turns && c.isLarge() && !differentContext && sparse && otherSparse) {
                ++byWords;
                // only the old elements are looked up (asserts look up again)
                assertTrue(own.lookups <= 3L * aSize, at + " lookups " + own.lookups);
            }
            assertSame(expected, a, at);
            assertEquals(before, List.copyOf(c), at);
            assertEquals(packed, c.isPackedLarge(), at);
            // nothing is shared: later changes of either leave the other
            List<Integer> now = List.copyOf(a);
            for (int i = 0; i < 4 && !c.isEmpty(); ++i) {
                c.remove(c.iterator().next());
                c.add(random.nextInt(bound));
            }
            assertEquals(now, List.copyOf(a), at);
            List<Integer> other = List.copyOf(c);
            for (int i = 0; i < 4; ++i) {
                int e = random.nextInt(bound);
                assertEquals(expected.add(e), a.add(e), at);
                int r = random.nextInt(bound);
                assertEquals(expected.remove(r), a.remove(r), at);
            }
            assertSame(expected, a, at);
            assertEquals(other, List.copyOf(c), at);
        }
        assertTrue(byWords > 5_000, "by words: " + byWords);
    }

    /** Bits of another indexer must be looked up by this set's indexer. */
    @Test
    void setsOfAnotherIndexerAreAddedByElement() {
        CountingIndexer own = new CountingIndexer(0);
        CountingIndexer shifted = new CountingIndexer(64);
        HybridBitSet<Integer> a = new HybridBitSet<>(own, true);
        a.add(1);
        HybridBitSet<Integer> c = new HybridBitSet<>(shifted, true);
        List<Integer> elements = new ArrayList<>(List.of(1));
        for (int i = 0; i < 20; ++i) {
            c.add(100 + i);
            elements.add(100 + i);
        }
        assertTrue(c.isLarge());
        assertTrue(a.addAllByWords(c));
        assertEquals(elements, List.copyOf(a));
    }

    /** The blocks of the two sets are distinct arrays, packed source or not. */
    @Test
    void blocksAreNotShared() throws ReflectiveOperationException {
        CountingIndexer own = new CountingIndexer(0);
        for (boolean pack : new boolean[]{false, true}) {
            HybridBitSet<Integer> c = new HybridBitSet<>(own, true);
            for (int i = 0; i < 4_000; i += 7) {
                c.add(i);
            }
            if (pack) {
                c.packLarge();
            }
            HybridBitSet<Integer> a = new HybridBitSet<>(own, true);
            a.add(3);
            a.add(700);
            assertFalse(a.isLarge());
            assertTrue(a.addAllByWords(c));
            assertTrue(a.isLarge());
            assertFalse(a.isPackedLarge());
            assertNotSame(c.set, a.set);
            Field table = SparseBitSet.class.getDeclaredField("table");
            table.setAccessible(true);
            long[][][] ours = (long[][][]) table.get(((GenericBitSet<?>) a.set).bitSet);
            long[][][] theirs = (long[][][]) table.get(((GenericBitSet<?>) c.set).bitSet);
            for (int w1 = 0; !pack && w1 < theirs.length; ++w1) {
                if (theirs[w1] == null) {
                    continue;
                }
                assertNotSame(theirs[w1], ours[w1]);
                for (int w2 = 0; w2 < theirs[w1].length; ++w2) {
                    if (theirs[w1][w2] != null) {
                        assertNotSame(theirs[w1][w2], ours[w1][w2]);
                    }
                }
            }
        }
    }
}
