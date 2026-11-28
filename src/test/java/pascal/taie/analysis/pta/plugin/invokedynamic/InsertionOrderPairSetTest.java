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

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * A {@link HashOrderPairSet} that {@link HashOrderPairSet#keepsInsertionOrder
 * keeps insertion order} against a {@link LinkedHashSet} of pairs fed the same
 * adds: every add and lookup returns the same, and the set iterates in
 * insertion order whatever the hash codes, past the small size, the resizes
 * and a bucket that would become a tree bin (which never replays).
 */
class InsertionOrderPairSetTest {

    @Test
    void randomHashesWithDuplicatesKeepInsertionOrder() {
        Random random = new Random(20261128L);
        for (int round = 0; round < 50; ++round) {
            Differential d = new Differential();
            int[] hashes = random.ints(60).toArray();
            int count = 1 + random.nextInt(400);
            for (int i = 0; i < count; ++i) {
                int a = random.nextInt(8);
                int b = random.nextInt(60);
                d.add(new Key(a, hashes[a]), new Key(b, hashes[b]));
            }
            d.checkOrder();
        }
    }

    /**
     * The adds of {@code HashOrderPairSetTest#crowdedBucketResizesThenReplays}:
     * the crowded bucket of a table of 64 stays a chain, in insertion order.
     */
    @Test
    void crowdedBucketKeepsInsertionOrderWithoutReplay() {
        Differential d = new Differential();
        Key first = new Key(0, 0);
        for (int i = 1; i <= 40; ++i) {
            // spread hash with zero low bits: bucket 0 of every table up to 256
            d.add(first, new Key(i, i << 24));
        }
        for (int i = 41; i <= 300; ++i) {
            d.add(first, new Key(i, i * 0x9E3779B9));
        }
        assertNull(d.set.replayForTest(), "an insertion-ordered set replayed");
        d.checkOrder();
    }

    /**
     * Pairs with one hash code all share one bucket; the order is still the
     * insertion order, and every pair is found.
     */
    @Test
    void equalHashesKeepInsertionOrder() {
        Differential d = new Differential();
        for (int i = 300; i > 0; --i) {
            d.add(new Key(i % 7, 0), new Key(i, 0));
        }
        for (int i = 1; i <= 300; ++i) {
            d.add(new Key(i % 7, 0), new Key(i, 0));
        }
        assertNull(d.set.replayForTest(), "an insertion-ordered set replayed");
        d.checkOrder();
    }

    /**
     * The same pairs added in another order, with other hash codes, iterate
     * in their own insertion order: the order reads no hash code.
     */
    @Test
    void orderDoesNotFollowHashCodes() {
        TestSet low = new TestSet();
        TestSet high = new TestSet();
        List<Object> expected = new ArrayList<>();
        for (int i = 0; i < 100; ++i) {
            low.add(new Key(i, i), new Key(-i, i));
            high.add(new Key(i, -i * 0x9E3779B9), new Key(-i, i << 20));
            expected.add(new Key(i, 0));
            expected.add(new Key(-i, 0));
        }
        assertEquals(expected, order(low));
        assertEquals(expected, order(high));
    }

    @Test
    void instanceInvoInfosKeepInsertionOrderOnlyWhenOrdered() {
        assertFalse(new InstanceInvoInfos().keepsInsertionOrder());
        assertTrue(new InstanceInvoInfos.InsertionOrdered().keepsInsertionOrder());
    }

    private static List<Object> order(TestSet set) {
        List<Object> order = new ArrayList<>();
        set.forEach((a, b) -> {
            order.add(a);
            order.add(b);
        });
        return order;
    }

    /**
     * A component of a pair, equal by id, with a given hash code.
     */
    private record Key(int id, int hash) {

        @Override
        public boolean equals(Object o) {
            return o instanceof Key that && id == that.id;
        }

        @Override
        public int hashCode() {
            return hash;
        }
    }

    private record Ref(Key a, Key b) {
    }

    private static final class TestSet extends HashOrderPairSet<Key, Key> {

        @Override
        protected int hash(Key a, Key b) {
            return 31 * a.hashCode() + b.hashCode();
        }

        @Override
        protected boolean keepsInsertionOrder() {
            return true;
        }

        Object replayForTest() {
            try {
                var field = HashOrderPairSet.class.getDeclaredField("replay");
                field.setAccessible(true);
                return field.get(this);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }
    }

    /**
     * Applies each add to both sets and compares them.
     */
    private static final class Differential {

        private final TestSet set = new TestSet();

        private final Set<Ref> reference = new LinkedHashSet<>();

        void add(Key a, Key b) {
            assertEquals(reference.contains(new Ref(a, b)), set.contains(a, b),
                    "contains of " + a + ", " + b);
            assertEquals(reference.add(new Ref(a, b)), set.add(a, b),
                    "add of " + a + ", " + b);
            assertEquals(reference.size(), set.size());
            if (reference.size() < 128 || reference.size() % 31 == 0) {
                checkOrder();
            }
        }

        void checkOrder() {
            List<Object> expected = new ArrayList<>();
            reference.forEach(ref -> {
                expected.add(ref.a());
                expected.add(ref.b());
            });
            assertEquals(expected, order(set), "order after " + reference.size());
        }
    }
}
