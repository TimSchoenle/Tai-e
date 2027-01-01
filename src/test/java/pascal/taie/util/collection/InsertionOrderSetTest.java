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
import java.util.ConcurrentModificationException;
import java.util.Iterator;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.NoSuchElementException;
import java.util.Random;
import java.util.Set;
import java.util.function.IntFunction;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link InsertionOrderSet} against a {@link LinkedHashSet} that gets the
 * same elements: every answer and the order of the elements must be equal.
 */
class InsertionOrderSetTest {

    /**
     * An element with few different hash codes, for long probe chains.
     */
    private record Colliding(int id) {

        @Override
        public int hashCode() {
            return id % 3;
        }
    }

    /**
     * An element whose hash code is large and negative for many ids.
     */
    private record Spread(int id) {

        @Override
        public int hashCode() {
            return id * 0x9E3779B9;
        }
    }

    private static <E> void compare(IntFunction<E> element, int range, int adds, long seed) {
        Random random = new Random(seed);
        Set<E> expected = new LinkedHashSet<>();
        Set<E> actual = new InsertionOrderSet<>();
        for (int i = 0; i < adds; ++i) {
            E e = element.apply(random.nextInt(range));
            assertEquals(expected.contains(e), actual.contains(e));
            assertEquals(expected.add(e), actual.add(e));
            assertTrue(actual.contains(e));
            assertEquals(expected.size(), actual.size());
            if (i < 100 || i % 97 == 0) {
                assertEquals(new ArrayList<>(expected), new ArrayList<>(actual));
            }
        }
        assertEquals(new ArrayList<>(expected), new ArrayList<>(actual));
        for (int id = 0; id < range; ++id) {
            E e = element.apply(id);
            assertEquals(expected.contains(e), actual.contains(e));
        }
    }

    @Test
    void behavesAsALinkedHashSet() {
        for (long seed = 0; seed < 20; ++seed) {
            compare(Colliding::new, 12, 40, seed);
            compare(Colliding::new, 300, 600, seed);
            compare(Spread::new, 20, 60, seed);
            compare(Spread::new, 5000, 8000, seed);
        }
    }

    @Test
    void keepsTheOrderOverEveryChangeOfItsForm() {
        InsertionOrderSet<Integer> set = new InsertionOrderSet<>();
        List<Integer> given = new ArrayList<>();
        for (int i = 0; i < 1000; ++i) {
            int e = 100_000 - 7 * i;
            assertTrue(set.add(e));
            assertFalse(set.add(e));
            given.add(e);
            assertEquals(given, new ArrayList<>(set));
        }
    }

    @Test
    void refusesNullAndAnAddWhileItIsRead() {
        InsertionOrderSet<String> set = new InsertionOrderSet<>();
        assertThrows(NullPointerException.class, () -> set.add(null));
        assertFalse(set.contains(null));
        assertThrows(NoSuchElementException.class, () -> set.iterator().next());
        set.add("a");
        Iterator<String> open = set.iterator();
        set.add("b");
        assertThrows(ConcurrentModificationException.class, open::next);
        Iterator<String> second = set.iterator();
        set.add("b");
        assertEquals("a", second.next());
        assertEquals("b", second.next());
        assertFalse(second.hasNext());
    }
}
