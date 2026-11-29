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

package pascal.taie.analysis.pta.core.cs.element;

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.Iterator;
import java.util.List;
import java.util.Random;
import java.util.Spliterator;
import java.util.function.Consumer;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link EdgeList} answers every reader as the {@link ArrayList} it stands
 * in for does, fail-fast behaviour included, and grows by an eighth.
 */
class EdgeListTest {

    @Test
    void holdsTheElementsInOrderAtEverySize() {
        EdgeList list = new EdgeList();
        List<Object> model = new ArrayList<>(4);
        for (int n = 0; n <= 3000; ++n) {
            assertEquals(model.size(), list.size());
            if (n < 100 || n % 251 == 0) {
                List<Object> iterated = new ArrayList<>();
                list.iterator().forEachRemaining(iterated::add);
                assertEquals(model, iterated);
                List<Object> each = new ArrayList<>();
                list.forEach(each::add);
                assertEquals(model, each);
                List<Object> split = new ArrayList<>();
                list.spliterator().forEachRemaining(split::add);
                assertEquals(model, split);
            }
            int last = list.size();
            assertEquals(thrown(() -> model.get(last)), thrown(() -> list.get(last)));
            assertEquals(thrown(() -> model.get(-1)), thrown(() -> list.get(-1)));
            Object e = new Object();
            list.add(e);
            model.add(e);
            assertSame(e, list.get(n));
        }
        for (int i = 0; i < model.size(); ++i) {
            assertSame(model.get(i), list.get(i));
        }
    }

    /**
     * The capacity is 4, then always a multiple of 4 and at most an eighth
     * plus one unit above what the last one was.
     */
    @Test
    void growsByAnEighth() {
        EdgeList list = new EdgeList();
        assertEquals(4, list.capacity());
        int capacity = 4;
        int growths = 0;
        for (int n = 1; n <= 200_000; ++n) {
            list.add("e");
            if (list.capacity() != capacity) {
                assertEquals(capacity + 1, n, "grows only when full");
                int step = list.capacity() - capacity;
                assertEquals(0, step % 4);
                assertTrue(step >= capacity / 8 && step < capacity / 8 + 5,
                        capacity + " to " + list.capacity());
                capacity = list.capacity();
                ++growths;
            }
        }
        assertTrue(growths > 50 && growths < 120, growths + " growths");
    }

    @Test
    void iteratorFailsWhereThatOfAnArrayListDoes() {
        for (int n = 0; n <= 12; ++n) {
            for (int readsBefore = 0; readsBefore <= n; ++readsBefore) {
                EdgeList list = list(n);
                List<Object> model = model(n);
                Iterator<Object> it = list.iterator();
                Iterator<Object> expected = model.iterator();
                for (int i = 0; i < readsBefore; ++i) {
                    assertEquals(expected.next(), it.next());
                }
                list.add("late");
                model.add("late");
                assertEquals(expected.hasNext(), it.hasNext());
                assertEquals(thrown(expected::next), thrown(it::next));
                assertEquals(thrown(expected::remove) != null, thrown(it::remove) != null);
            }
            Iterator<Object> it = list(n).iterator();
            Iterator<Object> expected = model(n).iterator();
            for (int i = 0; i <= n; ++i) {
                assertEquals(expected.hasNext(), it.hasNext());
                assertEquals(thrown(expected::next), thrown(it::next));
            }
        }
    }

    @Test
    void forEachFailsWhereThatOfAnArrayListDoes() {
        for (int n = 1; n <= 12; ++n) {
            for (int at = 0; at < n; ++at) {
                EdgeList list = list(n);
                List<Object> model = model(n);
                assertEquals(
                        traceOf(model::forEach, at, () -> model.add("late")),
                        traceOf(list::forEach, at, () -> list.add("late")));
            }
        }
    }

    /**
     * Random sequences of splits, advances, size queries, bulk reads and
     * adds over spliterators of the list and of an {@link ArrayList}: the
     * same answers, elements and exceptions.
     */
    @Test
    void spliteratorsAnswerAsThoseOfAnArrayList() {
        for (int seed = 0; seed < 4000; ++seed) {
            Random random = new Random(seed);
            int n = random.nextInt(40);
            EdgeList list = list(n);
            List<Object> model = model(n);
            List<Spliterator<Object>> expected = new ArrayList<>();
            List<Spliterator<Object>> actual = new ArrayList<>();
            expected.add(model.spliterator());
            actual.add(list.spliterator());
            for (int step = 0; step < 30; ++step) {
                int at = random.nextInt(expected.size());
                Spliterator<Object> e = expected.get(at);
                Spliterator<Object> a = actual.get(at);
                assertEquals(e.characteristics(), a.characteristics());
                int op = random.nextInt(100);
                if (op < 35) {
                    Spliterator<Object> ePrefix = e.trySplit();
                    Spliterator<Object> aPrefix = a.trySplit();
                    assertEquals(ePrefix == null, aPrefix == null);
                    if (ePrefix != null) {
                        expected.add(ePrefix);
                        actual.add(aPrefix);
                    }
                } else if (op < 70) {
                    List<Object> es = new ArrayList<>();
                    List<Object> as = new ArrayList<>();
                    assertEquals(thrown(() -> es.add(e.tryAdvance(es::add))),
                            thrown(() -> as.add(a.tryAdvance(as::add))));
                    assertEquals(es, as);
                } else if (op < 80) {
                    List<Object> es = new ArrayList<>();
                    List<Object> as = new ArrayList<>();
                    assertEquals(thrown(() -> e.forEachRemaining(es::add)),
                            thrown(() -> a.forEachRemaining(as::add)));
                    assertEquals(es, as);
                } else if (op < 85) {
                    list.add("late" + step);
                    model.add("late" + step);
                } else {
                    assertEquals(e.estimateSize(), a.estimateSize());
                    assertEquals(e.getExactSizeIfKnown(), a.getExactSizeIfKnown());
                }
            }
        }
    }

    @Test
    void spliteratorReadsFailOnAnAddOfTheirOwnAction() {
        for (int n = 1; n <= 12; ++n) {
            for (int at = 0; at < n; ++at) {
                EdgeList list = list(n);
                List<Object> model = model(n);
                assertEquals(
                        traceOf(model.spliterator()::forEachRemaining, at, () -> model.add("late")),
                        traceOf(list.spliterator()::forEachRemaining, at, () -> list.add("late")));
            }
            EdgeList list = list(n);
            List<Object> model = model(n);
            assertEquals(
                    traceOf(a -> model.spliterator().tryAdvance(a), 0, () -> model.add("late")),
                    traceOf(a -> list.spliterator().tryAdvance(a), 0, () -> list.add("late")));
        }
    }

    /**
     * @return the elements {@code read} gives and the exception it ends
     * with, when {@code add} runs at the element {@code at}.
     */
    private static List<Object> traceOf(Consumer<Consumer<Object>> read, int at, Runnable add) {
        List<Object> trace = new ArrayList<>();
        String end = thrown(() -> read.accept(e -> {
            trace.add(e);
            if (trace.size() == at + 1) {
                add.run();
            }
        }));
        trace.add("end " + end);
        return trace;
    }

    private static EdgeList list(int n) {
        EdgeList list = new EdgeList();
        for (int i = 0; i < n; ++i) {
            list.add("e" + i);
        }
        return list;
    }

    private static List<Object> model(int n) {
        List<Object> model = new ArrayList<>(4);
        for (int i = 0; i < n; ++i) {
            model.add("e" + i);
        }
        return model;
    }

    /**
     * @return class and message of what {@code action} throws, null if it
     * returns.
     */
    private static String thrown(Runnable action) {
        try {
            action.run();
            return null;
        } catch (RuntimeException e) {
            return e.getClass().getName() + ": " + e.getMessage();
        }
    }
}
