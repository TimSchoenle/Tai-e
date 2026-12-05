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

import org.junit.jupiter.api.Test;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.analysis.pta.pts.PointsToSetInterner;
import pascal.taie.util.Indexer;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * A {@link WorkList} with the option {@code word-merges} against one without
 * it: the same polls, objects in order and counters.
 */
class WordMergesTest {

    private static final int POINTERS = 12;

    /** Counts the lookups, which show whether a merge went by words. */
    private record Counting(Indexer<CSObj> indexer, long[] lookups) implements Indexer<CSObj> {

        @Override
        public int getIndex(CSObj o) {
            ++lookups[0];
            return indexer.getIndex(o);
        }

        @Override
        public CSObj getObject(int index) {
            return indexer.getObject(index);
        }
    }

    private final CSObj[] objs = TestElements.objects(20_000);

    private final long[] lookups = new long[1];

    private final PointsToSetFactory factory = new PointsToSetFactory(
            new Counting(TestElements.indexer(objs), lookups));

    private PointsToSet random(Random random, int size) {
        PointsToSet set = factory.make();
        int bound = random.nextBoolean() ? objs.length : 300;
        for (int i = 0; i < size; ++i) {
            set.addObject(objs[random.nextInt(bound)]);
        }
        return set;
    }

    private static List<CSObj> list(PointsToSet set) {
        List<CSObj> objects = new ArrayList<>();
        set.forEach(objects::add);
        return objects;
    }

    @Test
    void samePollsAndCounters() {
        Pointer[] pointers = new Pointer[POINTERS];
        for (int i = 0; i < POINTERS; ++i) {
            pointers[i] = TestElements.pointer(i);
        }
        for (int seed = 0; seed < 200; ++seed) {
            Random random = new Random(seed);
            boolean pack = seed % 2 == 0;
            int window = seed % 3;
            WorkList off = new WorkList(factory, pack, true, window, true);
            WorkList on = new WorkList(factory, pack, true, window, true, true);
            String at = "seed " + seed;
            for (int step = 0; step < 60; ++step) {
                PointsToSet set = random(random, random.nextBoolean()
                        ? 1 + random.nextInt(8) : 9 + random.nextInt(200));
                List<CSObj> before = list(set);
                boolean fanOut = random.nextBoolean();
                int n = 1 + random.nextInt(5);
                for (int i = 0; i < n; ++i) {
                    Pointer pointer = pointers[random.nextInt(POINTERS)];
                    if (fanOut) {
                        off.addFanOutEntry(pointer, set);
                        on.addFanOutEntry(pointer, set);
                    } else {
                        off.addEntry(pointer, set);
                        on.addEntry(pointer, set);
                    }
                }
                if (fanOut) {
                    off.endFanOut();
                    on.endFanOut();
                }
                assertEquals(before, list(set), at);
                if (random.nextInt(3) == 0) {
                    poll(off, on, at);
                }
                assertEquals(off.countersLine(), on.countersLine(), at);
            }
            while (!off.isEmpty()) {
                poll(off, on, at);
            }
            assertTrue(on.isEmpty());
        }
    }

    private static void poll(WorkList off, WorkList on, String at) {
        off.packColdDeltas();
        on.packColdDeltas();
        if (off.isEmpty()) {
            return;
        }
        assertSame(off.pollPointer(), on.pollPointer(), at);
        assertEquals(list(off.takePolledDelta()), list(on.takePolledDelta()), at);
    }

    private long lookupsOfOneMerge(boolean wordMerges) {
        PointsToSet small = factory.make();
        small.addObject(objs[5]);
        PointsToSet large = factory.make();
        for (int i = 0; i < 10_000; ++i) {
            large.addObject(objs[i]);
        }
        WorkList list = new WorkList(factory, true, false, 0, true, wordMerges);
        Pointer pointer = TestElements.pointer(0);
        list.addEntry(pointer, small);
        lookups[0] = 0;
        list.addEntry(pointer, large);
        long made = lookups[0];
        assertSame(pointer, list.pollPointer());
        assertEquals(list(large), list(list.takePolledDelta()));
        assertTrue(list.isEmpty(), "the second entry was merged");
        return made;
    }

    /** The option is what switches the path. */
    @Test
    void onlyTheOptionMergesByWords() {
        assertTrue(lookupsOfOneMerge(false) >= 10_000);
        assertTrue(lookupsOfOneMerge(true) < 100);
    }

    /** A set of another factory, and a shared set, which refuses the change. */
    @Test
    void theFactoryTakesEachCase() {
        PointsToSet small = factory.make();
        PointsToSet large = factory.make();
        for (int i = 0; i < 50; ++i) {
            large.addObject(objs[i]);
        }
        assertTrue(factory.addAllByWords(small, large));
        assertEquals(list(large), list(small));
        PointsToSet other = new PointsToSetFactory(TestElements.indexer(objs)).make();
        assertTrue(factory.addAllByWords(other, large));
        assertEquals(list(large), list(other));
        PointsToSet shared = new PointsToSetInterner(factory).holdEmpty();
        assertTrue(shared.isShared());
        assertThrows(IllegalStateException.class, () -> factory.addAllByWords(shared, large));
        assertTrue(shared.isEmpty());
    }
}
