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
import pascal.taie.util.AnalysisException;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link WorkList#addEntryAgain} leaves the same work list as
 * {@link WorkList#addEntry}: the same polls, orders, forms, cold packs and
 * counters (but the index computations it saves).
 */
class WorkListAgainTest {

    private static final int OBJECTS = 40_000;

    private final CSObj[] objects = TestElements.objects(OBJECTS);

    private final PointsToSetFactory factory =
            new PointsToSetFactory(TestElements.indexer(objects));

    private final Pointer[] pointers = IntStream.range(0, 6)
            .mapToObj(TestElements::pointer).toArray(Pointer[]::new);

    /** An addition of the running callback. */
    private record Step(Pointer pointer, PointsToSet set) {
    }

    private PointsToSet randomSet(Random random) {
        PointsToSet set = factory.make();
        int kind = random.nextInt(10);
        // up to eight objects stay small; the wide ones have 512 words and more
        int n = kind < 6 ? random.nextInt(7) : kind < 9 ? 9 + random.nextInt(20) : 1200;
        for (int i = 0; i < n; ++i) {
            set.addObject(objects[kind == 9 ? i * 33 : random.nextInt(64)]);
        }
        return set;
    }

    private String order(PointsToSet set) {
        StringBuilder text = new StringBuilder(factory.isLarge(set) ? "large" : "small");
        set.forEach(o -> text.append(' ').append(o.getIndex()));
        return text.toString();
    }

    private static String counters(WorkList list) {
        return list.countersLine().replaceAll(" index_computations=\\d+", "");
    }

    @Test
    void randomSequencesLeaveTheSameWorkList() {
        long spared = 0;
        long compared = 0;
        for (int seed = 0; seed < 4000; ++seed) {
            Random random = new Random(seed);
            boolean pack = seed % 4 != 0;
            int window = new int[]{0, 1, 2, 5}[seed % 16 / 4];
            WorkList old = new WorkList(factory, pack, true, window);
            WorkList now = new WorkList(factory, pack, true, window);
            List<Step> callback = new ArrayList<>();
            for (int i = 0; i < 60; ++i) {
                int op = random.nextInt(6);
                if (op < 3) {
                    Step step = new Step(pointers[random.nextInt(pointers.length)],
                            randomSet(random));
                    old.addEntry(step.pointer(), step.set());
                    now.addEntry(step.pointer(), step.set());
                    callback.add(step);
                } else if (op < 5 && !callback.isEmpty()) {
                    Step step = callback.get(random.nextInt(callback.size()));
                    old.addEntry(step.pointer(), step.set());
                    if (now.addEntryAgain(step.pointer(), step.set())) {
                        ++spared;
                    } else {
                        ++compared;
                    }
                } else if (op == 5) {
                    // the solver polls again: the callback has ended
                    callback.clear();
                    poll(old, now, random, seed);
                }
                assertEquals(counters(old), counters(now), "seed " + seed + " step " + i);
            }
            while (!old.isEmpty()) {
                poll(old, now, random, seed);
            }
            assertTrue(now.isEmpty());
            assertEquals(counters(old), counters(now), "seed " + seed);
        }
        assertTrue(spared > 1000, "spared " + spared);
        assertTrue(compared > 1000, "compared " + compared);
    }

    /**
     * Polls both lists; sometimes the delta fans out, so that slots are
     * shared and hold overlays when the next callback adds.
     */
    private void poll(WorkList old, WorkList now, Random random, int seed) {
        old.packColdDeltas();
        now.packColdDeltas();
        assertEquals(counters(old), counters(now), "seed " + seed);
        assertEquals(old.isEmpty(), now.isEmpty(), "seed " + seed);
        if (old.isEmpty()) {
            return;
        }
        assertEquals(old.pollPointer(), now.pollPointer(), "seed " + seed);
        PointsToSet oldDelta = old.takePolledDelta();
        PointsToSet nowDelta = now.takePolledDelta();
        assertEquals(order(oldDelta), order(nowDelta), "seed " + seed);
        if (random.nextInt(4) == 0) {
            for (int k = random.nextInt(4); k > 0; --k) {
                Pointer target = pointers[random.nextInt(pointers.length)];
                old.addFanOutEntry(target, oldDelta);
                now.addFanOutEntry(target, nowDelta);
            }
        }
        old.endFanOut();
        now.endFanOut();
    }

    private PointsToSet set(int from, int to) {
        PointsToSet set = factory.make();
        for (int i = from; i < to; ++i) {
            set.addObject(objects[i]);
        }
        return set;
    }

    @Test
    void aSmallPendingSetTakesTheSetAgain() {
        WorkList list = new WorkList(factory, true, true, 0);
        PointsToSet five = set(0, 5);
        list.addEntry(pointers[0], five);
        // five and five exceed the small size: the set turns large as ever
        assertFalse(list.addEntryAgain(pointers[0], five));
        list.pollPointer();
        assertTrue(factory.isLarge(list.takePolledDelta()));
    }

    @Test
    void packedAndLargePendingSetsAreNotCompared() {
        WorkList list = new WorkList(factory, true, true, 1);
        PointsToSet large = set(0, 50);
        list.addEntry(pointers[0], large);
        assertTrue(list.addEntryAgain(pointers[0], large), "packed");
        PointsToSet small = set(0, 5);
        list.addEntry(pointers[1], small);
        list.addEntry(pointers[1], large);
        assertTrue(list.addEntryAgain(pointers[1], small), "large");
        assertEquals(0, list.indexComputations());
    }

    /**
     * In the verify mode a set that the pending delta, small, large or
     * packed, does not hold fails, and so does a pointer not pending.
     */
    @Test
    void theVerifyModeFailsASetNotHeld() {
        System.setProperty("spd.lambda.verify", "true");
        try {
            for (boolean pack : new boolean[]{false, true}) {
                for (int held : new int[]{3, 50}) {
                    WorkList list = new WorkList(factory, pack, true, 0);
                    list.addEntry(pointers[0], set(0, held));
                    list.addEntryAgain(pointers[0], set(0, held));
                    for (PointsToSet other : List.of(set(2, 60), set(60, 62))) {
                        assertThrows(AnalysisException.class,
                                () -> list.addEntryAgain(pointers[0], other));
                    }
                    assertThrows(AnalysisException.class,
                            () -> list.addEntryAgain(pointers[1], set(0, 1)));
                }
            }
        } finally {
            System.clearProperty("spd.lambda.verify");
        }
    }

    @Test
    void aPointerNotPendingIsAdded() {
        WorkList list = new WorkList(factory, true, true, 0);
        assertFalse(list.addEntryAgain(pointers[0], set(0, 50)));
        assertEquals(pointers[0], list.pollPointer());
        assertEquals(50, list.takePolledDelta().size());
    }
}
