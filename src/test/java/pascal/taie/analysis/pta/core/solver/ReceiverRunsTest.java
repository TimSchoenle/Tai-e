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
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link ReceiverRuns} leaves the work list that adding every receiver on its
 * own leaves: the same pointers in the same order, with deltas of the same
 * form, objects and iteration order.
 */
class ReceiverRunsTest {

    private static final int OBJECTS = 3_000;

    private final CSObj[] objects = TestElements.objects(OBJECTS);

    private final PointsToSetFactory factory =
            new PointsToSetFactory(TestElements.indexer(objects));

    private final Pointer[] pointers = IntStream.range(0, 5)
            .mapToObj(TestElements::pointer).toArray(Pointer[]::new);

    private PointsToSet randomSet(Random random, int max) {
        PointsToSet set = factory.make();
        int n = 1 + random.nextInt(max);
        int range = random.nextBoolean() ? 40 : OBJECTS;
        for (int i = 0; i < n; ++i) {
            set.addObject(objects[random.nextInt(range)]);
        }
        return set;
    }

    private List<String> polls(WorkList list) {
        List<String> polls = new ArrayList<>();
        while (!list.isEmpty()) {
            Pointer pointer = list.pollPointer();
            PointsToSet delta = list.takePolledDelta();
            StringBuilder text = new StringBuilder(pointer.toString())
                    .append(factory.isLarge(delta) ? " large" : " small");
            delta.forEach(o -> text.append(' ').append(o.getIndex()));
            polls.add(text.toString());
        }
        return polls;
    }

    @Test
    void randomBatchesLeaveTheSameWorkList() {
        long singles = 0;
        long sets = 0;
        int mixedSmall = 0;
        for (int seed = 0; seed < 6000; ++seed) {
            Random random = new Random(seed);
            boolean pack = seed % 3 != 0;
            WorkList each = new WorkList(factory, pack, true, 0);
            WorkList runs = new WorkList(factory, pack, true, 0);
            ReceiverRuns receiverRuns = new ReceiverRuns(factory, runs::addEntryObjects);
            for (int i = random.nextInt(4); i > 0; --i) {
                Pointer pointer = pointers[random.nextInt(pointers.length)];
                PointsToSet before = randomSet(random, 12);
                each.addEntry(pointer, before);
                runs.addEntry(pointer, before);
            }
            for (int batch = 0; batch < 3; ++batch) {
                PointsToSet receivers = randomSet(random, random.nextBoolean() ? 12 : 60);
                // how often the variable changes and a receiver adds nothing
                int change = new int[]{0, 5, 40}[random.nextInt(3)];
                int skip = new int[]{0, 10}[random.nextInt(2)];
                int[] variable = {random.nextInt(pointers.length)};
                receiverRuns.begin(receivers);
                for (CSObj receiver : receivers) {
                    receiverRuns.next();
                    if (random.nextInt(100) < skip) {
                        if (random.nextBoolean()) {
                            // a callback adds to any variable
                            receiverRuns.settle();
                            Pointer pointer = pointers[random.nextInt(pointers.length)];
                            PointsToSet other = randomSet(random, 10);
                            each.addEntry(pointer, other);
                            runs.addEntry(pointer, other);
                            ++mixedSmall;
                        }
                        continue;
                    }
                    if (random.nextInt(100) < change) {
                        variable[0] = random.nextInt(pointers.length);
                    }
                    each.addEntry(pointers[variable[0]], factory.make(receiver));
                    receiverRuns.add(pointers[variable[0]], receiver);
                }
                receiverRuns.end();
            }
            singles += each.mergedEntries();
            sets += runs.mergedEntries();
            assertEquals(polls(each), polls(runs), "seed " + seed);
        }
        assertTrue(mixedSmall > 1000, "callbacks " + mixedSmall);
        assertTrue(sets * 2 < singles, sets + " merges of sets, " + singles + " of objects");
    }

    /**
     * The receivers are the delta polled last, which earlier fan-outs passed
     * on to the variables: shared, packed or the base of an overlay.
     */
    @Test
    void thePolledDeltaAsReceiversLeavesTheSameWorkList() {
        boolean verified = WorkList.verifyMerges;
        WorkList.verifyMerges = true;
        try {
            for (int seed = 0; seed < 3000; ++seed) {
                boolean pack = seed % 3 != 0;
                boolean words = seed % 2 == 0;
                WorkList each = new WorkList(factory, pack, true, seed % 4, true, words, pack);
                WorkList runs = new WorkList(factory, pack, true, seed % 4, true, words, pack);
                ReceiverRuns receiverRuns = new ReceiverRuns(factory, runs::addEntryObjects);
                fillAndFanOut(each, new Random(seed), null);
                fillAndFanOut(runs, new Random(seed), receiverRuns);
                assertEquals(polls(each), polls(runs), "seed " + seed);
            }
        } finally {
            WorkList.verifyMerges = verified;
        }
    }

    private void fillAndFanOut(WorkList list, Random random, ReceiverRuns runs) {
        for (int round = 0; round < 4; ++round) {
            list.addEntry(pointers[0], randomSet(random, random.nextBoolean() ? 12 : 1500));
            for (int i = random.nextInt(4); i > 0; --i) {
                list.addEntry(pointers[1 + random.nextInt(4)], randomSet(random, 12));
            }
            list.pollPointer();
            PointsToSet delta = list.takePolledDelta();
            for (int i = random.nextInt(5); i > 0; --i) {
                list.addFanOutEntry(pointers[1 + random.nextInt(4)], delta);
            }
            list.endFanOut();
            for (int site = random.nextInt(3); site >= 0; --site) {
                Pointer target = pointers[1 + random.nextInt(4)];
                int last = random.nextBoolean() ? delta.size() : random.nextInt(delta.size() + 1);
                if (runs != null) {
                    runs.begin(delta);
                }
                int i = 0;
                for (CSObj receiver : delta) {
                    Pointer thisVar = i++ < last ? target : pointers[1];
                    if (runs != null) {
                        runs.next();
                        runs.add(thisVar, receiver);
                    } else {
                        list.addEntry(thisVar, factory.make(receiver));
                    }
                }
                if (runs != null) {
                    runs.end();
                }
            }
        }
    }

    /**
     * Two small sets whose sizes add up to a large one but whose union is
     * small stay a small set in insertion order.
     */
    @Test
    void overlappingSmallSetsStaySmall() {
        PointsToSet held = factory.make();
        PointsToSet added = factory.make();
        for (int i = 6; i > 0; --i) {
            held.addObject(objects[i]);
            added.addObject(objects[i + 1]);
        }
        WorkList list = new WorkList(factory, true, true, 0);
        list.addEntry(pointers[0], held);
        list.addEntryObjects(pointers[0], added);
        assertEquals(List.of(pointers[0] + " small 6 5 4 3 2 1 7"), polls(list));
    }

    /**
     * A receiver that nothing was added for, here one of the first, ends the
     * use of the receivers themselves: they must not all reach the variable.
     */
    @Test
    void aSkippedReceiverIsNotAdded() {
        for (int skipped = 0; skipped < 12; ++skipped) {
            PointsToSet receivers = factory.make();
            for (int i = 0; i < 12; ++i) {
                receivers.addObject(objects[i]);
            }
            WorkList list = new WorkList(factory, true, true, 0);
            ReceiverRuns runs = new ReceiverRuns(factory, list::addEntryObjects);
            runs.begin(receivers);
            StringBuilder expected = new StringBuilder(pointers[0] + " large");
            for (int i = 0; i < 12; ++i) {
                runs.next();
                if (i != skipped) {
                    runs.add(pointers[0], objects[i]);
                    expected.append(' ').append(i);
                }
            }
            runs.end();
            assertEquals(List.of(expected.toString()), polls(list), "skipped " + skipped);
        }
    }

    /**
     * In a solve the option makes the same receiver adds in fewer merges.
     */
    @Test
    void theOptionSavesMerges() {
        long off = adds("perf-receiver-runs:false");
        long on = adds("perf-receiver-runs:true");
        assertTrue(on * 4 < off, on + " adds with the option, " + off + " without");
    }

    private static long adds(String option) {
        System.setProperty(DefaultSolver.COUNTERS_PROPERTY, "true");
        try {
            Tests.testPTA(false, "blocks", "ManyReceivers", "cs:ci", "call-batching:batched",
                    option, "plugins:[" + CountersPlugin.class.getName() + "]");
        } finally {
            System.clearProperty(DefaultSolver.COUNTERS_PROPERTY);
        }
        return CountersPlugin.receiverAdds;
    }

    /** Reads the receiver adds of the solve at its end. */
    public static class CountersPlugin implements pascal.taie.analysis.pta.plugin.Plugin {

        static long receiverAdds;

        private DefaultSolver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = (DefaultSolver) solver;
        }

        @Override
        public void onFinish() {
            assertTrue(World.get() != null);
            receiverAdds = solver.addsFrom(DefaultSolver.ORIGIN_PROCESS_CALL);
        }
    }
}
