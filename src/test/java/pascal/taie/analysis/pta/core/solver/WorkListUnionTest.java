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

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Fan-outs in which a pointer gets several sets of the same fan-out, as one
 * with several transfers on its edge does: every pointer is polled with
 * exactly what was added to it, and no set added is changed.
 */
class WorkListUnionTest {

    private static final int OBJECTS = 6_000;

    private static final int POINTERS = 12;

    @ParameterizedTest
    @CsvSource({"true, 0", "true, 2", "false, 0", "false, 2"})
    void aPointerGetsTheUnionOfTheSetsOfOneFanOut(boolean packing, int coldWindow) {
        CSObj[] objs = TestElements.objects(OBJECTS);
        PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));
        int repeats = 0;
        for (int seed = 0; seed < 60; ++seed) {
            Random random = new Random(seed);
            WorkList workList = new WorkList(factory, packing, coldWindow);
            Pointer[] pointers = new Pointer[POINTERS];
            BitSet[] model = new BitSet[POINTERS];
            for (int i = 0; i < POINTERS; ++i) {
                pointers[i] = TestElements.pointer(i);
                model[i] = new BitSet();
            }
            PointsToSet polled = null;
            for (int step = 0; step < 300; ++step) {
                String at = "seed " + seed + " step " + step;
                if (random.nextInt(3) == 0 && !workList.isEmpty()) {
                    workList.packColdDeltas();
                    Pointer p = workList.pollPointer();
                    polled = workList.takePolledDelta();
                    assertEquals(model[p.getIndex()], bits(objs, polled), at);
                    model[p.getIndex()].clear();
                }
                // a delta and what filters pass of it, as a fan-out gets them
                PointsToSet delta = polled != null && random.nextBoolean() ? polled
                        : set(factory, objs, random);
                List<PointsToSet> sets = new ArrayList<>(List.of(delta,
                        filtered(factory, delta, 2), filtered(factory, delta, 3)));
                List<BitSet> before = sets.stream().map(s -> bits(objs, s)).toList();
                for (int k = 0; k < 8; ++k) {
                    int p = random.nextInt(POINTERS);
                    int s = random.nextInt(sets.size());
                    repeats += model[p].isEmpty() ? 0 : 1;
                    workList.addFanOutEntry(pointers[p], sets.get(s));
                    model[p].or(before.get(s));
                }
                workList.endFanOut();
                assertEquals(before, sets.stream().map(s -> bits(objs, s)).toList(), at);
            }
            while (!workList.isEmpty()) {
                Pointer p = workList.pollPointer();
                assertEquals(model[p.getIndex()], bits(objs, workList.takePolledDelta()));
                model[p.getIndex()].clear();
            }
            for (BitSet left : model) {
                assertTrue(left.isEmpty());
            }
        }
        assertTrue(repeats > 0);
    }

    private static PointsToSet set(PointsToSetFactory factory, CSObj[] objs, Random random) {
        PointsToSet set = factory.make();
        int step = new int[]{1, 7, 64, 1500}[random.nextInt(4)];
        for (int o = random.nextInt(step + 1); o < OBJECTS; o += step) {
            set.addObject(objs[o]);
        }
        return set;
    }

    private static PointsToSet filtered(PointsToSetFactory factory, PointsToSet set, int mod) {
        PointsToSet passed = factory.make();
        for (CSObj obj : set) {
            if (obj.getIndex() % mod == 0) {
                passed.addObject(obj);
            }
        }
        // the filter that stops an empty result passes the set it got
        return passed.isEmpty() ? set : passed;
    }

    private static BitSet bits(CSObj[] objs, PointsToSet set) {
        BitSet bits = new BitSet(objs.length);
        set.forEach(o -> bits.set(o.getIndex()));
        return bits;
    }
}
