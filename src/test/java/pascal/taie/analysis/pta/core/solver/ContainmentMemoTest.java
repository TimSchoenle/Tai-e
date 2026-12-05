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
import pascal.taie.analysis.pta.pts.DelegatePointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.util.collection.HybridBitSet;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The kept answers of the containment tests of {@link WorkList}, and the
 * merges that they answer: each gives the same delta and counters as the
 * test on the words.
 */
class ContainmentMemoTest {

    private static final int OBJECTS = 2_000;

    private final CSObj[] objs = TestElements.objects(OBJECTS);

    private final PointsToSetFactory factory =
            new PointsToSetFactory(TestElements.indexer(objs));

    private final Pointer[] pointers = new Pointer[12];

    @Test
    void answersByIdentityAndReplacesTheOldestPair() {
        WorkList memo = new WorkList(factory, true);
        Object tested = new Object();
        Object[] packed = new Object[WorkList.CONTAINMENTS + 1];
        for (int i = 0; i < packed.length; ++i) {
            packed[i] = new Object();
            assertEquals(-1, memo.findContainment(packed[i], tested));
            memo.putContainment(packed[i], tested, i % 2 == 0);
        }
        assertEquals(-1, memo.findContainment(packed[0], tested));
        for (int i = 1; i < packed.length; ++i) {
            assertEquals(i % 2 == 0,
                    memo.containmentHeldAt(memo.findContainment(packed[i], tested)));
            assertEquals(-1, memo.findContainment(packed[i], packed[i]));
        }
        memo.forgetContainments(packed[3]);
        assertEquals(-1, memo.findContainment(packed[3], tested));
        assertTrue(memo.findContainment(packed[4], tested) >= 0);
        memo.dropContainments();
        for (Object key : packed) {
            assertEquals(-1, memo.findContainment(key, tested));
        }
    }

    /** One set meets the words that several pointers share: one walk. */
    @Test
    void fanOutOverSharedWordsTestsThemOnce() {
        WorkList workList = new WorkList(factory, true, true);
        share(workList, set(0, 1), 4);
        PointsToSet held = set(0, 2);
        PointsToSet more = set(1, 1);
        for (int p = 0; p < 4; ++p) {
            workList.addFanOutEntry(pointer(p), held);
        }
        assertEquals(3, workList.containmentHits());
        assertEquals(4, workList.packedUnchangedMerges());
        workList.endFanOut();
        workList.addFanOutEntry(pointer(0), held);
        assertEquals(3, workList.containmentHits(), "dropped at the end of the fan-out");
        workList.endFanOut();
        more.addObject(objs[OBJECTS - 1]);
        PointsToSet missing = factory.make();
        for (int i = 0; i < 40; ++i) {
            missing.addObject(objs[i]);
        }
        workList.addFanOutEntry(pointer(10), missing);
        workList.addFanOutEntry(pointer(11), missing);
        workList.endFanOut();
        long hits = workList.containmentHits();
        // not held by the words the two share: both take a union
        workList.addFanOutEntry(pointer(10), more);
        workList.addFanOutEntry(pointer(11), more);
        assertEquals(hits + 1, workList.containmentHits());
        assertEquals(2, workList.packedUnionMerges());
        workList.endFanOut();
    }

    /** Words of one slot change in place: the answer for them is asked anew. */
    @Test
    void answerForWordsChangedInPlaceIsForgotten() {
        WorkList workList = new WorkList(factory, true, true);
        Pointer pointer = pointer(0);
        workList.addEntry(pointer, set(0, 2));
        PointsToSet odd = set(1, 2);
        workList.addFanOutEntry(pointer, odd);
        assertEquals(1, workList.packedInPlaceMerges());
        workList.addFanOutEntry(pointer, odd);
        assertEquals(0, workList.containmentHits());
        assertEquals(1, workList.packedInPlaceMerges(), "held now");
        assertEquals(1, workList.packedUnchangedMerges());
        workList.addFanOutEntry(pointer, odd);
        assertEquals(1, workList.containmentHits());
        assertEquals(2, workList.packedUnchangedMerges());
        workList.endFanOut();
    }

    @Test
    void forgetDropsEveryPairOfTheWords() {
        WorkList memo = new WorkList(factory, true);
        Object words = new Object();
        Object otherWords = new Object();
        Object[] tested = {new Object(), new Object(), new Object()};
        memo.putContainment(words, tested[0], true);
        memo.putContainment(otherWords, tested[1], true);
        memo.putContainment(words, tested[2], false);
        assertEquals(2, memo.forgetContainments(words));
        assertEquals(-1, memo.findContainment(words, tested[0]));
        assertEquals(-1, memo.findContainment(words, tested[2]));
        assertTrue(memo.findContainment(otherWords, tested[1]) >= 0);
        assertEquals(0, memo.forgetContainments(words));
    }

    /** Two answers for one slot's words: a change in place forgets both. */
    @Test
    void changeInPlaceForgetsEveryAnswerForTheWords() {
        WorkList workList = new WorkList(factory, true, true);
        Pointer pointer = pointer(0);
        workList.addEntry(pointer, set(0, 2));
        PointsToSet held = set(0, 4);
        PointsToSet odd = set(1, 2);
        workList.addFanOutEntry(pointer, held);
        workList.addFanOutEntry(pointer, odd);
        assertEquals(1, workList.packedInPlaceMerges());
        assertEquals(2, workList.containmentForgets());
        workList.addFanOutEntry(pointer, held);
        workList.addFanOutEntry(pointer, odd);
        assertEquals(0, workList.containmentHits());
        assertEquals(1, workList.packedInPlaceMerges());
        assertEquals(3, workList.packedUnchangedMerges());
        assertEquals("large_tests=4 containment_hits=0 containment_forgets=2",
                workList.containmentLine());
        workList.endFanOut();
    }

    /** A small set is not asked of the memo, but its change in place forgets too. */
    @Test
    void changeInPlaceByASmallSetForgets() {
        WorkList workList = new WorkList(factory, true, true);
        Pointer pointer = pointer(0);
        workList.addEntry(pointer, set(0, 2));
        PointsToSet held = set(0, 4);
        PointsToSet small = factory.make();
        small.addObject(objs[1]);
        workList.addFanOutEntry(pointer, held);
        workList.addFanOutEntry(pointer, held);
        assertEquals(1, workList.containmentHits());
        workList.addFanOutEntry(pointer, small);
        assertEquals(1, workList.packedInPlaceMerges());
        assertEquals(1, workList.containmentForgets());
        workList.addFanOutEntry(pointer, held);
        assertEquals(1, workList.containmentHits(), "asked anew");
        assertEquals("large_tests=3 containment_hits=1 containment_forgets=1",
                workList.containmentLine());
        workList.endFanOut();
    }

    /** What the solver calls at its end, as no poll may follow. */
    @Test
    void droppedAnswersAreAskedAnew() {
        WorkList workList = new WorkList(factory, true, true);
        Pointer pointer = pointer(0);
        workList.addEntry(pointer, set(0, 2));
        PointsToSet stored = set(0, 4);
        packStored(stored);
        workList.addEntry(pointer, stored);
        workList.dropContainments();
        workList.addEntry(pointer, stored);
        assertEquals(0, workList.containmentHits());
        workList.addEntry(pointer, stored);
        assertEquals(1, workList.containmentHits());
    }

    @Test
    void listWithoutTheMemoTestsEveryTime() {
        WorkList workList = new WorkList(factory, true, true, 0, false);
        Pointer pointer = pointer(0);
        workList.addEntry(pointer, set(0, 2));
        PointsToSet held = set(0, 4);
        workList.addFanOutEntry(pointer, held);
        workList.addFanOutEntry(pointer, held);
        workList.endFanOut();
        assertEquals("large_tests=2 containment_hits=0 containment_forgets=0",
                workList.containmentLine());
    }

    /** A set the caller may change is asked anew, one stored packed is not. */
    @Test
    void outsideAFanOutOnlyPackedSetsAreKept() {
        WorkList workList = new WorkList(factory, true, true);
        Pointer pointer = pointer(0);
        workList.addEntry(pointer, set(0, 2));
        PointsToSet changed = set(0, 4);
        workList.addEntry(pointer, changed);
        assertEquals(1, workList.packedUnchangedMerges());
        changed.addObject(objs[1]);
        workList.addEntry(pointer, changed);
        assertEquals(1, workList.packedUnchangedMerges());
        assertEquals(0, workList.containmentHits());

        PointsToSet stored = set(0, 4);
        packStored(stored);
        assertNotNull(factory.packedLargeKey(stored));
        workList.addEntry(pointer, stored);
        workList.addEntry(pointer, stored);
        assertEquals(1, workList.containmentHits());
        // changed: no packed words, and other ones once it is packed again
        stored.addObject(objs[3]);
        packStored(stored);
        workList.addEntry(pointer, stored);
        assertEquals(1, workList.containmentHits());
        assertSame(pointer, workList.pollPointer());
        PointsToSet polled = workList.takePolledDelta();
        assertTrue(polled.contains(objs[1]));
        assertTrue(polled.contains(objs[3]));
        assertFalse(polled.contains(objs[5]));
    }

    /** Snapshots of one set have the same words, whichever object holds them. */
    @Test
    void snapshotsAreKnownByTheirWordsAndAPollDropsTheAnswers() {
        WorkList workList = new WorkList(factory, true, true);
        PointsToSet pending = set(0, 2);
        packStored(pending);
        PointsToSet tested = set(0, 4);
        packStored(tested);
        for (int p = 0; p < 3; ++p) {
            workList.addEntry(pointer(p), pending);
        }
        assertEquals(3, workList.packedByReference());
        workList.addEntry(pointer(0), tested);
        workList.addEntry(pointer(1), tested);
        assertEquals(1, workList.containmentHits());
        workList.pollPointer();
        workList.takePolledDelta();
        workList.addEntry(pointer(1), tested);
        assertEquals(1, workList.containmentHits(), "dropped by the poll");
        workList.addEntry(pointer(2), tested);
        assertEquals(2, workList.containmentHits());
        assertEquals(4, workList.packedUnchangedMerges());
    }

    @Test
    void hitsAreNotCountedWithoutTheMeasurementCounters() {
        WorkList workList = new WorkList(factory, true);
        share(workList, set(0, 1), 2);
        PointsToSet held = set(0, 2);
        workList.addFanOutEntry(pointer(0), held);
        workList.addFanOutEntry(pointer(1), held);
        workList.endFanOut();
        assertEquals(2, workList.packedUnchangedMerges());
        assertEquals(0, workList.containmentHits());
    }

    /**
     * @return the one pointer of this index: a work list knows its pending
     * pointers by identity.
     */
    private Pointer pointer(int index) {
        if (pointers[index] == null) {
            pointers[index] = TestElements.pointer(index);
        }
        return pointers[index];
    }

    private void share(WorkList workList, PointsToSet set, int pointers) {
        for (int p = 0; p < pointers; ++p) {
            workList.addFanOutEntry(pointer(p), set);
        }
        workList.endFanOut();
        assertEquals(pointers - 1, workList.sharedEntries());
    }

    private PointsToSet set(int from, int step) {
        PointsToSet set = factory.make();
        for (int i = from; i < OBJECTS; i += step) {
            set.addObject(objs[i]);
        }
        assertTrue(factory.isLarge(set));
        return set;
    }

    private static void packStored(PointsToSet set) {
        HybridBitSet<?> hybrid = (HybridBitSet<?>) ((DelegatePointsToSet) set).set;
        hybrid.packLarge();
        assertTrue(hybrid.isPackedLarge());
    }
}
