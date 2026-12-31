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

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.DelegatePointsToSet;
import pascal.taie.analysis.pta.pts.HeapOwnerCensus;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.util.Indexer;
import pascal.taie.util.collection.HybridBitSet;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Random;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Checks {@link WorkList} against the work list that keeps every pending
 * delta as a copied points-to set: random sequences of adds, merges and
 * polls must poll the same pointers with sets of the same objects, the same
 * iteration order and the same small or large form.
 */
class WorkListModelTest {

    /**
     * The objects and pointers of an analysed program. Public with a
     * no-argument constructor: the analysis loads it by name.
     */
    public static class Capture implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            csManager = solver.getCSManager();
            Set<CSObj> seen = Sets.newLinkedSet();
            csManager.pointers().forEach(p -> {
                pointers.add(p);
                seen.addAll(p.getObjects());
            });
            objects.addAll(seen);
        }
    }

    private static CSManager csManager;

    private static final List<Pointer> pointers = new ArrayList<>();

    private static final List<CSObj> objects = new ArrayList<>();

    /** The two objects of the lowest indexes, kept out of the random sets for the form probe. */
    private static CSObj lowest;

    private static CSObj secondLowest;

    private static PointsToSetFactory factory;

    private static FarIndexer farIndexer;

    /** A factory whose indexer spreads the objects over several areas. */
    private static PointsToSetFactory farFactory;

    @BeforeAll
    static void analyse() {
        pointers.clear();
        objects.clear();
        Main.main("-cp", "src/test/resources/pta/fan", "-m", "FanOut",
                "-a", "pta=only-app:true;implicit-entries:false;cs:2-obj;plugins:["
                        + Capture.class.getName() + "]");
        assertNotNull(csManager);
        Indexer<CSObj> indexer = csManager.getObjectIndexer();
        objects.sort(Comparator.comparingInt(indexer::getIndex));
        // two objects for the form probe, and more than a small set holds
        assertTrue(objects.size() >= 12, "too few objects: " + objects.size());
        assertTrue(pointers.size() >= 10, "too few pointers: " + pointers.size());
        lowest = objects.remove(0);
        secondLowest = objects.remove(0);
        factory = new PointsToSetFactory(indexer);
        farIndexer = new FarIndexer();
        farFactory = new PointsToSetFactory(farIndexer);
    }

    @Test
    void randomSequencesMatchTheCopyingWorkList() {
        assertSequencesMatch(factory, true, 12);
    }

    @Test
    void randomSequencesWithoutPackingMatchTheCopyingWorkList() {
        assertSequencesMatch(factory, false, 12);
    }

    /**
     * Every pointer of the program: the ring and the index array grow
     * while pointers are pending, and the order survives the growth.
     */
    @Test
    void randomSequencesOverAllPointersMatchTheCopyingWorkList() {
        assertTrue(pointers.size() > 40, "too few pointers: " + pointers.size());
        int peak = assertSequencesMatch(factory, true, pointers.size());
        // more pending than the initial ring holds, and pointer indexes past the initial index array
        assertTrue(peak > 16, "peak: " + peak);
        assertTrue(pointers.stream().anyMatch(p -> p.getIndex() >= 16));
    }

    /**
     * A scripted run: the poll order is the order of first pending
     * insertion, a merge keeps the place, a pointer polled and added again
     * goes last; the counters count each step.
     */
    @Test
    void scriptedRunPollsInFirstInsertionOrderAndCounts() {
        Pointer a = pointers.get(0);
        Pointer b = pointers.get(1);
        Pointer c = pointers.get(2);
        PointsToSet small = factory.make();
        small.addObject(objects.get(0));
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        WorkList workList = new WorkList(factory, true);
        workList.addEntry(c, small);
        workList.addEntry(a, large);
        workList.addEntry(b, small);
        workList.addEntry(c, large);
        workList.addEntry(a, small);
        assertEquals(3, workList.pendingPointers());
        assertEquals(3, workList.newEntries());
        assertEquals(2, workList.mergedEntries());
        assertEquals(1, workList.packs());
        // a's packed delta holds the small set: answered on its words
        assertEquals(0, workList.unpacks());
        assertEquals(1, workList.packedUnchangedMerges());
        assertSame(c, workList.pollPointer());
        assertEquals(order(large), order(workList.takePolledDelta()));
        workList.addEntry(c, small);
        assertSame(a, workList.pollPointer());
        assertEquals(order(large), order(workList.takePolledDelta()));
        workList.addEntry(b, large);
        assertSame(b, workList.pollPointer());
        assertEquals(order(large), order(workList.takePolledDelta()));
        assertSame(c, workList.pollPointer());
        assertEquals(List.of(objects.get(0)), order(workList.takePolledDelta()));
        assertTrue(workList.isEmpty());
        assertEquals(0, workList.pendingPointers());
        assertEquals(3, workList.pendingPeak());
        assertEquals(4, workList.newEntries());
        assertEquals(3, workList.mergedEntries());
        assertEquals(1, workList.packs());
        assertEquals(1, workList.unpacks());
        long[] words = factory.toPackedLarge(large);
        assertNotNull(words);
        assertEquals("pending_pointers=0 pending_peak=3 new_entries=4"
                + " merged_entries=3 packs=1 unpacks=1 shared_entries=0 shared_copies=0"
                + " packed_by_reference=0 packed_copy_bytes=" + words.length * Long.BYTES
                + " packed_reference_bytes=0 referenced_entries=0 skipped_merges=0"
                + " packed_unchanged_merges=1 packed_in_place_merges=0 packed_union_merges=0"
                + " overlays=0 overlay_merges=0 overlay_flattenings=0 overlay_entries=0"
                + " overlay_base_merges=0 overlay_extra_copies=0 overlay_base_stores=0"
                + " index_computations=1 equal_shares=0 equal_share_bytes=0 equal_kept_bytes=0"
                + " unheld_fan_shares=0 unheld_fan_share_bytes=0",
                workList.countersLine());
    }

    /**
     * A large set stored packed is taken by reference, not packed again;
     * its words are never written: neither a merge into one holder, nor a
     * change of the caller's set, nor a change of a polled delta alters the
     * delta of another holder or a later restore of the same words.
     */
    @Test
    void packedSetIsTakenByReferenceAndItsWordsAreNeverWritten() {
        Pointer a = pointers.get(0);
        Pointer b = pointers.get(1);
        Pointer c = pointers.get(2);
        PointsToSet missing = factory.make();
        missing.addObject(objects.get(1));
        PointsToSet source = factory.make();
        objects.forEach(source::addObject);
        source.removeIf(o -> o == objects.get(1));
        packStored(source);
        List<CSObj> before = order(source);
        List<CSObj> formBefore = formProbe(source);
        long[] copiedWords = factory.toPackedLarge(source);
        assertNotNull(copiedWords);
        var snapshot = factory.packedLargeSnapshot(source);
        assertNotNull(snapshot);
        assertEquals(copiedWords.length, snapshot.length());
        WorkList workList = new WorkList(factory, true);
        workList.addEntry(a, source);
        workList.addFanOutEntry(b, source);
        workList.addFanOutEntry(c, source);
        workList.endFanOut();
        // c shares the snapshot b stored in the same fan-out
        assertEquals(2, workList.packs());
        assertEquals(2, workList.packedByReference());
        assertEquals(1, workList.sharedEntries());
        assertEquals(0, workList.packedCopyBytes());
        assertEquals(2L * copiedWords.length * Long.BYTES, workList.packedReferenceBytes());
        // a merge gives one holder new words of the union, the snapshot is only read
        workList.addEntry(a, missing);
        assertEquals(0, workList.unpacks());
        assertEquals(1, workList.packedUnionMerges());
        // the caller's set restores its blocks to change
        source.removeIf(o -> o == objects.get(2));
        assertSame(a, workList.pollPointer());
        PointsToSet polled = workList.takePolledDelta();
        assertEquals(objects, order(polled));
        polled.removeIf(o -> true);
        assertSame(b, workList.pollPointer());
        PointsToSet polledB = workList.takePolledDelta();
        assertEquals(before, order(polledB));
        assertEquals(formBefore, formProbe(polledB));
        polledB.removeIf(o -> true);
        assertSame(c, workList.pollPointer());
        assertEquals(before, order(workList.takePolledDelta()));
        assertEquals(3, workList.unpacks());
        assertEquals(before, order(factory.ofPackedLarge(snapshot)));
        assertEquals(before, order(factory.ofPackedLarge(copiedWords)));
        assertFalse(order(source).contains(objects.get(2)));
    }

    /**
     * A merge into a packed delta keeps it packed, whether its words are its
     * own, a snapshot of a set stored packed or shared by a fan-out: a merge
     * that adds nothing is answered on its words; one that adds an object
     * writes the words in place only when this slot alone holds them, and
     * else gives the slot new words of the union, which it then holds
     * alone. No merge writes shared words: the set behind the snapshot and
     * the other holders of the fan-out's words keep their objects, and every
     * polled delta equals that of the work list without packing, iteration
     * order and form included.
     */
    @Test
    void mergeIntoPackedDeltaKeepsItPacked() {
        Pointer owned = pointers.get(0);
        Pointer snapshotted = pointers.get(1);
        Pointer fanA = pointers.get(2);
        Pointer fanB = pointers.get(3);
        CSObj extra = objects.get(1);
        CSObj extra2 = objects.get(2);
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        large.removeIf(o -> o == extra || o == extra2);
        PointsToSet stored = large.copy();
        packStored(stored);
        List<CSObj> storedBefore = order(stored);
        var snapshot = factory.packedLargeSnapshot(stored);
        assertNotNull(snapshot);
        PointsToSet subsetSmall = factory.make();
        subsetSmall.addObject(objects.get(0));
        subsetSmall.addObject(objects.get(objects.size() - 1));
        PointsToSet subsetLarge = large.copy();
        subsetLarge.removeIf(o -> o == objects.get(0));
        assertTrue(factory.isLarge(subsetLarge));
        PointsToSet adding = factory.make();
        adding.addObject(extra);
        WorkList packing = new WorkList(factory, true);
        WorkList plain = new WorkList(factory, false);
        for (WorkList workList : List.of(packing, plain)) {
            workList.addEntry(owned, large);
            workList.addEntry(snapshotted, stored);
            workList.addFanOutEntry(fanA, large);
            workList.addFanOutEntry(fanB, large);
            workList.endFanOut();
        }
        assertEquals(1, packing.packedByReference());
        assertEquals(1, packing.sharedEntries());
        for (Pointer p : List.of(owned, snapshotted, fanA, fanB)) {
            packing.addEntry(p, subsetSmall);
            packing.addEntry(p, subsetLarge);
            plain.addEntry(p, subsetSmall);
            plain.addEntry(p, subsetLarge);
        }
        assertEquals(0, packing.unpacks(), "unchanged merges restore nothing");
        assertEquals(8, packing.packedUnchangedMerges());
        assertEquals(8, packing.mergedEntries());
        PointsToSet adding2 = factory.make();
        adding2.addObject(extra2);
        // the first holder of shared words: the slot gets words of its own
        packing.addEntry(fanA, adding2);
        plain.addEntry(fanA, adding2);
        assertEquals(1, packing.packedUnionMerges());
        // the second holder of the shared words and a snapshot: the same
        for (Pointer p : List.of(fanB, snapshotted)) {
            packing.addEntry(p, adding);
            plain.addEntry(p, adding);
        }
        assertEquals(3, packing.packedUnionMerges());
        assertEquals(0, packing.packedInPlaceMerges());
        // words held alone take the object in place, the union words of fanA too
        for (Pointer p : List.of(owned, fanA)) {
            packing.addEntry(p, p == owned ? adding2 : adding);
            plain.addEntry(p, p == owned ? adding2 : adding);
        }
        assertEquals(3, packing.packedUnionMerges());
        assertEquals(2, packing.packedInPlaceMerges());
        assertEquals(0, packing.unpacks(), "changing merges restore nothing");
        assertEquals(8, packing.packedUnchangedMerges());
        assertEquals(13, packing.mergedEntries());
        assertTrue(packing.countersLine().contains(" packed_unchanged_merges=8"
                + " packed_in_place_merges=2 packed_union_merges=3"), packing.countersLine());
        while (!plain.isEmpty()) {
            Pointer expected = plain.pollPointer();
            PointsToSet expectedDelta = plain.takePolledDelta();
            assertSame(expected, packing.pollPointer());
            PointsToSet delta = packing.takePolledDelta();
            assertEquals(order(expectedDelta), order(delta), expected.toString());
            assertEquals(formProbe(expectedDelta), formProbe(delta), expected.toString());
            boolean merged = expected == fanA || expected == fanB || expected == snapshotted;
            assertEquals(merged, order(delta).contains(extra), expected.toString());
            boolean merged2 = expected == fanA || expected == owned;
            assertEquals(merged2, order(delta).contains(extra2), expected.toString());
        }
        assertTrue(packing.isEmpty());
        assertEquals(4, packing.unpacks(), "each poll restores its packed delta");
        assertEquals(0, plain.packedUnchangedMerges() + plain.packedInPlaceMerges()
                + plain.packedUnionMerges());
        assertEquals(storedBefore, order(stored));
        assertEquals(storedBefore, order(factory.ofPackedLarge(snapshot)));
    }

    /**
     * Packed words that a merge changed in place during a fan-out are not
     * handed to a later entry of that fan-out: it stores the set it received.
     */
    @Test
    void fanOutDoesNotReusePackedWordsChangedInPlace() {
        CSObj extra = objects.get(1);
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        large.removeIf(o -> o == extra);
        PointsToSet adding = factory.make();
        adding.addObject(extra);
        WorkList workList = new WorkList(factory, true);
        workList.addFanOutEntry(pointers.get(0), large);
        workList.addEntry(pointers.get(0), adding);
        workList.addFanOutEntry(pointers.get(1), large);
        workList.endFanOut();
        assertEquals(1, workList.packedInPlaceMerges());
        assertEquals(0, workList.sharedEntries());
        assertEquals(2, workList.packs());
        assertSame(pointers.get(0), workList.pollPointer());
        assertTrue(order(workList.takePolledDelta()).contains(extra));
        assertSame(pointers.get(1), workList.pollPointer());
        assertEquals(order(large), order(workList.takePolledDelta()));
    }

    /**
     * One fan-out stores each set once: the large set is packed once for
     * two pointers, the small set copied once for two; a merge into one
     * holder of the small set leaves the other holder's delta unchanged.
     */
    @Test
    void fanOutStoresEachSetOnceAndCopiesOnWrite() {
        Pointer a = pointers.get(0);
        Pointer b = pointers.get(1);
        Pointer c = pointers.get(2);
        Pointer d = pointers.get(3);
        PointsToSet small = factory.make();
        small.addObject(objects.get(0));
        PointsToSet other = factory.make();
        other.addObject(objects.get(1));
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        WorkList workList = new WorkList(factory, true);
        workList.addFanOutEntry(a, large);
        workList.addFanOutEntry(c, small);
        workList.addFanOutEntry(b, large);
        workList.addFanOutEntry(d, small);
        workList.endFanOut();
        // the caller may change its sets after the fan-out
        small.addObject(objects.get(2));
        large.removeIf(o -> o == objects.get(3));
        assertEquals(4, workList.newEntries());
        assertEquals(1, workList.packs());
        assertEquals(2, workList.sharedEntries());
        workList.addEntry(c, other);
        workList.addEntry(a, other);
        assertEquals(1, workList.sharedCopies());
        // a's packed delta holds other's object: answered on its words
        assertEquals(0, workList.unpacks());
        assertEquals(1, workList.packedUnchangedMerges());
        assertSame(a, workList.pollPointer());
        assertEquals(objects, order(workList.takePolledDelta()));
        assertSame(c, workList.pollPointer());
        assertEquals(List.of(objects.get(0), objects.get(1)), order(workList.takePolledDelta()));
        assertSame(b, workList.pollPointer());
        assertEquals(objects, order(workList.takePolledDelta()));
        assertSame(d, workList.pollPointer());
        assertEquals(List.of(objects.get(0)), order(workList.takePolledDelta()));
        assertEquals(2, workList.unpacks());
    }

    /**
     * A set merged in place into its first holder before a second pointer
     * of the fan-out receives the same source is not reused, and a polled
     * pointer ends the reuse.
     */
    @Test
    void fanOutDoesNotReuseASetChangedInPlace() {
        Pointer a = pointers.get(0);
        Pointer b = pointers.get(1);
        Pointer c = pointers.get(2);
        PointsToSet small = factory.make();
        small.addObject(objects.get(0));
        PointsToSet other = factory.make();
        other.addObject(objects.get(1));
        WorkList workList = new WorkList(factory, false);
        workList.addFanOutEntry(a, small);
        workList.addEntry(a, other);
        workList.addFanOutEntry(b, small);
        workList.endFanOut();
        assertEquals(0, workList.sharedEntries());
        assertSame(a, workList.pollPointer());
        assertEquals(List.of(objects.get(0), objects.get(1)), order(workList.takePolledDelta()));
        assertSame(b, workList.pollPointer());
        assertEquals(List.of(objects.get(0)), order(workList.takePolledDelta()));
        workList.addFanOutEntry(a, small);
        assertSame(a, workList.pollPointer());
        PointsToSet polled = workList.takePolledDelta();
        workList.addFanOutEntry(c, small);
        workList.addEntry(c, other);
        workList.endFanOut();
        assertEquals(0, workList.sharedEntries());
        assertEquals(List.of(objects.get(0)), order(polled));
        assertSame(c, workList.pollPointer());
        assertEquals(List.of(objects.get(0), objects.get(1)), order(workList.takePolledDelta()));
    }

    @Test
    void takenDeltaTravelsByReference() {
        assertTakenDeltaTravelsByReference();
    }

    /**
     * Without packing, the delta handed out last travels on as one object:
     * fan-out entries that receive it store that very set, a merge of it
     * into a slot that holds it is skipped, a merge of another set copies it
     * first, and the set itself never changes.
     */
    private static void assertTakenDeltaTravelsByReference() {
        boolean packLarge = false;
        Pointer a = pointers.get(0);
        Pointer b = pointers.get(1);
        Pointer c = pointers.get(2);
        Pointer d = pointers.get(3);
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        PointsToSet other = factory.make();
        other.addObject(lowest);
        WorkList workList = new WorkList(factory, packLarge);
        workList.addEntry(a, large);
        assertSame(a, workList.pollPointer());
        PointsToSet taken = workList.takePolledDelta();
        workList.addFanOutEntry(b, taken);
        workList.addFanOutEntry(c, taken);
        workList.addFanOutEntry(d, taken);
        workList.endFanOut();
        workList.addEntry(b, taken);
        workList.addEntry(c, other);
        assertSame(b, workList.pollPointer());
        PointsToSet polledB = workList.takePolledDelta();
        assertSame(taken, polledB);
        workList.addFanOutEntry(a, polledB);
        workList.endFanOut();
        assertSame(c, workList.pollPointer());
        PointsToSet polledC = workList.takePolledDelta();
        List<CSObj> withLowest = new ArrayList<>();
        withLowest.add(lowest);
        withLowest.addAll(objects);
        assertEquals(withLowest, order(polledC));
        assertSame(d, workList.pollPointer());
        assertSame(taken, workList.takePolledDelta());
        assertSame(a, workList.pollPointer());
        assertSame(taken, workList.takePolledDelta());
        assertTrue(workList.isEmpty());
        assertEquals(objects, order(taken));
        assertEquals(formProbe(large), formProbe(taken));
        long[] words = factory.toPackedLarge(large);
        assertNotNull(words);
        assertEquals("pending_pointers=0 pending_peak=3 new_entries=5 merged_entries=2"
                + (packLarge ? " packs=1 unpacks=1" : " packs=0 unpacks=0")
                + " shared_entries=2 shared_copies=1 packed_by_reference=0"
                + " packed_copy_bytes=" + (packLarge ? words.length * Long.BYTES : 0)
                + " packed_reference_bytes=0 referenced_entries=2 skipped_merges=1"
                + " packed_unchanged_merges=0 packed_in_place_merges=0 packed_union_merges=0"
                + " overlays=0 overlay_merges=0 overlay_flattenings=0 overlay_entries=0"
                + " overlay_base_merges=0 overlay_extra_copies=0 overlay_base_stores=0"
                + " index_computations=0 equal_shares=0 equal_share_bytes=0 equal_kept_bytes=0"
                + " unheld_fan_shares=0 unheld_fan_share_bytes=0",
                workList.countersLine());
    }

    @Test
    void randomWavesMatchTheCopyingWorkList() {
        assertWavesMatch(true);
    }

    @Test
    void randomWavesWithoutPackingMatchTheCopyingWorkList() {
        assertWavesMatch(false);
    }

    /**
     * Overlays together with a cold window: merged deltas packed again
     * between the waves keep every poll equal to the copying work list's.
     */
    @Test
    void randomWavesWithColdPackingMatchTheCopyingWorkList() {
        for (int window : new int[]{1, 3}) {
            for (boolean packLarge : new boolean[]{true, false}) {
                assertTrue(assertWavesMatch(packLarge, window) > 100,
                        "window " + window + " packLarge " + packLarge);
            }
        }
    }

    private static void assertWavesMatch(boolean packLarge) {
        assertWavesMatch(packLarge, 0);
    }

    /**
     * Random waves as the solver makes them: each polled delta fans out to
     * random pointers, itself or other sets, with plain entries of it and
     * of other sets among them; contents, form, poll order and counts match
     * the copying work list, and the polled delta is never changed. Every
     * overlay path is reached: merges, entries and flattenings, the extra
     * of a set restored from an overlay on the same base, the copy of a
     * shared overlay's extra and a base that no entry holds. With a cold
     * window, cold deltas are packed between some waves.
     *
     * @return the cold packs of all seeds
     */
    private static long assertWavesMatch(boolean packLarge, int coldWindow) {
        long referenced = 0;
        long skipped = 0;
        long overlays = 0;
        long overlayEntries = 0;
        long flattenings = 0;
        long baseMerges = 0;
        long extraCopies = 0;
        long baseStores = 0;
        long coldPacks = 0;
        for (int seed = 0; seed < 300; ++seed) {
            Random random = new Random(seed);
            WorkList workList = new WorkList(factory, packLarge, coldWindow);
            CopyingWorkList model = new CopyingWorkList();
            int range = Math.min(pointers.size(), 4 + random.nextInt(40));
            for (int i = 0; i < 3; ++i) {
                PointsToSet seedSet = randomSet(factory, random);
                Pointer pointer = pointers.get(random.nextInt(range));
                workList.addEntry(pointer, seedSet);
                model.addEntry(pointer, seedSet);
            }
            int waves = 20 + random.nextInt(120);
            for (int wave = 0; wave < waves && !model.isEmpty(); ++wave) {
                String at = seed + "/" + wave;
                Map.Entry<Pointer, PointsToSet> expected = model.poll();
                assertSame(expected.getKey(), workList.pollPointer(), at);
                PointsToSet taken = workList.takePolledDelta();
                List<CSObj> takenOrder = order(taken);
                assertEquals(order(expected.getValue()), takenOrder, at);
                assertEquals(formProbe(expected.getValue()), formProbe(taken), at);
                PointsToSet source = randomSet(factory, random);
                int targets = random.nextInt(6);
                for (int t = 0; t < targets; ++t) {
                    Pointer pointer = pointers.get(random.nextInt(range));
                    int kind = random.nextInt(8);
                    PointsToSet set = kind < 5 ? taken : source;
                    if (kind == 7) {
                        set = randomSet(factory, random);
                    }
                    if (kind == 4 || kind == 7) {
                        workList.addEntry(pointer, set);
                    } else {
                        workList.addFanOutEntry(pointer, set);
                    }
                    model.addEntry(pointer, set);
                }
                workList.endFanOut();
                if (coldWindow > 0 && random.nextBoolean()) {
                    // the solver's safe point: no fan-out open, no delta read
                    workList.packColdDeltas();
                }
                source.addObject(objects.get(random.nextInt(objects.size())));
                assertEquals(takenOrder, order(taken), at);
                assertEquals(model.entries.size(), workList.pendingPointers(), at);
            }
            while (!model.isEmpty()) {
                assertSamePoll(model, workList, seed + "/drain");
            }
            assertTrue(workList.isEmpty());
            assertEquals(model.newEntries, workList.newEntries(), "seed " + seed);
            assertEquals(model.mergedEntries, workList.mergedEntries(), "seed " + seed);
            assertEquals(model.peak, workList.pendingPeak(), "seed " + seed);
            referenced += workList.referencedEntries();
            skipped += workList.skippedMerges();
            overlays += workList.overlays();
            overlayEntries += workList.overlayEntries();
            flattenings += workList.overlayFlattenings();
            baseMerges += workList.overlayBaseMerges();
            extraCopies += workList.overlayExtraCopies();
            baseStores += workList.overlayBaseStores();
            coldPacks += workList.coldPacks();
        }
        // overlays made by merges, the polled overlay stored by new entries,
        // and extras flattened, each in both forms
        assertTrue(overlays > 100, "overlays: " + overlays);
        assertTrue(overlayEntries > 100, "overlay entries: " + overlayEntries);
        assertTrue(flattenings > 10, "flattenings: " + flattenings);
        assertTrue(baseMerges > 0, "overlay base merges: " + baseMerges);
        assertTrue(extraCopies > 0, "overlay extra copies: " + extraCopies);
        assertTrue(baseStores > 0, "overlay base stores: " + baseStores);
        if (packLarge) {
            // packed deltas never hold the polled set itself
            assertEquals(0, referenced + skipped);
        } else {
            assertTrue(referenced > 1000, "referenced entries: " + referenced);
            assertTrue(skipped > 100, "skipped merges: " + skipped);
        }
        return coldPacks;
    }

    /**
     * A large set restored from an overlay adds only that overlay's extra to
     * an overlay on the same base, through a plain entry and through a
     * fan-out whose first target is pending (no stored delta yet); another
     * large set flattens
     * the overlay once, with the base copied into the union. The polls equal
     * the copying work list's.
     */
    @Test
    void takenOverlayAddsOnlyItsExtraToAnOverlayOnTheSameBase() {
        for (boolean packLarge : new boolean[]{true, false}) {
            String at = "packLarge " + packLarge;
            Pointer a = pointers.get(0);
            Pointer b = pointers.get(1);
            Pointer c = pointers.get(2);
            Pointer d = pointers.get(3);
            PointsToSet large = factory.make();
            objects.forEach(large::addObject);
            large.removeIf(o -> o == lowest || o == secondLowest);
            WorkList workList = new WorkList(factory, packLarge);
            CopyingWorkList model = new CopyingWorkList();
            add(workList, model, a, setOf(lowest));
            add(workList, model, b, setOf(secondLowest));
            add(workList, model, c, setOf(lowest));
            for (Pointer target : List.of(a, b, c)) {
                workList.addFanOutEntry(target, large);
                model.addEntry(target, large);
            }
            workList.endFanOut();
            assertEquals(3, workList.overlays(), at);
            assertEquals(1, workList.overlayBaseStores(), at);
            Map.Entry<Pointer, PointsToSet> expected = model.poll();
            assertSame(a, workList.pollPointer(), at);
            PointsToSet taken = workList.takePolledDelta();
            assertSameOrder(expected.getValue(), taken, at);
            // b and c wait with overlays on the base that a's delta came from
            workList.addEntry(b, taken);
            model.addEntry(b, taken);
            workList.addFanOutEntry(c, taken);
            model.addEntry(c, taken);
            workList.endFanOut();
            assertEquals(2, workList.overlayBaseMerges(), at);
            assertEquals(0, workList.overlayFlattenings(), at);
            PointsToSet other = large.copy();
            other.addObject(secondLowest);
            other.removeIf(o -> o == objects.get(objects.size() - 1));
            add(workList, model, d, setOf(lowest));
            add(workList, model, b, other);
            assertEquals(1, workList.overlayFlattenings(), at);
            while (!model.isEmpty()) {
                assertSamePoll(model, workList, at);
            }
        }
    }

    /**
     * Pointers pending with small sets that a fan-out hands a large set hold
     * the fan-out's one stored delta as a shared base plus their small set:
     * the polls equal the copying work list's, a later small set goes into
     * the extra, and the base is never written (the entry that holds it as
     * its own delta takes its next object into new words, not in place).
     */
    @Test
    void fanOutMergesIntoSmallDeltasShareTheBase() {
        for (boolean packLarge : new boolean[]{true, false}) {
            Pointer a = pointers.get(0);
            Pointer b = pointers.get(1);
            Pointer c = pointers.get(2);
            CSObj outside = objects.get(1);
            CSObj another = objects.get(2);
            PointsToSet large = factory.make();
            objects.forEach(large::addObject);
            large.removeIf(o -> o == outside || o == another);
            large.addObject(secondLowest);
            WorkList workList = new WorkList(factory, packLarge);
            CopyingWorkList model = new CopyingWorkList();
            add(workList, model, a, setOf(lowest));
            add(workList, model, b, setOf(another));
            for (Pointer target : List.of(c, a, b)) {
                workList.addFanOutEntry(target, large);
                model.addEntry(target, large);
            }
            workList.endFanOut();
            String at = "packLarge " + packLarge;
            assertEquals(2, workList.overlays(), at);
            assertEquals(packLarge ? 1 : 0, workList.packs(), at);
            // c holds the base as its own delta: its merge must not write it
            add(workList, model, c, setOf(outside));
            // into a's extra; secondLowest is in the base: unchanged
            add(workList, model, a, setOf(another));
            add(workList, model, b, setOf(secondLowest));
            assertEquals(2, workList.overlayMerges(), at);
            assertEquals(0, workList.overlayFlattenings(), at);
            while (!model.isEmpty()) {
                assertSamePoll(model, workList, at);
            }
        }
    }

    /**
     * The polled delta of an overlay travels on: its fan-out stores the
     * overlay, flagged shared, in a new entry and builds a merge's overlay
     * on the same base without a new stored delta; a merge into the shared
     * overlay copies its extra and leaves the other holder unchanged.
     */
    @Test
    void polledOverlayTravelsOnWithItsBase() {
        Pointer a = pointers.get(0);
        Pointer b = pointers.get(1);
        Pointer c = pointers.get(2);
        Pointer d = pointers.get(3);
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        WorkList workList = new WorkList(factory, true);
        CopyingWorkList model = new CopyingWorkList();
        add(workList, model, a, setOf(lowest));
        workList.addFanOutEntry(a, large);
        model.addEntry(a, large);
        workList.endFanOut();
        add(workList, model, c, setOf(secondLowest));
        Map.Entry<Pointer, PointsToSet> expected = model.poll();
        assertSame(a, workList.pollPointer());
        PointsToSet taken = workList.takePolledDelta();
        assertEquals(order(expected.getValue()), order(taken));
        long packs = workList.packs();
        for (Pointer target : List.of(b, c, d)) {
            workList.addFanOutEntry(target, taken);
            model.addEntry(target, taken);
        }
        workList.endFanOut();
        assertEquals(packs, workList.packs(), "no new stored delta");
        assertEquals(1, workList.overlayEntries());
        assertEquals(1, workList.sharedEntries());
        assertEquals(2, workList.overlays());
        // b and d share the overlay: b's merge copies its extra
        add(workList, model, b, setOf(secondLowest));
        while (!model.isEmpty()) {
            assertSamePoll(model, workList, "travel");
        }
    }

    /**
     * A fan-out computes the sorted indexes of a small set once for all
     * its merges into packed deltas.
     */
    @Test
    void fanOutComputesSmallIndexesOnce() {
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        PointsToSet small = setOf(lowest);
        WorkList workList = new WorkList(factory, true);
        for (int i = 0; i < 4; ++i) {
            workList.addEntry(pointers.get(i), large);
        }
        for (int i = 0; i < 4; ++i) {
            workList.addFanOutEntry(pointers.get(i), small);
        }
        workList.endFanOut();
        assertEquals(1, workList.indexComputations());
        workList.addEntry(pointers.get(0), small);
        assertEquals(2, workList.indexComputations());
    }

    /**
     * The end of a fan-out drops the cached indexes: the caller may change
     * the set afterwards and fan it out again before any poll, and the
     * second fan-out must read the changed set.
     */
    @Test
    void endFanOutDropsTheCachedIndexes() {
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        PointsToSet small = setOf(lowest);
        WorkList workList = new WorkList(factory, true);
        CopyingWorkList model = new CopyingWorkList();
        for (int i = 0; i < 4; ++i) {
            add(workList, model, pointers.get(i), large);
        }
        for (int round = 0; round < 2; ++round) {
            for (int i = 0; i < 4; ++i) {
                workList.addFanOutEntry(pointers.get(i), small);
                model.addEntry(pointers.get(i), small);
            }
            workList.endFanOut();
            small.addObject(secondLowest);
        }
        assertEquals(2, workList.indexComputations());
        while (!model.isEmpty()) {
            assertSamePoll(model, workList, "changed fan-out set");
        }
    }

    /**
     * The shape of the client burst: one large set fanned out to many
     * pointers that each wait with a small delta of their own. The work
     * list stores the large set once, as the base of every overlay, and
     * retains that base plus the small extras, where the copying work list
     * holds one large set a pointer; the polls stay the same.
     */
    @Test
    void burstFanOutRetainsOneBaseAndTheExtras() {
        int largeSize = 50_000;
        int targets = 2_000;
        CSObj[] objs = TestElements.objects(largeSize + targets);
        PointsToSetFactory burstFactory = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet large = burstFactory.make();
        for (int i = 0; i < largeSize; ++i) {
            large.addObject(objs[i]);
        }
        for (boolean packLarge : new boolean[]{true, false}) {
            String at = "packLarge " + packLarge;
            WorkList workList = new WorkList(burstFactory, packLarge);
            CopyingWorkList model = new CopyingWorkList();
            HeapOwnerCensus extras = new HeapOwnerCensus();
            List<Pointer> burst = new ArrayList<>();
            for (int i = 0; i < targets; ++i) {
                Pointer pointer = TestElements.pointer(i);
                burst.add(pointer);
                PointsToSet small = burstFactory.make();
                small.addObject(objs[largeSize + i]);
                workList.addEntry(pointer, small);
                model.addEntry(pointer, small);
                extras.addPending(small);
            }
            for (Pointer pointer : burst) {
                workList.addFanOutEntry(pointer, large);
                model.addEntry(pointer, large);
            }
            workList.endFanOut();
            assertEquals(targets, workList.overlays(), at);
            assertEquals(0, workList.overlayFlattenings(), at);
            assertEquals(packLarge ? 1 : 0, workList.packs(), at);

            HeapOwnerCensus retained = new HeapOwnerCensus();
            workList.addPendingTo(retained);
            HeapOwnerCensus base = new HeapOwnerCensus();
            if (packLarge) {
                long[] words = burstFactory.toPackedLarge(large);
                assertNotNull(words, at);
                base.addPending(words);
                assertEquals(1, retained.get(HeapOwnerCensus.PENDING_PACKED, HeapOwnerCensus.SETS),
                        at + ": one stored base");
                assertEquals(targets, retained.get(HeapOwnerCensus.PENDING_SET, HeapOwnerCensus.SETS),
                        at);
            } else {
                base.addPending(large.copy());
                assertEquals(targets + 1,
                        retained.get(HeapOwnerCensus.PENDING_SET, HeapOwnerCensus.SETS),
                        at + ": one stored base and the extras");
                assertEquals(1, retained.get(HeapOwnerCensus.PENDING_SET, HeapOwnerCensus.LARGE),
                        at + ": one stored base");
            }
            HeapOwnerCensus copied = new HeapOwnerCensus();
            model.entries.values().forEach(copied::addPending);
            long retainedBytes = pendingBytes(retained);
            long bound = pendingBytes(base) + pendingBytes(extras);
            long copiedBytes = pendingBytes(copied);
            System.out.println("burst " + at + ": retained_bytes=" + retainedBytes
                    + " base_plus_extras_bytes=" + bound + " copying_bytes=" + copiedBytes);
            assertTrue(retainedBytes <= bound, at + ": " + retainedBytes + " > " + bound);
            assertTrue(copiedBytes > (targets / 2) * pendingBytes(base),
                    at + ": copying list holds a large set a pointer: " + copiedBytes);

            while (!model.isEmpty()) {
                Map.Entry<Pointer, PointsToSet> expected = model.poll();
                assertSame(expected.getKey(), workList.pollPointer(), at);
                assertSameOrder(expected.getValue(), workList.takePolledDelta(), at);
            }
        }
    }

    /**
     * The shape of the client burst of the 26.3 runs: edges added one by one
     * (no fan-out) bring the same large sets to many pointers, some pending
     * with a small set first. Equal packed deltas are stored once; a later
     * merge into one pointer, the first holder included, leaves the others.
     */
    @Test
    void equalDeltasOfSingleEntriesAreStoredOnce() {
        int largeSize = 50_000;
        int targets = 200;
        for (int shape = 0; shape < 3; ++shape) {
            for (int changed : new int[]{0, 1, targets - 1}) {
                String at = "shape " + shape + " changed " + changed;
                CSObj[] objs = TestElements.objects(2 * largeSize);
                PointsToSetFactory equalFactory =
                        new PointsToSetFactory(TestElements.indexer(objs));
                PointsToSet small = equalFactory.make();
                small.addObject(objs[0]);
                PointsToSet first = equalFactory.make();
                PointsToSet second = equalFactory.make();
                // every fourth object: the words have room for a merge in place
                for (int i = 0; i < largeSize; i += 4) {
                    first.addObject(objs[i]);
                    second.addObject(objs[largeSize + i]);
                }
                PointsToSet late = equalFactory.make();
                late.addObject(objs[1]);
                WorkList workList = new WorkList(equalFactory, true);
                CopyingWorkList model = new CopyingWorkList();
                List<Pointer> pointers = new ArrayList<>();
                for (int i = 0; i < targets; ++i) {
                    Pointer pointer = TestElements.pointer(i);
                    pointers.add(pointer);
                    if (shape == 1) {
                        workList.addEntry(pointer, small);
                        model.addEntry(pointer, small);
                    }
                    workList.addEntry(pointer, first);
                    model.addEntry(pointer, first);
                }
                if (shape == 2) {
                    for (int i = 0; i < targets; ++i) {
                        workList.addEntry(pointers.get(i), second);
                        model.addEntry(pointers.get(i), second);
                    }
                }
                HeapOwnerCensus census = new HeapOwnerCensus();
                workList.addPendingTo(census);
                assertEquals(1, census.get(HeapOwnerCensus.PENDING_PACKED, HeapOwnerCensus.SETS), at);
                // a small set turned large is packed where equal words are found
                assertEquals(shape == 1 ? 1 : 0,
                        census.get(HeapOwnerCensus.PENDING_SET, HeapOwnerCensus.SETS), at);
                assertEquals((shape == 2 ? 2L : 1L) * (targets - 1), workList.equalShares(), at);
                workList.addEntry(pointers.get(changed), late);
                model.addEntry(pointers.get(changed), late);
                while (!model.isEmpty()) {
                    Map.Entry<Pointer, PointsToSet> expected = model.poll();
                    assertSame(expected.getKey(), workList.pollPointer(), at);
                    assertSameOrder(expected.getValue(), workList.takePolledDelta(), at);
                }
                assertTrue(workList.isEmpty(), at);
            }
        }
    }

    /**
     * Random single entries, fan-outs, cold packing and polls over few large
     * sets, so that equal packed deltas meet often, are changed while shared
     * and stay in the reuse table after their slots were polled or reused.
     */
    @Test
    void randomEqualLargeDeltasMatchTheCopyingWorkList() {
        int objects = 48_000;
        CSObj[] objs = TestElements.objects(objects);
        PointsToSetFactory largeFactory = new PointsToSetFactory(TestElements.indexer(objs));
        Random random = new Random(117);
        PointsToSet[] sets = new PointsToSet[12];
        for (int s = 0; s < sets.length; ++s) {
            sets[s] = largeFactory.make();
            boolean large = s < 4;
            for (int i = large ? s : 0; i < (large ? objects : 3); i += large ? 32 : 1) {
                sets[s].addObject(objs[large ? i : random.nextInt(objects)]);
            }
            if (s == 3) {
                // as a set shared through an interner is stored: its delta is a snapshot
                packStored(sets[s]);
            }
        }
        for (int window : new int[]{0, 2}) {
            WorkList workList = new WorkList(largeFactory, true, false, window);
            CopyingWorkList model = new CopyingWorkList();
            List<Pointer> pointers = new ArrayList<>();
            for (int i = 0; i < 40; ++i) {
                pointers.add(TestElements.pointer(i));
            }
            int step = 0;
            while (step < 6_000 || !model.isEmpty()) {
                ++step;
                int action = random.nextInt(8);
                if (step < 6_000 && action < 5) {
                    PointsToSet added = sets[random.nextInt(sets.length)];
                    Pointer pointer = pointers.get(random.nextInt(pointers.size()));
                    workList.addEntry(pointer, added);
                    model.addEntry(pointer, added);
                } else if (step < 6_000 && action == 5) {
                    PointsToSet added = sets[random.nextInt(sets.length)];
                    for (int i = 0; i < 4; ++i) {
                        Pointer pointer = pointers.get(random.nextInt(pointers.size()));
                        workList.addFanOutEntry(pointer, added);
                        model.addEntry(pointer, added);
                    }
                    workList.endFanOut();
                } else if (!model.isEmpty()) {
                    workList.packColdDeltas();
                    Map.Entry<Pointer, PointsToSet> expected = model.poll();
                    assertSame(expected.getKey(), workList.pollPointer(), "step " + step);
                    PointsToSet taken = workList.takePolledDelta();
                    assertSameOrder(expected.getValue(), taken, "step " + step);
                    assertEquals(largeFactory.isLarge(expected.getValue()),
                            largeFactory.isLarge(taken), "step " + step);
                    if (step < 6_000 && action == 7) {
                        // the polled delta travels on to other pointers
                        for (int i = 0; i < 3; ++i) {
                            Pointer pointer = pointers.get(random.nextInt(pointers.size()));
                            workList.addFanOutEntry(pointer, taken);
                            model.addEntry(pointer, taken);
                        }
                        workList.endFanOut();
                    }
                }
            }
            assertTrue(workList.isEmpty());
            assertTrue(workList.equalShares() > 100, "equal shares: " + workList.equalShares());
            assertTrue(workList.packedInPlaceMerges() > 20,
                    "in place: " + workList.packedInPlaceMerges());
        }
    }

    /**
     * Each way a slot gets packed words finds the equal ones and flags both
     * holders: the first holder may move as the ring grows, may have changed
     * its words in place before, and a merge into either leaves the other.
     */
    @Test
    void equalDeltasStayApartOnEveryPath() {
        int objects = 48_000;
        CSObj[] objs = TestElements.objects(objects);
        PointsToSetFactory f = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet even = f.make();
        PointsToSet odd = f.make();
        for (int i = 0; i + 8 < objects; i += 32) {
            even.addObject(objs[i]);
            odd.addObject(objs[i + 8]);
        }
        PointsToSet extra = f.make();
        extra.addObject(objs[0]);
        extra.addObject(objs[16]);
        PointsToSet late = f.make();
        late.addObject(objs[1]);
        for (String path : List.of("grown", "changed", "flattenWith", "flatten", "cold", "small", "off")) {
            for (int which = 0; which < 2; ++which) {
                String at = path + " " + which;
                WorkList workList = new WorkList(f, !path.equals("off"), path.equals("cold") ? 1 : 0);
                CopyingWorkList model = new CopyingWorkList();
                List<Pointer> p = new ArrayList<>();
                for (int i = 0; i < 80; ++i) {
                    p.add(TestElements.pointer(i));
                }
                int second = 1;
                long shares = 1;
                switch (path) {
                    case "grown" -> {
                        // the first holder moves from slot 0 to slot 16 as the ring doubles
                        for (int i = 40; i < 56; ++i) {
                            add(workList, model, p.get(i), late);
                            assertSamePollOf(model, workList, at);
                        }
                        for (int i = 0; i < 20; ++i) {
                            add(workList, model, p.get(i), i == 0 ? even : late);
                        }
                        second = 20;
                        add(workList, model, p.get(second), even);
                    }
                    case "changed" -> {
                        add(workList, model, p.get(0), even);
                        add(workList, model, p.get(0), late);
                        assertEquals(1, workList.packedInPlaceMerges(), at);
                        add(workList, model, p.get(1), even);
                        shares = 0;
                    }
                    case "flattenWith", "flatten" -> {
                        for (int i = 0; i < 2; ++i) {
                            add(workList, model, p.get(i), extra);
                        }
                        for (int i = 0; i < 2; ++i) {
                            workList.addFanOutEntry(p.get(i), even);
                            model.addEntry(p.get(i), even);
                        }
                        workList.endFanOut();
                        assertEquals(2, workList.overlays(), at);
                        for (int i = 0; i < 2; ++i) {
                            if (path.equals("flattenWith")) {
                                add(workList, model, p.get(i), odd);
                            } else {
                                for (int o = 2; workList.overlayFlattenings() <= i; ++o) {
                                    add(workList, model, p.get(i), only(f, objs[o + 100]));
                                }
                            }
                        }
                        assertEquals(2, workList.overlayFlattenings(), at);
                    }
                    case "cold" -> {
                        for (int i = 0; i < 2; ++i) {
                            add(workList, model, p.get(i), extra);
                            add(workList, model, p.get(i), even);
                        }
                        // p0 kept its set, p1 shares; then p0 leaves the window and is packed
                        for (int i = 2; i < 6; ++i) {
                            add(workList, model, p.get(i), extra);
                            add(workList, model, p.get(i), only(f, objs[200 + i]));
                        }
                        workList.packColdDeltas();
                        assertEquals(1, workList.coldPacks(), at);
                        shares = 2;
                    }
                    case "small" -> {
                        PointsToSet few = f.make();
                        for (int i = 0; i < 64; ++i) {
                            few.addObject(objs[i]);
                        }
                        add(workList, model, p.get(0), few);
                        add(workList, model, p.get(1), few);
                        shares = 0;
                    }
                    default -> {
                        add(workList, model, p.get(0), even);
                        add(workList, model, p.get(1), even);
                        shares = 0;
                    }
                }
                assertEquals(shares, workList.equalShares(), at);
                boolean kept = !path.equals("small") && !path.equals("off");
                assertEquals(kept, workList.equalKeptBytes() > 0, at);
                add(workList, model, p.get(which == 0 ? 0 : second), late);
                while (!model.isEmpty()) {
                    assertSamePollOf(model, workList, at);
                }
                assertTrue(workList.isEmpty(), at);
                assertEquals(0, workList.equalKeptBytes(), at + ": an empty list keeps no words");
            }
        }
    }

    /**
     * Many fan-outs, each of its own set with the same objects (as the
     * pointers that received one burst pass it on): the packed deltas and the
     * overlay bases are one array, and a later merge into one pointer leaves
     * the others.
     */
    @Test
    void equalDeltasOfFanOutsAreStoredOnce() {
        int sources = 100;
        CSObj[] objs = TestElements.objects(48_000);
        PointsToSetFactory f = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet large = everyThirtySecond(f, objs);
        PointsToSet small = only(f, objs[16]);
        PointsToSet late = only(f, objs[1]);
        // the targets of each source that are pending with a small set first:
        // none, both, or one of them in every second source
        for (int shape = 0; shape < 3; ++shape) {
            for (int changed : new int[]{0, 1, 2, 2 * sources - 1}) {
                String at = "shape " + shape + " changed " + changed;
                WorkList workList = new WorkList(f, true);
                CopyingWorkList model = new CopyingWorkList();
                List<Pointer> p = new ArrayList<>();
                int newBases = 0;
                for (int s = 0; s < sources; ++s) {
                    for (int t = 0; t < 2; ++t) {
                        Pointer pointer = TestElements.pointer(2 * s + t);
                        p.add(pointer);
                        if (shape == 1 || shape == 2 && s % 2 == 1 && t == 1) {
                            add(workList, model, pointer, small);
                        }
                    }
                    PointsToSet source = large.copy();
                    fanOut(workList, model, p.get(2 * s), source);
                    fanOut(workList, model, p.get(2 * s + 1), source);
                    workList.endFanOut();
                    newBases += shape == 1 ? 1 : 0;
                }
                assertEquals(sources, workList.packs(), at);
                assertEquals(newBases, workList.overlayBaseStores(), at);
                HeapOwnerCensus census = new HeapOwnerCensus();
                workList.addPendingTo(census);
                assertEquals(2 * sources,
                        census.get(HeapOwnerCensus.PENDING_PACKED, HeapOwnerCensus.ENTRIES), at);
                assertEquals(1, census.get(HeapOwnerCensus.PENDING_PACKED, HeapOwnerCensus.SETS), at);
                assertEquals(sources - 1, workList.equalShares(), at);
                add(workList, model, p.get(changed), late);
                assertEquals(0, workList.packedInPlaceMerges(), at);
                while (!model.isEmpty()) {
                    assertSamePollOf(model, workList, at);
                }
                assertTrue(workList.isEmpty(), at);
                assertEquals(0, workList.equalKeptBytes(), at + ": an empty list keeps no words");
            }
        }
    }

    /**
     * Words that fan-out entries, single entries and overlay bases share stay
     * as they are for each holder when the others are merged into, whichever
     * is first, inside the fan-out or after it.
     */
    @Test
    void equalFanOutDeltasStayApartOnEveryPath() {
        CSObj[] objs = TestElements.objects(48_000);
        PointsToSetFactory f = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet even = everyThirtySecond(f, objs);
        PointsToSet small = only(f, objs[16]);
        // all fall into non-zero words of even: they would go in place
        List<PointsToSet> late = List.of(
                only(f, objs[1]), only(f, objs[2]), only(f, objs[3]), only(f, objs[4]));
        for (String path : List.of("entryFan", "fanEntry", "fanFan", "sameFan", "thirdSource",
                "mergedInFan", "changedInFan", "changedSameSet", "polledFirst", "grown", "sharedThenGrown",
                "baseEntry", "entryBase", "baseFan", "fanBase", "baseBase", "sourceOfBase",
                "takenOverlay", "manySources")) {
            for (boolean open : new boolean[]{false, true}) {
                for (int order = 0; order < 6; ++order) {
                    String at = path + " open " + open + " order " + order;
                    WorkList workList = new WorkList(f, true);
                    CopyingWorkList model = new CopyingWorkList();
                    List<Pointer> p = new ArrayList<>();
                    for (int i = 0; i < 80; ++i) {
                        p.add(TestElements.pointer(i));
                    }
                    PointsToSet first = even.copy();
                    PointsToSet second = even.copy();
                    // the holders merged into, in some order, when all are set up
                    int[] holders = {0, 1, 2};
                    long shares = 1;
                    long inPlace = 0;
                    switch (path) {
                        case "entryFan" -> {
                            // the entry's slot owned the words, 2 reuses the source's
                            add(workList, model, p.get(0), even);
                            fanOut(workList, model, p.get(1), first);
                            fanOut(workList, model, p.get(2), first);
                        }
                        case "fanEntry" -> {
                            fanOut(workList, model, p.get(0), first);
                            workList.endFanOut();
                            add(workList, model, p.get(1), even);
                            fanOut(workList, model, p.get(2), second);
                            shares = 2;
                        }
                        case "fanFan" -> {
                            fanOut(workList, model, p.get(0), first);
                            workList.endFanOut();
                            fanOut(workList, model, p.get(1), second);
                            fanOut(workList, model, p.get(2), second);
                        }
                        case "sameFan" -> {
                            // two equal sources of one fan-out
                            fanOut(workList, model, p.get(0), first);
                            fanOut(workList, model, p.get(1), second);
                            fanOut(workList, model, p.get(2), first);
                        }
                        case "thirdSource" -> {
                            fanOut(workList, model, p.get(0), first);
                            fanOut(workList, model, p.get(1), first);
                            fanOut(workList, model, p.get(2), second);
                        }
                        case "mergedInFan" -> {
                            // the first holder of a shared source is merged into
                            // before its second target
                            add(workList, model, p.get(0), even);
                            fanOut(workList, model, p.get(1), first);
                            add(workList, model, p.get(1), late.get(3));
                            fanOut(workList, model, p.get(2), first);
                            add(workList, model, p.get(0), late.get(3));
                            // the second union equals the first one
                            shares = 2;
                        }
                        case "changedInFan" -> {
                            fanOut(workList, model, p.get(0), first);
                            add(workList, model, p.get(0), late.get(3));
                            fanOut(workList, model, p.get(1), second);
                            fanOut(workList, model, p.get(2), second);
                            shares = 0;
                            inPlace = 1;
                        }
                        case "changedSameSet" -> {
                            fanOut(workList, model, p.get(0), first);
                            add(workList, model, p.get(0), late.get(3));
                            fanOut(workList, model, p.get(1), first);
                            fanOut(workList, model, p.get(2), first);
                            shares = 0;
                            inPlace = 1;
                        }
                        case "polledFirst" -> {
                            // the slot the words were stored in is free again
                            fanOut(workList, model, p.get(3), first);
                            fanOut(workList, model, p.get(0), first);
                            assertSamePollOf(model, workList, at);
                            fanOut(workList, model, p.get(1), second);
                            fanOut(workList, model, p.get(2), second);
                        }
                        case "grown" -> {
                            // the insertion of 1 doubles the ring and moves the first holder
                            for (int i = 40; i < 56; ++i) {
                                add(workList, model, p.get(i), small);
                                assertSamePollOf(model, workList, at);
                            }
                            fanOut(workList, model, p.get(0), first);
                            for (int i = 40; i < 55; ++i) {
                                add(workList, model, p.get(i), small);
                            }
                            fanOut(workList, model, p.get(1), second);
                            fanOut(workList, model, p.get(2), second);
                        }
                        case "sharedThenGrown" -> {
                            // the ring doubles while its slots share the words
                            fanOut(workList, model, p.get(0), first);
                            workList.endFanOut();
                            fanOut(workList, model, p.get(1), second);
                            fanOut(workList, model, p.get(2), second);
                            for (int i = 40; i < 60; ++i) {
                                add(workList, model, p.get(i), small);
                            }
                        }
                        case "baseEntry" -> {
                            add(workList, model, p.get(0), small);
                            fanOut(workList, model, p.get(0), first);
                            assertEquals(1, workList.overlays(), at);
                            workList.endFanOut();
                            add(workList, model, p.get(1), even);
                            fanOut(workList, model, p.get(2), second);
                            shares = 2;
                        }
                        case "entryBase" -> {
                            add(workList, model, p.get(0), even);
                            add(workList, model, p.get(1), small);
                            fanOut(workList, model, p.get(1), first);
                            assertEquals(1, workList.overlays(), at);
                            fanOut(workList, model, p.get(2), first);
                        }
                        case "baseFan" -> {
                            add(workList, model, p.get(0), small);
                            fanOut(workList, model, p.get(0), first);
                            fanOut(workList, model, p.get(1), second);
                            fanOut(workList, model, p.get(2), second);
                        }
                        case "fanBase" -> {
                            // the fan-out entry owned the words until the base took them
                            fanOut(workList, model, p.get(0), first);
                            add(workList, model, p.get(1), small);
                            fanOut(workList, model, p.get(1), second);
                            assertEquals(1, workList.overlays(), at);
                            fanOut(workList, model, p.get(2), second);
                        }
                        case "baseBase" -> {
                            add(workList, model, p.get(0), small);
                            add(workList, model, p.get(1), small);
                            fanOut(workList, model, p.get(0), first);
                            fanOut(workList, model, p.get(1), second);
                            assertEquals(2, workList.overlays(), at);
                            // the same base: an unchanged merge, no flattening
                            fanOut(workList, model, p.get(1), first);
                            assertEquals(0, workList.overlayFlattenings(), at);
                            fanOut(workList, model, p.get(2), first);
                        }
                        case "sourceOfBase" -> {
                            fanOut(workList, model, p.get(0), first);
                            add(workList, model, p.get(1), small);
                            fanOut(workList, model, p.get(1), first);
                            fanOut(workList, model, p.get(2), second);
                        }
                        case "takenOverlay" -> {
                            add(workList, model, p.get(3), small);
                            add(workList, model, p.get(0), even);
                            fanOut(workList, model, p.get(3), first);
                            Map.Entry<Pointer, PointsToSet> expected = model.poll();
                            assertSame(expected.getKey(), workList.pollPointer(), at);
                            PointsToSet taken = workList.takePolledDelta();
                            assertSameOrder(expected.getValue(), taken, at);
                            fanOut(workList, model, p.get(1), taken);
                            assertEquals(1, workList.overlayEntries(), at);
                            fanOut(workList, model, p.get(2), taken);
                        }
                        default -> {
                            // more sources than one fan-out keeps
                            for (int i = 0; i < 12; ++i) {
                                fanOut(workList, model, p.get(i), even.copy());
                            }
                            holders = new int[]{0, 11, 5};
                            shares = 11;
                        }
                    }
                    if (!open) {
                        workList.endFanOut();
                    }
                    assertEquals(shares, workList.equalShares(), at);
                    assertEquals(inPlace, workList.packedInPlaceMerges(), at);
                    int a = order / 2;
                    int b = (a + 1 + order % 2) % 3;
                    int[] mergeOrder = {holders[a], holders[b], holders[3 - a - b]};
                    for (int i = 0; i < 3; ++i) {
                        add(workList, model, p.get(mergeOrder[i]), late.get(i));
                    }
                    if (open) {
                        // the sources kept hold what they held when they were stored
                        fanOut(workList, model, p.get(60), first);
                        fanOut(workList, model, p.get(61), second);
                        workList.endFanOut();
                    }
                    // an entry after the merges finds the words, or stores its own
                    add(workList, model, p.get(62), even);
                    for (int i = 0; i < 3; ++i) {
                        // and a second merge into each, the unions' owner included
                        add(workList, model, p.get(mergeOrder[2 - i]), late.get(i));
                    }
                    while (!model.isEmpty()) {
                        assertSamePollOf(model, workList, at);
                    }
                    assertTrue(workList.isEmpty(), at);
                    assertEquals(0, workList.equalKeptBytes(), at);
                }
            }
        }
    }

    /**
     * New fan-out entries that take equal words are counted apart where the
     * slot those words were stored in holds them no more, or where there was
     * none. Other shares are not.
     */
    @Test
    void sharesOfWordsTheirSlotLostAreCounted() {
        CSObj[] objs = TestElements.objects(48_000);
        PointsToSetFactory f = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet even = everyThirtySecond(f, objs);
        PointsToSet small = only(f, objs[16]);
        long bytes = (long) f.packedLargeLength(even) * Long.BYTES;
        List<Pointer> p = pointersUpTo(8);

        WorkList workList = new WorkList(f, true);
        workList.addFanOutEntry(p.get(0), even.copy());
        assertUnheld(0, 0, workList);
        workList.addFanOutEntry(p.get(1), even.copy());
        workList.endFanOut();
        // the slot of pointer 0 held the words
        assertEquals(1, workList.equalShares());
        assertUnheld(0, 0, workList);
        assertSame(p.get(0), workList.pollPointer());
        workList.takePolledDelta();
        workList.addFanOutEntry(p.get(2), even.copy());
        assertUnheld(1, bytes, workList);
        // neither a single entry, nor a base, nor a further target
        workList.addFanOutEntry(p.get(3), only(f, objs[17]));
        workList.endFanOut();
        workList.addEntry(p.get(4), even);
        workList.addFanOutEntry(p.get(3), even.copy());
        assertEquals(1, workList.overlays());
        assertEquals(4, workList.equalShares());
        assertUnheld(1, bytes, workList);
        workList.endFanOut();
        PointsToSet last = even.copy();
        workList.addFanOutEntry(p.get(5), last);
        assertUnheld(2, 2 * bytes, workList);
        workList.addFanOutEntry(p.get(6), last);
        assertUnheld(2, 2 * bytes, workList);
        assertTrue(workList.countersLine().contains(" unheld_fan_shares=2"
                + " unheld_fan_share_bytes=" + 2 * bytes));

        // the slot holds other words: a union, after a share flagged it
        workList = new WorkList(f, true);
        workList.addEntry(p.get(0), even);
        workList.addEntry(p.get(1), even);
        workList.addEntry(p.get(0), only(f, objs[1]));
        workList.addFanOutEntry(p.get(2), even.copy());
        assertUnheld(1, bytes, workList);

        // words first stored as a base have no slot
        workList = new WorkList(f, true);
        workList.addEntry(p.get(0), small);
        workList.addFanOutEntry(p.get(0), even.copy());
        workList.endFanOut();
        assertUnheld(0, 0, workList);
        workList.addFanOutEntry(p.get(1), even.copy());
        assertUnheld(1, bytes, workList);

        // a miss after a share of lost words, and a small delta
        workList.addFanOutEntry(p.get(2), only(f, objs[1]));
        PointsToSet other = even.copy();
        other.addObject(objs[1]);
        workList.addFanOutEntry(p.get(3), other);
        assertEquals(1, workList.equalShares());
        assertUnheld(1, bytes, workList);
    }

    private static void assertUnheld(long shares, long bytes, WorkList workList) {
        assertEquals(shares, workList.unheldFanShares());
        assertEquals(bytes, workList.unheldFanShareBytes());
    }

    /**
     * Small words, and every delta without packing, are not compared: each
     * fan-out source keeps its own, merged into in place.
     */
    @Test
    void fanOutDeltasBelowTheBoundAndUnpackedOnesStayOwn() {
        CSObj[] objs = TestElements.objects(48_000);
        PointsToSetFactory f = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet few = f.make();
        for (int i = 0; i < 64; ++i) {
            few.addObject(objs[i * 2]);
        }
        for (boolean packLarge : new boolean[]{true, false}) {
            String at = "packLarge " + packLarge;
            WorkList workList = new WorkList(f, packLarge);
            CopyingWorkList model = new CopyingWorkList();
            PointsToSet large = packLarge ? few : everyThirtySecond(f, objs);
            List<Pointer> p = pointersUpTo(4);
            for (int i = 0; i < 4; ++i) {
                fanOut(workList, model, p.get(i), large.copy());
                workList.endFanOut();
            }
            assertEquals(0, workList.equalShares(), at);
            assertEquals(0, workList.equalKeptBytes(), at);
            for (int i = 0; i < 4; ++i) {
                add(workList, model, p.get(i), only(f, objs[1 + 2 * i]));
            }
            assertEquals(packLarge ? 4 : 0, workList.packedInPlaceMerges(), at);
            while (!model.isEmpty()) {
                assertSamePollOf(model, workList, at);
            }
        }
    }

    /**
     * Bases that became equal through the table are one base: the overlay
     * that travels on adds only its extra to an overlay another fan-out made.
     */
    @Test
    void equalBasesTakeOnlyTheExtraOfATravellingOverlay() {
        CSObj[] objs = TestElements.objects(48_000);
        PointsToSetFactory f = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet even = everyThirtySecond(f, objs);
        List<Pointer> p = pointersUpTo(4);
        WorkList workList = new WorkList(f, true);
        CopyingWorkList model = new CopyingWorkList();
        add(workList, model, p.get(3), only(f, objs[16]));
        add(workList, model, p.get(0), only(f, objs[17]));
        fanOut(workList, model, p.get(3), even.copy());
        workList.endFanOut();
        fanOut(workList, model, p.get(0), even.copy());
        workList.endFanOut();
        assertEquals(2, workList.overlays());
        assertEquals(1, workList.equalShares());
        Map.Entry<Pointer, PointsToSet> expected = model.poll();
        assertSame(p.get(3), expected.getKey());
        assertSame(p.get(3), workList.pollPointer());
        PointsToSet taken = workList.takePolledDelta();
        assertSameOrder(expected.getValue(), taken, "p3");
        fanOut(workList, model, p.get(0), taken);
        workList.endFanOut();
        assertEquals(1, workList.overlayBaseMerges());
        assertEquals(0, workList.overlayFlattenings());
        PointsToSet all = even.copy();
        all.addObject(objs[16]);
        all.addObject(objs[17]);
        assertSame(p.get(0), workList.pollPointer());
        assertSameOrder(all, workList.takePolledDelta(), "p0");
        assertTrue(workList.isEmpty());
    }

    /**
     * Words are looked up from 512 on: 56 full blocks are 56 headers and 448
     * words, and one more block has a header and 6 or 7 words.
     */
    @Test
    void equalWordsAreLookedUpFromTheBoundOn() {
        CSObj[] objs = TestElements.objects(30_000);
        PointsToSetFactory f = new PointsToSetFactory(TestElements.indexer(objs));
        for (int lastWords : new int[]{6, 7}) {
            PointsToSet set = f.make();
            for (int w = 0; w < 56 * 8 + lastWords; ++w) {
                set.addObject(objs[w * 64]);
            }
            assertEquals(505 + lastWords, f.packedLargeLength(set));
            for (String path : List.of("entry", "fanOut", "base")) {
                String at = path + " " + lastWords;
                List<Pointer> p = pointersUpTo(2);
                WorkList workList = new WorkList(f, true);
                CopyingWorkList model = new CopyingWorkList();
                for (Pointer pointer : p) {
                    switch (path) {
                        case "entry" -> add(workList, model, pointer, set.copy());
                        case "fanOut" -> fanOut(workList, model, pointer, set.copy());
                        default -> {
                            add(workList, model, pointer, only(f, objs[1]));
                            fanOut(workList, model, pointer, set.copy());
                        }
                    }
                    workList.endFanOut();
                }
                assertEquals(path.equals("base") ? 2 : 0, workList.overlayBaseStores(), at);
                assertEquals(lastWords == 7 ? 1 : 0, workList.equalShares(), at);
                assertEquals(lastWords == 7, workList.equalKeptBytes() > 0, at);
                for (Pointer pointer : p) {
                    add(workList, model, pointer, only(f, objs[2]));
                }
                while (!model.isEmpty()) {
                    assertSamePollOf(model, workList, at);
                }
            }
        }
    }

    /**
     * Random fan-outs of a few fresh sets with equal contents, with single
     * entries between their targets, overlays, cold packing, polls that
     * empty the list, and deltas that travel on: equal words meet often and
     * merges in place follow. A delta handed out is never written.
     */
    @Test
    void randomEqualFanOutsMatchTheCopyingWorkList() {
        int objects = 48_000;
        CSObj[] objs = TestElements.objects(objects);
        PointsToSetFactory f = new PointsToSetFactory(TestElements.indexer(objs));
        Random random = new Random(31);
        PointsToSet[] contents = new PointsToSet[16];
        for (int s = 0; s < contents.length; ++s) {
            contents[s] = f.make();
            boolean large = s < 3;
            // the same words for all: merges can go in place
            for (int i = large ? s : 0; i < (large ? objects : 2); i += large ? 32 : 1) {
                contents[s].addObject(objs[large ? i : random.nextInt(objects)]);
            }
        }
        for (int window : new int[]{0, 2}) {
            WorkList workList = new WorkList(f, true, false, window);
            CopyingWorkList model = new CopyingWorkList();
            List<Pointer> p = pointersUpTo(60);
            int steps = 2_500;
            int emptied = 0;
            // words shared by a new fan-out entry, by an overlay's new base
            int[] shared = new int[2];
            for (int step = 0; step < steps || !model.isEmpty(); ++step) {
                String at = "window " + window + " step " + step;
                // few pointers for a while, so that the list runs empty, then many
                int range = step / 200 % 2 == 0 ? 6 : 60;
                int action = step < steps && step % 100 >= 12 ? random.nextInt(8) : 7;
                if (action < 2) {
                    add(workList, model, p.get(random.nextInt(range)),
                            contents[random.nextInt(contents.length)]);
                } else if (action < 5) {
                    PointsToSet[] sources = new PointsToSet[1 + random.nextInt(3)];
                    for (int i = 0; i < sources.length; ++i) {
                        int s = random.nextInt(3) == 0
                                ? random.nextInt(contents.length) : random.nextInt(2);
                        sources[i] = contents[s].copy();
                        if (s < 3 && random.nextInt(8) == 0) {
                            packStored(sources[i]);
                        }
                    }
                    fanOutRandomly(workList, model, p, random, range, sources, contents,
                            shared);
                } else if (!model.isEmpty()) {
                    workList.packColdDeltas();
                    Map.Entry<Pointer, PointsToSet> expected = model.poll();
                    assertSame(expected.getKey(), workList.pollPointer(), at);
                    PointsToSet taken = workList.takePolledDelta();
                    assertSameOrder(expected.getValue(), taken, at);
                    assertEquals(f.isLarge(expected.getValue()), f.isLarge(taken), at);
                    if (action < 7) {
                        fanOutRandomly(workList, model, p, random, range,
                                new PointsToSet[]{taken}, contents, shared);
                    }
                    assertSameOrder(expected.getValue(), taken, at + ": handed out");
                    emptied += model.isEmpty() ? 1 : 0;
                }
            }
            assertTrue(workList.isEmpty());
            assertEquals(model.newEntries, workList.newEntries());
            assertEquals(model.mergedEntries, workList.mergedEntries());
            assertEquals(0, workList.equalKeptBytes());
            assertTrue(workList.equalShares() > 100, "equal shares: " + workList.equalShares());
            assertTrue(workList.packedInPlaceMerges() > 20,
                    "in place: " + workList.packedInPlaceMerges());
            assertTrue(workList.packedUnionMerges() > 100,
                    "unions: " + workList.packedUnionMerges());
            assertTrue(workList.overlays() > 20, "overlays: " + workList.overlays());
            // neither is counted where fan-outs do not look up equal words
            assertTrue(shared[0] > 20, "words shared by fan-out entries: " + shared[0]);
            assertTrue(shared[1] > 20, "words shared by overlay bases: " + shared[1]);
            assertTrue(emptied > 1, "the list ran empty only at the end");
        }
    }

    /**
     * Fans the sources out to a few random pointers, with single entries of
     * {@code contents} among them. Counts in {@code shared} the fan-out
     * entries that took equal words: new ones, and those that only made an
     * overlay, whose base took them.
     */
    private static void fanOutRandomly(WorkList workList, CopyingWorkList model, List<Pointer> p,
                                       Random random, int range, PointsToSet[] sources,
                                       PointsToSet[] contents, int[] shared) {
        int targets = 1 + random.nextInt(4);
        for (int i = 0; i < targets; ++i) {
            long shares = workList.equalShares();
            long entries = workList.newEntries();
            long bases = workList.overlayBaseStores();
            long flattenings = workList.overlayFlattenings();
            fanOut(workList, model, p.get(random.nextInt(range)),
                    sources[random.nextInt(sources.length)]);
            if (workList.equalShares() != shares) {
                if (workList.newEntries() != entries) {
                    ++shared[0];
                } else if (workList.overlayBaseStores() != bases
                        && workList.overlayFlattenings() == flattenings) {
                    ++shared[1];
                }
            }
            if (random.nextInt(4) == 0) {
                add(workList, model, p.get(random.nextInt(range)),
                        contents[random.nextInt(contents.length)]);
            }
        }
        workList.endFanOut();
    }

    private static void fanOut(WorkList workList, CopyingWorkList model, Pointer pointer,
                               PointsToSet pts) {
        workList.addFanOutEntry(pointer, pts);
        model.addEntry(pointer, pts);
    }

    private static List<Pointer> pointersUpTo(int n) {
        List<Pointer> result = new ArrayList<>();
        for (int i = 0; i < n; ++i) {
            result.add(TestElements.pointer(i));
        }
        return result;
    }

    /**
     * @return a large set of 750 non-zero words, each with room for more
     */
    private static PointsToSet everyThirtySecond(PointsToSetFactory f, CSObj[] objs) {
        PointsToSet set = f.make();
        for (int i = 0; i < 48_000; i += 32) {
            set.addObject(objs[i]);
        }
        return set;
    }

    private static PointsToSet only(PointsToSetFactory f, CSObj obj) {
        PointsToSet set = f.make();
        set.addObject(obj);
        return set;
    }

    private static void assertSamePollOf(CopyingWorkList model, WorkList workList, String at) {
        Map.Entry<Pointer, PointsToSet> expected = model.poll();
        assertSame(expected.getKey(), workList.pollPointer(), at);
        assertSameOrder(expected.getValue(), workList.takePolledDelta(), at);
    }

    private static long pendingBytes(HeapOwnerCensus census) {
        return census.sum(HeapOwnerCensus.PENDING_SET, HeapOwnerCensus.PENDING_PACKED + 1,
                HeapOwnerCensus.BYTES);
    }

    /**
     * Compares the iteration of two sets without collecting either.
     */
    private static void assertSameOrder(PointsToSet expected, PointsToSet actual, String at) {
        assertEquals(expected.size(), actual.size(), at);
        var e = expected.iterator();
        var a = actual.iterator();
        while (e.hasNext()) {
            assertSame(e.next(), a.next(), at);
        }
        assertFalse(a.hasNext(), at);
    }

    private static PointsToSet setOf(CSObj obj) {
        PointsToSet set = factory.make();
        set.addObject(obj);
        return set;
    }

    private static void add(WorkList workList, CopyingWorkList model, Pointer pointer,
                            PointsToSet pts) {
        workList.addEntry(pointer, pts);
        model.addEntry(pointer, pts);
    }

    @Test
    void randomFanOutsMatchTheCopyingWorkList() {
        assertFanOutsMatch(factory, true);
    }

    @Test
    void randomFanOutsWithoutPackingMatchTheCopyingWorkList() {
        assertFanOutsMatch(factory, false);
    }

    /**
     * Cold windows with fan-outs: deltas that fan-out targets share, and
     * merged deltas packed again after each fan-out, keep the poll order,
     * the contents and the iteration order of every polled delta.
     */
    @Test
    void randomFanOutsWithColdPackingMatchTheCopyingWorkList() {
        for (int window : new int[]{1, 3}) {
            assertTrue(assertFanOutsMatch(factory, true, window) > 100, "window " + window);
            assertTrue(assertFanOutsMatch(factory, false, window) > 100, "window " + window);
        }
    }

    /**
     * Cold deltas are packed only between fan-outs: inside an open fan-out
     * the work list refuses, after its end it packs.
     */
    @Test
    void coldDeltasAreNotPackedDuringAFanOut() {
        Pointer a = pointers.get(0);
        Pointer b = pointers.get(1);
        Pointer c = pointers.get(2);
        PointsToSet small = factory.make();
        small.addObject(objects.get(0));
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        WorkList workList = new WorkList(factory, true, 1);
        workList.addEntry(a, small);
        workList.addEntry(a, large);
        // b holds a set: its merges change the set and are cold-window merges
        workList.addEntry(b, small);
        workList.addFanOutEntry(b, large);
        workList.addFanOutEntry(c, large);
        assertThrows(IllegalStateException.class, workList::packColdDeltas);
        PointsToSet adding = factory.make();
        adding.addObject(lowest);
        workList.addEntry(b, adding);
        workList.endFanOut();
        workList.packColdDeltas();
        assertEquals(1, workList.coldPacks(), "a's merge left the window by b's merge");
        PointsToSet withLowest = large.copy();
        withLowest.addObject(lowest);
        for (Pointer expected : List.of(a, b, c)) {
            assertSame(expected, workList.pollPointer());
            assertEquals(order(expected == b ? withLowest : large),
                    order(workList.takePolledDelta()));
        }
        assertEquals(1, workList.coldUnpacks());
        assertTrue(workList.isEmpty());
    }

    private static void assertFanOutsMatch(PointsToSetFactory factory, boolean packLarge) {
        assertFanOutsMatch(factory, packLarge, 0);
    }

    /**
     * Random fan-outs of a few sets to random pointers, with plain entries
     * among them (as a transfer that adds work does), polls between the
     * fan-outs and the callers' sets changed after each fan-out; with a
     * cold window, cold deltas are packed after some fan-outs.
     *
     * @return the cold packs of all seeds
     */
    private static long assertFanOutsMatch(PointsToSetFactory factory, boolean packLarge,
            int coldWindow) {
        long shared = 0;
        long copies = 0;
        long coldPacks = 0;
        long coldUnpacks = 0;
        long packedUnchanged = 0;
        long packedInPlace = 0;
        long packedUnion = 0;
        for (int seed = 0; seed < 300; ++seed) {
            Random random = new Random(seed);
            WorkList workList = new WorkList(factory, packLarge, coldWindow);
            CopyingWorkList model = new CopyingWorkList();
            int range = Math.min(pointers.size(), 4 + random.nextInt(40));
            int steps = 20 + random.nextInt(120);
            for (int step = 0; step < steps; ++step) {
                if (random.nextInt(10) < 6) {
                    List<PointsToSet> sources = new ArrayList<>();
                    // up to more sources than one fan-out keeps for reuse
                    int sourceCount = 1 + random.nextInt(10);
                    for (int i = 0; i < sourceCount; ++i) {
                        sources.add(randomSet(factory, random));
                    }
                    int targets = 1 + random.nextInt(12);
                    for (int t = 0; t < targets; ++t) {
                        Pointer pointer = pointers.get(random.nextInt(range));
                        if (random.nextInt(8) == 0) {
                            PointsToSet extra = randomSet(factory, random);
                            workList.addEntry(pointer, extra);
                            model.addEntry(pointer, extra);
                        } else {
                            PointsToSet source = sources.get(random.nextInt(sourceCount));
                            workList.addFanOutEntry(pointer, source);
                            model.addEntry(pointer, source);
                        }
                    }
                    workList.endFanOut();
                    if (coldWindow > 0 && random.nextBoolean()) {
                        // the solver's safe point: no fan-out open, no delta read
                        workList.packColdDeltas();
                    }
                    for (PointsToSet source : sources) {
                        if (random.nextBoolean()) {
                            source.addObject(objects.get(random.nextInt(objects.size())));
                        }
                    }
                } else {
                    int polls = random.nextInt(4);
                    for (int i = 0; i < polls && !model.isEmpty(); ++i) {
                        assertSamePoll(model, workList, seed + "/" + step);
                    }
                }
            }
            while (!model.isEmpty()) {
                assertSamePoll(model, workList, seed + "/drain");
            }
            assertTrue(workList.isEmpty());
            assertEquals(model.newEntries, workList.newEntries(), "seed " + seed);
            assertEquals(model.mergedEntries, workList.mergedEntries(), "seed " + seed);
            assertEquals(model.peak, workList.pendingPeak(), "seed " + seed);
            if (!packLarge && coldWindow == 0) {
                assertEquals(0, workList.packs() + workList.unpacks(), "seed " + seed);
            }
            shared += workList.sharedEntries();
            copies += workList.sharedCopies();
            coldPacks += workList.coldPacks();
            coldUnpacks += workList.coldUnpacks();
            packedUnchanged += workList.packedUnchangedMerges();
            packedInPlace += workList.packedInPlaceMerges();
            packedUnion += workList.packedUnionMerges();
        }
        if (packLarge || coldWindow > 0) {
            // unchanged and changing merges answered on packed words
            assertTrue(packedUnchanged > 100, "packed unchanged merges: " + packedUnchanged);
            // the scripted tests take each of the two forms on its own
            assertTrue(packedInPlace + packedUnion > 10,
                    "packed changing merges: " + packedInPlace + " + " + packedUnion);
        } else {
            assertEquals(0, packedUnchanged + packedInPlace + packedUnion);
        }
        assertTrue(shared > 1000, "shared entries: " + shared);
        assertTrue(copies > 100, "shared copies: " + copies);
        if (coldWindow > 0) {
            assertTrue(coldUnpacks > 100, "cold unpacks: " + coldUnpacks);
        }
        return coldPacks;
    }

    @Test
    void unpackedRunNeitherPacksNorUnpacks() {
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        WorkList workList = new WorkList(factory, false);
        workList.addEntry(pointers.get(0), large);
        workList.addEntry(pointers.get(1), large);
        workList.pollPointer();
        workList.takePolledDelta();
        assertEquals(0, workList.packs());
        assertEquals(0, workList.unpacks());
        WorkList packing = new WorkList(factory, true);
        packing.addEntry(pointers.get(0), large);
        packing.addEntry(pointers.get(1), large);
        packing.pollPointer();
        packing.takePolledDelta();
        assertEquals(2, packing.packs());
        assertEquals(1, packing.unpacks());
    }

    @Test
    void emptyPollsAndDoubleTakesThrow() {
        WorkList workList = new WorkList(factory, true);
        assertThrows(NoSuchElementException.class, workList::pollPointer);
        assertThrows(NoSuchElementException.class, workList::pollCallEdge);
        assertThrows(IllegalStateException.class, workList::takePolledDelta);
        PointsToSet small = factory.make();
        small.addObject(objects.get(0));
        workList.addEntry(pointers.get(0), small);
        workList.pollPointer();
        workList.takePolledDelta();
        assertThrows(IllegalStateException.class, workList::takePolledDelta);
        workList.addEntry(pointers.get(0), small);
        workList.addEntry(pointers.get(1), small);
        workList.pollPointer();
        assertThrows(IllegalStateException.class, workList::pollPointer);
    }

    /**
     * The same sequences with the objects indexed far apart: a large delta
     * then spans several areas and blocks, near the largest index too.
     */
    @Test
    void multiAreaSequencesMatchTheCopyingWorkList() {
        assertSequencesMatch(farFactory, true, 12);
        PointsToSet all = farFactory.make();
        objects.forEach(all::addObject);
        long[] words = farFactory.toPackedLarge(all);
        assertNotNull(words);
        // one header per block and one word per non-zero word
        Set<Integer> blocks = Sets.newSet();
        Set<Integer> nonZeroWords = Sets.newSet();
        objects.forEach(o -> {
            blocks.add(farIndexer.getIndex(o) >>> 9);
            nonZeroWords.add(farIndexer.getIndex(o) >>> 6);
        });
        assertTrue(blocks.size() > objects.size() / 2, "blocks: " + blocks.size());
        assertEquals(blocks.size() + nonZeroWords.size(), words.length);
        assertEquals(order(all), order(farFactory.ofPackedLarge(words)));
    }

    /**
     * @return the largest number of pointers pending at once over all seeds.
     */
    private static int assertSequencesMatch(
            PointsToSetFactory factory, boolean packLarge, int pointerRange) {
        return assertSequencesMatch(factory, packLarge, pointerRange, 0);
    }

    /**
     * Cold windows: merged deltas packed again between polls keep the poll
     * order, the contents, the iteration order and the form of every
     * polled delta.
     */
    @Test
    void randomSequencesWithColdPackingMatchTheCopyingWorkList() {
        for (int window : new int[]{1, 2, 5}) {
            assertSequencesMatch(factory, true, 12, window);
            assertSequencesMatch(factory, false, 12, window);
        }
        assertSequencesMatch(factory, true, pointers.size(), 3);
        assertSequencesMatch(farFactory, true, 12, 1);
    }

    /**
     * A merged delta that leaves the cold window without a later merge is
     * held as packed words, which later merges keep packed and the poll
     * restores; one merged again keeps its set; a polled pointer's entry is
     * dropped.
     */
    @Test
    void coldWindowPacksMergedDeltasThatWaitWithoutAMerge() {
        Pointer a = pointers.get(0);
        Pointer b = pointers.get(1);
        Pointer c = pointers.get(2);
        PointsToSet small = factory.make();
        small.addObject(objects.get(0));
        PointsToSet large = factory.make();
        objects.forEach(large::addObject);
        WorkList workList = new WorkList(factory, true, 1);
        workList.addEntry(a, small);
        workList.addEntry(b, small);
        workList.addEntry(c, large);
        workList.addEntry(a, large);
        workList.addEntry(b, large);
        workList.addEntry(a, small);
        // window 1: b's merge left the window by a's later merge; a is the newest
        workList.packColdDeltas();
        assertEquals(1, workList.coldPacks());
        assertEquals(0, workList.coldUnpacks());
        long[] words = factory.toPackedLarge(large);
        assertNotNull(words);
        assertEquals(words.length * Long.BYTES, workList.coldPackedBytes());
        workList.packColdDeltas();
        assertEquals(1, workList.coldPacks(), "a drained window packs nothing more");
        // b's next merge that adds an object restores its words and counts the restore
        PointsToSet adding = factory.make();
        adding.addObject(lowest);
        PointsToSet withLowest = large.copy();
        withLowest.addObject(lowest);
        workList.addEntry(b, small);
        assertEquals(0, workList.coldUnpacks(), "a merge that adds nothing keeps b packed");
        workList.addEntry(b, adding);
        assertEquals(0, workList.coldUnpacks(), "a merge that adds an object keeps b packed");
        assertEquals(1, workList.packedInPlaceMerges() + workList.packedUnionMerges());
        assertSame(a, workList.pollPointer());
        assertEquals(order(large), order(workList.takePolledDelta()));
        // a was polled, its entry is dropped; b and c stay packed through their merges
        workList.packColdDeltas();
        assertEquals(1, workList.coldPacks());
        workList.addEntry(c, adding);
        workList.packColdDeltas();
        assertEquals(1, workList.coldPacks(), "c's packed delta needs no cold pack");
        assertEquals(2, workList.packedInPlaceMerges() + workList.packedUnionMerges());
        assertSame(b, workList.pollPointer());
        assertEquals(order(withLowest), order(workList.takePolledDelta()));
        assertEquals(1, workList.coldUnpacks(), "the poll restores b's cold-packed delta");
        assertSame(c, workList.pollPointer());
        assertEquals(order(withLowest), order(workList.takePolledDelta()));
        assertTrue(workList.isEmpty());
        assertTrue(workList.countersLine().endsWith(" cold_packs=1 cold_packed_bytes="
                + words.length * Long.BYTES + " cold_unpacks=1"),
                workList.countersLine());
        assertFalse(new WorkList(factory, true).countersLine().contains("cold"));
    }

    /**
     * The cold window hands over a pointer once its newest entry leaves the
     * window, never for an older entry of a pointer written again, never
     * after {@link ColdSetQueue#forget}, and only in a drain.
     */
    @Test
    void coldSetQueueHandsOverPointersWhoseNewestEntryLeft() {
        Pointer a = pointers.get(0);
        Pointer b = pointers.get(1);
        Pointer c = pointers.get(2);
        Pointer d = pointers.get(3);
        ColdSetQueue queue = new ColdSetQueue(2);
        List<Pointer> handed = new ArrayList<>();
        queue.touch(a);
        queue.touch(b);
        queue.touch(a);
        queue.touch(c);
        queue.touch(d);
        assertEquals(5, queue.size(), "entries leave only in a drain");
        queue.forget(d);
        queue.drain(handed::add);
        // a's first entry is stale, b left live, a's second entry left live; c and d stay
        assertEquals(List.of(b, a), handed);
        assertEquals(2, queue.size());
        queue.touch(b);
        queue.drain(handed::add);
        assertEquals(List.of(b, a, c), handed, "d was forgotten");
        queue.drain(handed::add);
        assertEquals(List.of(b, a, c), handed);
        // the ring grows past its initial capacity and keeps the order
        assertTrue(pointers.size() > 20, "too few pointers: " + pointers.size());
        ColdSetQueue grown = new ColdSetQueue(1);
        List<Pointer> order = new ArrayList<>();
        for (int i = 0; i < 20; ++i) {
            grown.touch(pointers.get(i));
        }
        grown.drain(order::add);
        assertEquals(pointers.subList(0, 19), order);
        assertEquals(1, grown.size());
        assertThrows(IllegalArgumentException.class, () -> new ColdSetQueue(0));
    }

    /**
     * Writes of the same few pointers between two drains do not grow the
     * ring: its room follows the pointers, not the writes. No pointer is
     * lost by it: a drain hands over the pointers in the order of their
     * newest writes, all but at most the newest ones of the window.
     */
    @Test
    void coldSetQueueGrowsWithThePointersNotWithTheWrites() {
        assertTrue(pointers.size() > 40, "too few pointers: " + pointers.size());
        for (int seed = 0; seed < 50; ++seed) {
            Random random = new Random(seed);
            int range = 2 + random.nextInt(38);
            ColdSetQueue queue = new ColdSetQueue(3);
            LinkedHashSet<Pointer> newest = new LinkedHashSet<>();
            for (int round = 0; round < 5; ++round) {
                for (int write = 0; write < 5000; ++write) {
                    Pointer pointer = pointers.get(random.nextInt(range));
                    newest.remove(pointer);
                    if (random.nextInt(20) == 0) {
                        queue.forget(pointer);
                    } else {
                        queue.touch(pointer);
                        newest.add(pointer);
                    }
                    assertTrue(queue.capacity() <= Math.max(16, 4 * range),
                            range + " pointers, room for " + queue.capacity());
                }
                List<Pointer> handed = new ArrayList<>();
                queue.drain(handed::add);
                List<Pointer> expected = new ArrayList<>(newest);
                assertTrue(handed.size() >= expected.size() - 3, "handed " + handed.size());
                assertEquals(expected.subList(0, handed.size()), handed);
                handed.forEach(newest::remove);
            }
        }
    }

    private static int assertSequencesMatch(PointsToSetFactory factory,
            boolean packLarge, int pointerRange, int coldWindow) {
        int maxPeak = 0;
        long byReference = 0;
        long copied = 0;
        long coldPacks = 0;
        long coldUnpacks = 0;
        long packedUnchanged = 0;
        long packedInPlace = 0;
        long packedUnion = 0;
        for (int seed = 0; seed < 300; ++seed) {
            Random random = new Random(seed);
            WorkList workList = new WorkList(factory, packLarge, coldWindow);
            CopyingWorkList model = new CopyingWorkList();
            int steps = 50 + random.nextInt(400);
            for (int step = 0; step < steps; ++step) {
                if (random.nextInt(4) == 0) {
                    // the solver's safe point: no fan-out open, no delta read
                    workList.packColdDeltas();
                }
                if (random.nextInt(10) < 7) {
                    Pointer pointer = pointers.get(
                            random.nextInt(Math.min(pointers.size(), pointerRange)));
                    PointsToSet delta = randomSet(factory, random);
                    workList.addEntry(pointer, delta);
                    model.addEntry(pointer, delta);
                    if (random.nextBoolean()) {
                        // the caller may change its set after adding it
                        delta.addObject(objects.get(random.nextInt(objects.size())));
                    }
                } else if (!model.isEmpty()) {
                    assertSamePoll(model, workList, seed + "/" + step);
                }
                assertEquals(model.isEmpty(), workList.isEmpty(), seed + "/" + step);
            }
            while (!model.isEmpty()) {
                assertSamePoll(model, workList, seed + "/drain");
            }
            assertTrue(workList.isEmpty());
            assertEquals(model.newEntries, workList.newEntries(), "seed " + seed);
            assertEquals(model.mergedEntries, workList.mergedEntries(), "seed " + seed);
            assertEquals(model.peak, workList.pendingPeak(), "seed " + seed);
            if (!packLarge && coldWindow == 0) {
                assertEquals(0, workList.packs() + workList.unpacks(), "seed " + seed);
            }
            if (coldWindow == 0) {
                assertEquals(0, workList.coldPacks(), "seed " + seed);
            }
            maxPeak = Math.max(maxPeak, workList.pendingPeak());
            byReference += workList.packedByReference();
            copied += workList.packs() - workList.packedByReference();
            coldPacks += workList.coldPacks();
            coldUnpacks += workList.coldUnpacks();
            packedUnchanged += workList.packedUnchangedMerges();
            packedInPlace += workList.packedInPlaceMerges();
            packedUnion += workList.packedUnionMerges();
        }
        if (packLarge || coldWindow > 0) {
            // unchanged and changing merges answered on packed words
            assertTrue(packedUnchanged > 100, "packed unchanged merges: " + packedUnchanged);
            // the scripted tests take each of the two forms on its own
            assertTrue(packedInPlace + packedUnion > 10,
                    "packed changing merges: " + packedInPlace + " + " + packedUnion);
        } else {
            assertEquals(0, packedUnchanged + packedInPlace + packedUnion);
        }
        if (coldWindow > 0) {
            // merged deltas packed again, and some of them restored by a merge or poll
            assertTrue(coldPacks > 100, "cold packs: " + coldPacks);
            assertTrue(coldUnpacks > 100, "cold unpacks: " + coldUnpacks);
        }
        if (packLarge) {
            // both kinds of packs: packed sets taken by reference, others copied
            assertTrue(byReference > 100, "packs by reference: " + byReference);
            assertTrue(copied > 100, "packs by copy: " + copied);
        }
        return maxPeak;
    }

    @Test
    void onlyLargeSetsArePacked() {
        Random random = new Random(1);
        int packed = 0;
        for (int i = 0; i < 200; ++i) {
            PointsToSet set = randomSet(factory, random);
            List<CSObj> before = order(set);
            long[] words = factory.toPackedLarge(set);
            assertEquals(words != null, formProbe(set).get(0) == lowest, "set " + before);
            if (words != null) {
                ++packed;
                assertEquals(before, order(factory.ofPackedLarge(words)));
            }
        }
        assertTrue(packed > 50, "packed sets: " + packed);
    }

    private static void assertSamePoll(CopyingWorkList model, WorkList workList, String at) {
        Map.Entry<Pointer, PointsToSet> expected = model.poll();
        Pointer actualPointer = workList.pollPointer();
        PointsToSet actualDelta = workList.takePolledDelta();
        assertSame(expected.getKey(), actualPointer, at);
        assertEquals(order(expected.getValue()), order(actualDelta), at);
        assertEquals(formProbe(expected.getValue()), formProbe(actualDelta), at);
        assertEquals(model.entries.size(), workList.pendingPointers(), at);
    }

    private static List<CSObj> order(PointsToSet pts) {
        List<CSObj> order = new ArrayList<>();
        pts.forEach(order::add);
        return order;
    }

    /**
     * Adds the two lowest objects to a copy: a large set sorts them first,
     * a small set appends them in the order they were added.
     */
    private static List<CSObj> formProbe(PointsToSet pts) {
        PointsToSet copy = pts.copy();
        copy.addObject(secondLowest);
        copy.addObject(lowest);
        return order(copy);
    }

    private static PointsToSet randomSet(PointsToSetFactory factory, Random random) {
        PointsToSet set = factory.make();
        int kind = random.nextInt(5);
        if (kind == 0 || kind == 1) {
            // small: at most six objects stay small after the form probe
            int count = random.nextInt(7);
            for (int i = 0; i < count; ++i) {
                set.addObject(objects.get(random.nextInt(objects.size())));
            }
            return set;
        }
        // large: more objects than a small set holds, then some removed
        List<CSObj> shuffled = new ArrayList<>(objects);
        Collections.shuffle(shuffled, random);
        shuffled.forEach(set::addObject);
        if (kind == 4) {
            // large form with few or no objects, as a difference set can be
            Set<CSObj> kept = Sets.newSet(shuffled.subList(0, random.nextInt(4)));
            set.removeIf(o -> !kept.contains(o));
        } else {
            set.removeIf(o -> random.nextInt(10) < 3);
        }
        if (random.nextInt(3) == 0) {
            // stored packed, as a shared set is
            packStored(set);
        }
        return set;
    }

    /**
     * Stores a large set in its packed form, as a points-to set interner
     * does with a set it shares.
     */
    private static void packStored(PointsToSet set) {
        HybridBitSet<?> hybrid = (HybridBitSet<?>) ((DelegatePointsToSet) set).set;
        hybrid.packLarge();
        assertTrue(hybrid.isPackedLarge());
    }

    /**
     * Indexes the two form probe objects 0 and 1, and the other objects in
     * turn far apart in the first areas, an area apart, and just below the
     * largest index.
     */
    private static final class FarIndexer implements Indexer<CSObj> {

        private final Map<CSObj, Integer> indexes = Maps.newMap();

        private final Map<Integer, CSObj> objectsByIndex = Maps.newMap();

        FarIndexer() {
            assertTrue(objects.size() < 20_000, "too many objects: " + objects.size());
            put(lowest, 0);
            put(secondLowest, 1);
            for (int i = 0; i < objects.size(); ++i) {
                int index = switch (i % 3) {
                    case 0 -> 1024 + i * 70_001;
                    case 1 -> (i + 2) << 16;
                    default -> Integer.MAX_VALUE - 1 - i * 1024;
                };
                put(objects.get(i), index);
            }
        }

        private void put(CSObj obj, int index) {
            assertTrue(objectsByIndex.put(index, obj) == null, "index used twice: " + index);
            indexes.put(obj, index);
        }

        @Override
        public int getIndex(CSObj o) {
            return indexes.get(o);
        }

        @Override
        public CSObj getObject(int index) {
            return objectsByIndex.get(index);
        }
    }

    /** The work list as it was: every pending delta a copied points-to set. */
    private static final class CopyingWorkList {

        private final Map<Pointer, PointsToSet> entries = Maps.newLinkedHashMap();

        private long newEntries;

        private long mergedEntries;

        private int peak;

        void addEntry(Pointer pointer, PointsToSet pointsToSet) {
            PointsToSet set = entries.get(pointer);
            if (set != null) {
                set.addAll(pointsToSet);
                ++mergedEntries;
            } else {
                entries.put(pointer, pointsToSet.copy());
                ++newEntries;
                peak = Math.max(peak, entries.size());
            }
        }

        Map.Entry<Pointer, PointsToSet> poll() {
            var it = entries.entrySet().iterator();
            var e = it.next();
            it.remove();
            return e;
        }

        boolean isEmpty() {
            return entries.isEmpty();
        }
    }
}
