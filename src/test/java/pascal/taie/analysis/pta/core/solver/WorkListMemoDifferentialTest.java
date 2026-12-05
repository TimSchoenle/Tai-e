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
import pascal.taie.util.collection.SparseBitSet;

import java.lang.reflect.Field;
import java.util.Arrays;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * A {@link WorkList} with the memo of its containment tests against one
 * without it: after each step of random runs the counters, the ring (flags,
 * forms, contents and which slots share a delta) and the words kept for equal
 * deltas are the same, and so are the polls. Each list has its own sets, equal
 * in contents and form, as a list knows sets by identity.
 */
class WorkListMemoDifferentialTest {

    private static final int OBJECTS = 40_000;

    private static final int POINTERS = 24;

    private static final int SEEDS = 120;

    private static final int STEPS = 40;

    private final CSObj[] objs = TestElements.objects(OBJECTS);

    private final PointsToSetFactory factory =
            new PointsToSetFactory(TestElements.indexer(objs));

    private final Pointer[] pointers = new Pointer[POINTERS];

    /** Two work lists and what each was given, at index 0 with the memo. */
    private final WorkList[] lists = new WorkList[2];

    private final PointsToSet[][] pools = new PointsToSet[2][];

    private final PointsToSet[] taken = new PointsToSet[2];

    private Random random = new Random(0);

    @Test
    void sameListAsWithoutTheMemoWithoutAColdWindow() throws ReflectiveOperationException {
        assertSameLists(0);
    }

    @Test
    void sameListAsWithoutTheMemoWithAColdWindow() throws ReflectiveOperationException {
        assertSameLists(3);
    }

    private void assertSameLists(int window) throws ReflectiveOperationException {
        for (int i = 0; i < POINTERS; ++i) {
            pointers[i] = TestElements.pointer(i);
        }
        PointsToSet[] templates = templates();
        long hits = 0;
        long forgets = 0;
        long overlays = 0;
        long unions = 0;
        long unchanged = 0;
        long equalShares = 0;
        long coldPacks = 0;
        for (int seed = 0; seed < SEEDS; ++seed) {
            random = new Random(seed);
            for (int l = 0; l < 2; ++l) {
                lists[l] = new WorkList(factory, true, true, window, l == 0);
                pools[l] = pool(templates);
            }
            for (int step = 0; step < STEPS; ++step) {
                String at = "window " + window + " seed " + seed + " step " + step;
                randomStep(at);
                assertSameState(at);
            }
            while (!lists[1].isEmpty()) {
                poll("window " + window + " seed " + seed + " end");
                assertSameState("window " + window + " seed " + seed + " end");
            }
            assertTrue(lists[0].isEmpty());
            hits += lists[0].containmentHits();
            forgets += lists[0].containmentForgets();
            overlays += lists[0].overlays();
            unions += lists[0].packedUnionMerges();
            unchanged += lists[0].packedUnchangedMerges();
            equalShares += lists[0].equalShares();
            coldPacks += counter(lists[0], "coldPacks");
            assertEquals(counter(lists[1], "largeTests"), counter(lists[0], "largeTests"));
            assertEquals(0, lists[1].containmentHits());
            assertEquals(0, lists[1].containmentForgets());
        }
        assertTrue(hits >= 1000, "hits: " + hits);
        assertTrue(forgets >= 100, "forgets: " + forgets);
        assertTrue(overlays >= 100, "overlays: " + overlays);
        assertTrue(unions >= 1000, "unions: " + unions);
        assertTrue(unchanged >= 1000, "unchanged: " + unchanged);
        assertTrue(equalShares >= 100, "equal shares: " + equalShares);
        assertEquals(window > 0, coldPacks > 0, "cold packs: " + coldPacks);
    }

    private void randomStep(String at) {
        switch (random.nextInt(8)) {
            case 0, 1 -> {
                // single entries, as the edges of one call give them
                int source = randomSource();
                int n = 1 + random.nextInt(6);
                for (int i = 0; i < n; ++i) {
                    addEntry(random.nextInt(POINTERS), random.nextInt(3) == 0
                            ? randomSource() : source);
                }
            }
            case 2, 3, 4 -> {
                int[] sources = new int[1 + random.nextInt(3)];
                Arrays.setAll(sources, i -> randomSource());
                fanOut(at, sources, false);
            }
            case 5 -> {
                // the caller changes a set between two uses
                int source = randomSource();
                CSObj added = objs[random.nextInt(640)];
                boolean pack = random.nextBoolean();
                for (PointsToSet[] pool : pools) {
                    pool[source].addObject(added);
                    if (pack) {
                        packIfLarge(pool[source]);
                    }
                }
            }
            default -> {
                for (int n = 1 + random.nextInt(3); n > 0 && !lists[1].isEmpty(); --n) {
                    poll(at);
                    if (random.nextBoolean()) {
                        fanOut(at, new int[]{randomSource()}, true);
                    }
                }
            }
        }
    }

    private int randomSource() {
        return random.nextInt(pools[0].length);
    }

    /** At least eight targets; with single entries among them. */
    private void fanOut(String at, int[] sources, boolean withTaken) {
        int targets = 8 + random.nextInt(8);
        for (int i = 0; i < targets; ++i) {
            int pointer = random.nextInt(POINTERS);
            int source = sources[random.nextInt(sources.length)];
            boolean takenSet = withTaken && random.nextInt(4) != 0;
            for (int l = 0; l < 2; ++l) {
                lists[l].addFanOutEntry(pointers[pointer],
                        takenSet ? taken[l] : pools[l][source]);
            }
            assertEquals(lists[1].countersLine(), lists[0].countersLine(), at);
            if (random.nextInt(6) == 0) {
                addEntry(random.nextInt(POINTERS), randomSource());
            }
        }
        for (WorkList list : lists) {
            list.endFanOut();
        }
    }

    private void addEntry(int pointer, int source) {
        for (int l = 0; l < 2; ++l) {
            lists[l].addEntry(pointers[pointer], pools[l][source]);
        }
    }

    private void poll(String at) {
        for (int l = 0; l < 2; ++l) {
            lists[l].packColdDeltas();
        }
        Pointer expected = lists[1].pollPointer();
        assertSame(expected, lists[0].pollPointer(), at);
        for (int l = 0; l < 2; ++l) {
            taken[l] = lists[l].takePolledDelta();
        }
        assertEquals(factory.isLarge(taken[1]), factory.isLarge(taken[0]), at);
        var e = taken[1].iterator();
        var a = taken[0].iterator();
        while (e.hasNext()) {
            assertTrue(a.hasNext(), at);
            assertSame(e.next(), a.next(), at);
        }
        assertFalse(a.hasNext(), at);
    }

    private void assertSameState(String at) throws ReflectiveOperationException {
        assertEquals(lists[1].countersLine(), lists[0].countersLine(), at);
        assertArrayEquals((boolean[]) field(lists[1], "ringShared"),
                (boolean[]) field(lists[0], "ringShared"), at);
        assertArrayEquals((boolean[]) field(lists[1], "ringCold"),
                (boolean[]) field(lists[0], "ringCold"), at);
        assertArrayEquals((Object[]) field(lists[1], "ringPointers"),
                (Object[]) field(lists[0], "ringPointers"), at);
        Object[] expected = (Object[]) field(lists[1], "ringDeltas");
        Object[] actual = (Object[]) field(lists[0], "ringDeltas");
        assertEquals(expected.length, actual.length, at);
        Map<Object, Object> partner = new IdentityHashMap<>();
        Map<Object, Object> partnerBack = new IdentityHashMap<>();
        for (int slot = 0; slot < expected.length; ++slot) {
            assertSameDelta(expected[slot], actual[slot], partner, partnerBack,
                    at + " slot " + slot);
        }
        long[][] expectedWords = (long[][]) field(lists[1], "equalWords");
        long[][] actualWords = (long[][]) field(lists[0], "equalWords");
        for (int i = 0; i < expectedWords.length; ++i) {
            assertSameDelta(expectedWords[i], actualWords[i], partner, partnerBack,
                    at + " equal words " + i);
        }
        assertArrayEquals((int[]) field(lists[1], "equalSeq"),
                (int[]) field(lists[0], "equalSeq"), at);
    }

    /** Same form and contents; a delta two slots share is shared in the other list too. */
    private void assertSameDelta(Object expected, Object actual, Map<Object, Object> partner,
                                 Map<Object, Object> partnerBack, String at)
            throws ReflectiveOperationException {
        if (expected == null || actual == null) {
            assertSame(expected, actual, at);
            return;
        }
        assertSame(expected.getClass(), actual.getClass(), at);
        boolean met = partner.containsKey(expected);
        assertEquals(met, partnerBack.containsKey(actual), at);
        if (met) {
            assertSame(actual, partner.get(expected), at);
            return;
        }
        partner.put(expected, actual);
        partnerBack.put(actual, expected);
        if (expected instanceof long[] words) {
            assertTrue(Arrays.equals(words, (long[]) actual), at);
        } else if (expected instanceof SparseBitSet.PackedSnapshot snapshot) {
            assertTrue(Arrays.equals((long[]) snapshot.key(),
                    (long[]) ((SparseBitSet.PackedSnapshot) actual).key()), at);
        } else if (expected instanceof PointsToSet set) {
            PointsToSet other = (PointsToSet) actual;
            assertEquals(factory.isLarge(set), factory.isLarge(other), at);
            assertEquals(set.size(), other.size(), at);
            var a = other.iterator();
            for (CSObj obj : set) {
                assertSame(obj, a.next(), at);
            }
        } else {
            // an overlay
            for (String name : new String[]{"base", "extra"}) {
                assertSameDelta(field(expected, name), field(actual, name),
                        partner, partnerBack, at + " " + name);
            }
        }
    }

    private static long counter(WorkList list, String name) throws ReflectiveOperationException {
        return (Long) field(list, name);
    }

    private static Object field(Object owner, String name) throws ReflectiveOperationException {
        Field field = owner.getClass().getDeclaredField(name);
        field.setAccessible(true);
        return field.get(owner);
    }

    /**
     * Wide sets of 625 words, long enough to be shared by equal ones, some of
     * which hold others, and sets of the first 640 objects: of every word, so
     * that merges go in place, and small ones.
     */
    private PointsToSet[] templates() {
        PointsToSet[] templates = {
                every(0, 64, OBJECTS), every(1, 64, OBJECTS), every(0, 128, OBJECTS),
                every(0, 32, OBJECTS),
                every(0, 4, 640), every(1, 4, 640), every(0, 8, 640), every(3, 16, 640),
                every(0, 32, 640), every(5, 64, 640), every(0, 640, 640), every(7, 200, 640),
                every(OBJECTS - 2, 1, OBJECTS)};
        assertTrue(factory.isLarge(templates[9]));
        assertFalse(factory.isLarge(templates[11]));
        return templates;
    }

    private PointsToSet every(int from, int step, int end) {
        PointsToSet set = factory.make();
        for (int i = from; i < end; i += step) {
            set.addObject(objs[i]);
        }
        return set;
    }

    /** A copy of each template, and of each large one a copy stored packed. */
    private PointsToSet[] pool(PointsToSet[] templates) {
        PointsToSet[] pool = new PointsToSet[2 * templates.length];
        for (int i = 0; i < templates.length; ++i) {
            pool[i] = templates[i].copy();
            pool[templates.length + i] = templates[i].copy();
            packIfLarge(pool[templates.length + i]);
        }
        return pool;
    }

    private void packIfLarge(PointsToSet set) {
        if (factory.isLarge(set)) {
            HybridBitSet<?> hybrid = (HybridBitSet<?>) ((DelegatePointsToSet) set).set;
            hybrid.packLarge();
            assertTrue(hybrid.isPackedLarge());
        }
    }
}
