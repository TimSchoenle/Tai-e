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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.config.ConfigException;

import java.io.IOException;
import java.io.InputStream;
import java.lang.reflect.Constructor;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Checks the seeded poll order of {@link WorkList}: every pending pointer is
 * polled once with exactly the objects added to it, whatever the order.
 */
class WorkListShuffleTest {

    private static final int OBJECTS = 20_000;

    private static final int POINTERS = 24;

    @AfterEach
    void clear() {
        System.clearProperty(PollOrder.SEED_PROPERTY);
        System.clearProperty(PollOrder.WINDOW_PROPERTY);
    }

    @ParameterizedTest
    @CsvSource({"true, 0", "true, 3", "false, 0", "false, 3"})
    void everyPollHandsOutTheObjectsAdded(boolean packing, int coldWindow) {
        CSObj[] objs = TestElements.objects(OBJECTS);
        PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet[] larges = new PointsToSet[3];
        for (int i = 0; i < larges.length; ++i) {
            // the first two are equal
            larges[i] = factory.make();
            for (int o = i == 2 ? 64 : 0; o < OBJECTS; o += 32) {
                larges[i].addObject(objs[o]);
            }
        }
        for (int seed = 1; seed <= 12; ++seed) {
            System.setProperty(PollOrder.SEED_PROPERTY, Integer.toString(seed));
            System.setProperty(PollOrder.WINDOW_PROPERTY, Integer.toString(1 + seed));
            WorkList workList = new WorkList(factory, packing, coldWindow);
            BitSet[] model = new BitSet[POINTERS];
            Pointer[] pointers = new Pointer[POINTERS];
            for (int i = 0; i < POINTERS; ++i) {
                pointers[i] = TestElements.pointer(i);
            }
            Random random = new Random(seed);
            boolean moved = false;
            for (int step = 0; step < 600; ++step) {
                int op = random.nextInt(10);
                if (op < 4 && !workList.isEmpty()) {
                    workList.packColdDeltas();
                    Pointer polled = workList.pollPointer();
                    moved |= step > 0;
                    int p = polled.getIndex();
                    assertEquals(model[p], bits(objs, workList.takePolledDelta()),
                            "seed " + seed + " step " + step);
                    model[p] = null;
                    continue;
                }
                // the packed words of a large set are written in place by a
                // small one whose objects fall into their non-zero words
                PointsToSet set;
                if (op < 7) {
                    set = larges[random.nextInt(larges.length)];
                } else {
                    set = factory.make();
                    set.addObject(objs[32 * random.nextInt(OBJECTS / 32) + 1 + random.nextInt(8)]);
                }
                int p = random.nextInt(POINTERS);
                if (random.nextBoolean()) {
                    workList.addEntry(pointers[p], set);
                    add(objs, model, p, set);
                } else {
                    for (int k = 0; k < 3; ++k) {
                        int q = (p + k) % POINTERS;
                        workList.addFanOutEntry(pointers[q], set);
                        add(objs, model, q, set);
                    }
                    workList.endFanOut();
                }
            }
            assertTrue(moved);
            while (!workList.isEmpty()) {
                int p = workList.pollPointer().getIndex();
                assertEquals(model[p], bits(objs, workList.takePolledDelta()), "seed " + seed);
                model[p] = null;
            }
            for (BitSet left : model) {
                assertEquals(null, left);
            }
        }
    }

    /**
     * The words of a moved entry are in the table of equal words: a later
     * equal delta takes them by reference, and a merge into the moved
     * entry does not change that delta.
     */
    @Test
    void movedWordsTakenAsEqualOnesAreNotWritten() {
        CSObj[] objs = TestElements.objects(OBJECTS);
        PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet large = factory.make();
        for (int o = 0; o < OBJECTS; o += 32) {
            large.addObject(objs[o]);
        }
        PointsToSet small = factory.make();
        small.addObject(objs[1]);
        BitSet largeBits = bits(objs, large);
        int moves = 0;
        for (int seed = 1; seed <= 20; ++seed) {
            System.setProperty(PollOrder.SEED_PROPERTY, Integer.toString(seed));
            WorkList workList = new WorkList(factory, true);
            Pointer owner = TestElements.pointer(0);
            Pointer other = TestElements.pointer(1);
            Pointer taker = TestElements.pointer(2);
            workList.addEntry(owner, large);
            workList.addEntry(other, small);
            if (workList.pollPointer() == owner) {
                continue;
            }
            ++moves;
            workList.takePolledDelta();
            workList.addEntry(taker, large);
            workList.addEntry(owner, small);
            while (!workList.isEmpty()) {
                Pointer p = workList.pollPointer();
                BitSet expected = (BitSet) largeBits.clone();
                if (p == owner) {
                    expected.set(1);
                }
                assertEquals(expected, bits(objs, workList.takePolledDelta()), "seed " + seed);
            }
        }
        assertTrue(moves > 0);
    }

    @Test
    void callEdgesArePolledFromEitherEnd() {
        System.setProperty(PollOrder.SEED_PROPERTY, "7");
        WorkList workList = new WorkList(
                new PointsToSetFactory(TestElements.indexer(TestElements.objects(4))), true);
        List<Object> added = new ArrayList<>();
        for (int i = 0; i < 40; ++i) {
            HubLink link = new HubLink(null);
            added.add(link);
            workList.addHubLink(link);
        }
        List<Object> polled = new ArrayList<>();
        while (workList.hasCallEdge()) {
            polled.add(workList.pollCallEdge());
        }
        assertNotEquals(added, polled);
        assertEquals(added.size(), polled.size());
        assertTrue(polled.containsAll(added));
    }

    @Test
    void badPropertiesAreRefused() {
        System.setProperty(PollOrder.SEED_PROPERTY, "x");
        assertThrows(ConfigException.class, PollOrder::ofProperties);
        System.setProperty(PollOrder.SEED_PROPERTY, "1");
        System.setProperty(PollOrder.WINDOW_PROPERTY, "0");
        assertThrows(ConfigException.class, PollOrder::ofProperties);
    }

    /** The order's class is for tests: without the seed it is not loaded. */
    @Test
    void theOrderIsLoadedOnlyIfItIsAskedFor() throws ReflectiveOperationException {
        String order = PollOrder.class.getName();
        assertFalse(loadedByAWorkList().contains(order));
        System.setProperty(PollOrder.SEED_PROPERTY, "1");
        assertTrue(loadedByAWorkList().contains(order));
    }

    /** The classes of Tai-e that the making of a work list loads. */
    private static Set<String> loadedByAWorkList() throws ReflectiveOperationException {
        Set<String> loaded = new HashSet<>();
        ClassLoader loader = new ClassLoader(WorkListShuffleTest.class.getClassLoader()) {
            @Override
            protected Class<?> loadClass(String name, boolean resolve)
                    throws ClassNotFoundException {
                if (!name.startsWith("pascal.taie.")) {
                    return super.loadClass(name, resolve);
                }
                Class<?> known = findLoadedClass(name);
                if (known != null) {
                    return known;
                }
                loaded.add(name);
                try (InputStream in = getResourceAsStream(name.replace('.', '/') + ".class")) {
                    byte[] bytes = in.readAllBytes();
                    return defineClass(name, bytes, 0, bytes.length);
                } catch (IOException e) {
                    throw new ClassNotFoundException(name, e);
                }
            }
        };
        Constructor<?> constructor = loader.loadClass(WorkList.class.getName())
                .getDeclaredConstructor(loader.loadClass(PointsToSetFactory.class.getName()),
                        boolean.class);
        constructor.setAccessible(true);
        constructor.newInstance(null, true);
        return loaded;
    }

    private static void add(CSObj[] objs, BitSet[] model, int p, PointsToSet set) {
        if (model[p] == null) {
            model[p] = new BitSet();
        }
        model[p].or(bits(objs, set));
    }

    private static BitSet bits(CSObj[] objs, PointsToSet set) {
        BitSet bits = new BitSet();
        var indexer = TestElements.indexer(objs);
        set.forEach(o -> bits.set(indexer.getIndex(o)));
        return bits;
    }
}
