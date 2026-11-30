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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.TestCallSites;
import pascal.taie.ir.exp.InvokeDynamic;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.function.BiPredicate;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The segments of {@link ChainedCalls} against the doubling table they
 * replace, {@link OldChainedCalls}: the same answers and draws.
 */
class ChainedCallsTest {

    private static final int MAX_CAPACITY = (Integer.MAX_VALUE - 8) >>> 1;

    private static final InvokeDynamic INDY =
            new InvokeDynamic(null, null, "m", null, List.of(), List.of());

    private static final Context CONTEXT = new Context() {
        @Override
        public int getLength() {
            return 0;
        }

        @Override
        public Object getElementAt(int i) {
            throw new IndexOutOfBoundsException(i);
        }
    };

    private static CSCallSite site() {
        return TestCallSites.detached(CONTEXT);
    }

    /**
     * @return a source equal to each other one but not the same: the table
     * must compare by identity.
     */
    private static LambdaSource source() {
        return new LambdaSource(INDY, CONTEXT);
    }

    private static List<CSCallSite> sites(int count) {
        List<CSCallSite> sites = new ArrayList<>();
        for (int i = 0; i < count; ++i) {
            sites.add(site());
        }
        return sites;
    }

    private static List<LambdaSource> sources(int count) {
        List<LambdaSource> sources = new ArrayList<>();
        for (int i = 0; i < count; ++i) {
            sources.add(source());
        }
        return sources;
    }

    /**
     * A table whose pairs all have one hash: one segment is in use, and each
     * probe starts at the same slot.
     */
    private static ChainedCalls colliding(int segments, long hash) {
        return new ChainedCalls(segments, MAX_CAPACITY, Integer.MAX_VALUE) {
            @Override
            long hash(CSCallSite csCallSite, LambdaSource source) {
                return hash;
            }
        };
    }

    private static void compare(ChainedCalls calls, int siteCount, int sourceCount,
                                int steps) {
        OldChainedCalls reference = new OldChainedCalls();
        List<CSCallSite> sites = sites(siteCount);
        List<LambdaSource> sources = sources(sourceCount);
        for (int round = 0; round < 2; ++round) {
            Random random = new Random(31 + round);
            int repeated = 0;
            for (int step = 0; step < steps; ++step) {
                CSCallSite site = sites.get(random.nextInt(siteCount));
                LambdaSource source = sources.get(random.nextInt(sourceCount));
                assertEquals(reference.contains(site, source), calls.contains(site, source),
                        "contains at step " + step);
                boolean added = reference.add(site, source);
                assertEquals(added, calls.add(site, source), "add at step " + step);
                assertTrue(calls.contains(site, source), "contains after add");
                assertEquals(reference.size(), calls.size(), "size at step " + step);
                repeated += added ? 0 : 1;
            }
            assertTrue(repeated > 0, "a pair repeats");
            // after the last growth every pair is still found, no other is
            for (CSCallSite site : sites) {
                for (LambdaSource source : sources) {
                    assertEquals(reference.contains(site, source),
                            calls.contains(site, source));
                }
            }
            reference.clear();
            calls.clear();
            assertEquals(0, calls.size(), "size after clear");
            assertEquals(0, Arrays.stream((int[]) get(calls, "counts")).sum(),
                    "counts after clear");
            assertFalse(calls.contains(sites.get(0), sources.get(0)));
        }
    }

    @Test
    void answersAsTheDoublingTable() {
        compare(new ChainedCalls(), 300, 400, 60_000);
    }

    @ParameterizedTest
    @CsvSource({"1", "2", "16", "4096"})
    void answersAsTheDoublingTableWithOtherSegments(int segments) {
        compare(new ChainedCalls(segments, MAX_CAPACITY, Integer.MAX_VALUE), 100, 120, 20_000);
    }

    /**
     * The hash ends in the first, a middle and the last slot of the segment,
     * from where the probe goes on at the first.
     */
    @ParameterizedTest
    @CsvSource({"1, 0", "8, 4611686018427387911", "8, -1"})
    void answersAsTheDoublingTableOnCollisions(int segments, long hash) {
        compare(colliding(segments, hash), 25, 24, 1500);
    }

    /**
     * Fills one segment pair by pair over several growths and checks all the
     * pairs, and the fill, at each step.
     */
    @Test
    void keepsEachPairOverTheEdgesOfASegment() {
        ChainedCalls calls = new ChainedCalls(1, MAX_CAPACITY, Integer.MAX_VALUE);
        List<CSCallSite> sites = sites(100);
        LambdaSource source = source();
        int growths = 0;
        int capacity = capacityOf(calls, 0);
        assertEquals(1, capacity, "no slots before the first pair");
        for (int i = 0; i < sites.size(); ++i) {
            assertTrue(calls.add(sites.get(i), source));
            int now = capacityOf(calls, 0);
            assertTrue(i + 1 < now, "an empty slot ends each probe");
            if (now != capacity) {
                ++growths;
                assertEquals(Math.max(8, capacity + (capacity >>> 2)), now, "growth factor");
                assertEquals(capacity - Math.max(1, capacity >>> 2), i, "pairs at the growth");
            } else {
                assertTrue(i < capacity - Math.max(1, capacity >>> 2), "no growth");
            }
            capacity = now;
            for (int j = 0; j < sites.size(); ++j) {
                assertEquals(j <= i, calls.contains(sites.get(j), source), i + ", " + j);
            }
        }
        assertTrue(growths > 5, "growths: " + growths);
    }

    /**
     * A growth replaces the array of one segment only.
     */
    @Test
    void growsOneSegmentAtATime() {
        ChainedCalls calls = new ChainedCalls(8, MAX_CAPACITY, Integer.MAX_VALUE);
        List<CSCallSite> sites = sites(2000);
        LambdaSource source = source();
        int replaced = 0;
        Object[][] before = segmentsOf(calls).clone();
        for (CSCallSite site : sites) {
            calls.add(site, source);
            Object[][] after = segmentsOf(calls).clone();
            int changed = 0;
            for (int i = 0; i < after.length; ++i) {
                changed += after[i] == before[i] ? 0 : 1;
            }
            assertTrue(changed <= 1, changed + " segments grew at one add");
            replaced += changed;
            before = after;
        }
        assertTrue(replaced > 16, "growths: " + replaced);
    }

    @Test
    void aFullSegmentRejectsANewPairOnly() {
        // 2 slots: one pair; 11: 8 slots to 6 pairs, 10 to 8, 11 to ten
        for (int max : new int[]{2, 11}) {
            ChainedCalls calls = new ChainedCalls(1, max, Integer.MAX_VALUE);
            List<CSCallSite> sites = sites(max);
            LambdaSource source = source();
            for (int i = 0; i < max - 1; ++i) {
                assertTrue(calls.add(sites.get(i), source));
            }
            assertThrows(IllegalStateException.class,
                    () -> calls.add(sites.get(max - 1), source));
            assertEquals(max - 1, calls.size());
            assertFalse(calls.contains(sites.get(max - 1), source));
            for (int i = 0; i < max - 1; ++i) {
                assertFalse(calls.add(sites.get(i), source), "a present pair at the limit");
            }
        }
    }

    @Test
    void aFullSetRejectsANewPairOnly() {
        ChainedCalls calls = new ChainedCalls(4, MAX_CAPACITY, 3);
        List<CSCallSite> sites = sites(4);
        LambdaSource source = source();
        for (int i = 0; i < 3; ++i) {
            assertTrue(calls.add(sites.get(i), source));
        }
        assertThrows(IllegalStateException.class, () -> calls.add(sites.get(3), source));
        assertEquals(3, calls.size());
        assertFalse(calls.contains(sites.get(3), source));
        assertFalse(calls.add(sites.get(2), source));
    }

    @Test
    void rejectsTheSentinelAndIllegalSizes() {
        ChainedCalls calls = new ChainedCalls();
        assertThrows(NullPointerException.class, () -> calls.add(null, source()));
        assertThrows(NullPointerException.class, () -> calls.add(site(), null));
        assertThrows(NullPointerException.class, () -> calls.contains(null, source()));
        assertThrows(NullPointerException.class, () -> calls.contains(site(), null));
        assertEquals(0, calls.size());
        for (int segments : new int[]{0, 3, Integer.MIN_VALUE}) {
            assertThrows(IllegalArgumentException.class,
                    () -> new ChainedCalls(segments, MAX_CAPACITY, 1));
        }
        assertThrows(IllegalArgumentException.class, () -> new ChainedCalls(1, 1, 1));
        assertThrows(IllegalArgumentException.class,
                () -> new ChainedCalls(1, MAX_CAPACITY + 1, 1));
    }

    /**
     * Each add or contains draws the code of the call site, then that of the
     * source, and nothing else, growths included.
     */
    @Test
    void drawsTheCallSiteThenTheSource() {
        OldChainedCalls old = new OldChainedCalls();
        ChainedCalls calls = new ChainedCalls(1, MAX_CAPACITY, Integer.MAX_VALUE);
        OldChainedCalls oldEmpty = new OldChainedCalls();
        ChainedCalls empty = new ChainedCalls();
        // loads the classes
        List<CSCallSite> warmSites = sites(50);
        List<LambdaSource> warmSources = sources(50);
        assertInOrder(drawn(warmSites, warmSources, old::add));
        assertInOrder(drawn(sites(50), sources(50), calls::add));
        // present pairs draw nothing, as their objects have codes
        List<CSCallSite> sites = sites(50);
        List<LambdaSource> sources = sources(50);
        assertInOrder(drawn(sites, sources, (site, source) ->
                calls.add(site, source) && !calls.add(site, source)
                        && calls.contains(site, source)));
        assertInOrder(drawn(sites(50), sources(50), old::add));
        assertInOrder(drawn(sites(50), sources(50), (site, source) ->
                !oldEmpty.contains(site, source)));
        assertInOrder(drawn(sites(50), sources(50), (site, source) ->
                !empty.contains(site, source)));
    }

    /**
     * @return the positions in the thread's sequence of the codes of each
     * site and source, and of one code drawn after all of them; the
     * operation runs on pairs of objects without a code.
     */
    private static List<Long> drawn(List<CSCallSite> sites, List<LambdaSource> sources,
                                    BiPredicate<CSCallSite, LambdaSource> operation) {
        List<Integer> codes = new ArrayList<>();
        // linked before the first draw
        operation.test(site(), source());
        boolean[] results = new boolean[sites.size()];
        for (int i = 0; i < IdentityHashSequence.PREFIX; ++i) {
            codes.add(System.identityHashCode(new Object()));
        }
        for (int i = 0; i < results.length; ++i) {
            results[i] = operation.test(sites.get(i), sources.get(i));
        }
        int end = System.identityHashCode(new Object());
        for (int i = 0; i < results.length; ++i) {
            assertTrue(results[i], "operation " + i);
            codes.add(System.identityHashCode(sites.get(i)));
            codes.add(System.identityHashCode(sources.get(i)));
        }
        codes.add(end);
        return IdentityHashSequence.positions(codes);
    }

    private static void assertInOrder(List<Long> positions) {
        for (int i = 0; i < positions.size(); ++i) {
            assertEquals((long) IdentityHashSequence.PREFIX + i, positions.get(i),
                    "position of draw " + i);
        }
    }

    /**
     * The production hash on few sources at many call sites: the segments
     * are of similar size and the probes short. A segment holds 195 pairs on
     * average (a standard deviation of 14); at a load of up to 3/4 linear
     * probing finds a pair 1.5 slots from its first one on average.
     */
    @Test
    void theHashSpreadsFewSourcesAtManySites() {
        ChainedCalls calls = new ChainedCalls();
        List<LambdaSource> sources = sources(20);
        List<CSCallSite> sites = sites(10_000);
        for (LambdaSource source : sources) {
            for (CSCallSite site : sites) {
                assertTrue(calls.add(site, source));
            }
        }
        Object[][] segments = segmentsOf(calls);
        long total = 0;
        long distances = 0;
        int largest = 0;
        for (Object[] segment : segments) {
            int pairs = 0;
            int capacity = segment.length / 2;
            for (int i = 0; i < capacity; ++i) {
                if (segment[2 * i] != null) {
                    long hash = calls.hash((CSCallSite) segment[2 * i],
                            (LambdaSource) segment[2 * i + 1]);
                    int home = (int) ((hash >>> 32) * capacity >>> 32);
                    distances += (i - home + capacity) % capacity;
                    ++pairs;
                }
            }
            total += pairs;
            largest = Math.max(largest, pairs);
        }
        assertEquals(200_000, total);
        double mean = (double) total / segments.length;
        assertTrue(largest <= 1.5 * mean, "largest segment " + largest + ", mean " + mean);
        double distance = (double) distances / total;
        assertTrue(distance <= 2, "mean probe distance " + distance);
    }

    private static int capacityOf(ChainedCalls calls, int segment) {
        return segmentsOf(calls)[segment].length / 2;
    }

    private static Object[][] segmentsOf(ChainedCalls calls) {
        return (Object[][]) get(calls, "segments");
    }

    private static Object get(ChainedCalls calls, String name) {
        try {
            Field f = ChainedCalls.class.getDeclaredField(name);
            f.setAccessible(true);
            return f.get(calls);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(name, e);
        }
    }
}
