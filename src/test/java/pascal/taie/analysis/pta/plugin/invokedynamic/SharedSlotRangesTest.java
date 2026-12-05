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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.VoidType;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.lang.reflect.Field;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertIterableEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code lambda-shared-slot-ranges}: targets that share slot
 * ranges against those that do not, and solves with the option against
 * solves without it. No target ever writes the shared array.
 */
class SharedSlotRangesTest {

    private static final int[] NONE = {};

    @TempDir
    private Path dir;

    private JClass declaringClass;

    @BeforeEach
    void verifyAndBuildWorld() {
        ReceiverTargets.verifyRanges = true;
        Main.buildWorld("-cp", "src/test/resources/world", "--input-classes", "Hierarchy");
        declaringClass = World.get().getClassHierarchy().getClass("C");
        assertNotNull(declaringClass);
    }

    @AfterEach
    void reset() {
        ReceiverTargets.verifyRanges = false;
    }

    private MethodRef ref(int name) {
        return MethodRef.get(declaringClass, "m" + name, List.of(), VoidType.VOID, false);
    }

    private static int[] known(ReceiverTargets.Target target) {
        return Arrays.copyOf(target.knownSlots(), target.knownCount());
    }

    /** Every array the holder ever held: element i is i. */
    private static void assertUnwritten(List<int[]> ranges, int[][] holder) {
        int[] now = holder[0];
        if (now != null && (ranges.isEmpty() || ranges.get(ranges.size() - 1) != now)) {
            ranges.add(now);
        }
        for (int[] range : ranges) {
            for (int i = 0; i < range.length; ++i) {
                assertEquals(i, range[i]);
            }
        }
    }

    private static ReceiverGroups<Integer, Integer> grouping(List<Integer> keys) {
        return ReceiverGroups.group(keys, k -> k);
    }

    /**
     * Random events on three variables with the same holder: targets that
     * mostly know every slot, remaps that keep or shuffle the keys, targets
     * added between a remap and the sort, and events past the length of the
     * first range.
     */
    @Test
    void randomEventsKeepTheSlotsAndNeverWriteTheRange() {
        Random random = new Random(3);
        int shared = 0;
        int left = 0;
        for (int round = 0; round < 40; ++round) {
            int above = round % 2 == 0 ? 0 : ReceiverTargets.MAX_SHARED_LENGTH;
            int[][] holder = new int[1][];
            List<int[]> ranges = new ArrayList<>();
            int step = round % 4 < 2 ? 40 : 170;
            for (int variable = 0; variable < 3; ++variable) {
                int[][] offLists = new int[64][];
                int[][] onLists = new int[64][];
                ReceiverTargets off = new ReceiverTargets();
                ReceiverTargets on = new ReceiverTargets();
                List<ReceiverTargets.Target> offs = new ArrayList<>();
                List<ReceiverTargets.Target> ons = new ArrayList<>();
                List<Boolean> dense = new ArrayList<>();
                List<Integer> keys = new ArrayList<>();
                for (int event = 0; event < 14; ++event) {
                    List<Integer> joined = new ArrayList<>(keys);
                    for (int i = random.nextInt(step); i >= 0; --i) {
                        joined.add(joined.size());
                    }
                    boolean remap = event > 0 && random.nextInt(3) == 0;
                    if (remap) {
                        if (random.nextBoolean()) {
                            Collections.shuffle(joined, random);
                        }
                        off.remapKnown(grouping(keys), grouping(joined));
                        on.remapKnown(grouping(keys), grouping(joined));
                    }
                    for (int i = 0; i < ons.size(); ++i) {
                        boolean skips = !dense.get(i) && random.nextBoolean();
                        for (int slot = 0; slot < joined.size(); ++slot) {
                            if (joined.get(slot) >= keys.size()
                                    && !(skips && random.nextInt(9) == 0)) {
                                offs.get(i).addKnown(slot);
                                ons.get(i).addKnown(slot);
                            }
                        }
                    }
                    if (event % 3 == 0) {
                        // a target new to the variable, shared at its call
                        ReceiverTargets.Target a = off.add(ref(offs.size()));
                        ReceiverTargets.Target b = on.add(ref(ons.size()));
                        int first = random.nextInt(3) == 0 ? 1 : 0;
                        for (int slot = first; slot < joined.size(); ++slot) {
                            a.addKnown(slot);
                            b.addKnown(slot);
                        }
                        ReceiverTargets.shareKnown(a, offLists, null, 0);
                        ReceiverTargets.shareKnown(b, onLists, holder, above);
                        offs.add(a);
                        ons.add(b);
                        dense.add(random.nextBoolean());
                    }
                    if (remap) {
                        off.sortKnown();
                        on.sortKnown();
                    }
                    keys = joined;
                    for (int end = 0; end < 2; ++end) {
                        for (int i = 0; i < ons.size(); ++i) {
                            assertArrayEquals(known(offs.get(i)), known(ons.get(i)));
                        }
                        off.endEvent(offLists, null, 0);
                        on.endEvent(onLists, holder, above);
                        assertUnwritten(ranges, holder);
                    }
                    for (ReceiverTargets.Target t : ons) {
                        boolean inRange = holder[0] != null && ranges.contains(t.knownSlots());
                        int last = t.knownCount() == 0 ? -1 : t.knownSlots()[t.knownCount() - 1];
                        assertTrue(inRange || t.knownCount() <= above
                                || last != t.knownCount() - 1, "not shared");
                        shared += inRange ? 1 : 0;
                        left += inRange ? 0 : 1;
                    }
                }
            }
        }
        assertTrue(shared > 500, "shared: " + shared);
        assertTrue(left > 100, "left: " + left);
    }

    /** The bounds: the length that a range exceeds, and that of its array. */
    @Test
    void aRangeIsSharedAboveTheBoundAndGrownPastItsArray() {
        int bound = ReceiverTargets.MAX_SHARED_LENGTH;
        int[][] holder = new int[1][];
        ReceiverTargets targets = new ReceiverTargets();
        ReceiverTargets.Target a = targets.add(ref(0));
        ReceiverTargets.Target b = targets.add(ref(1));
        for (int slot = 0; slot < bound; ++slot) {
            a.addKnown(slot);
        }
        targets.endEvent(new int[16][], holder, bound);
        assertSame(null, holder[0], "a list of the bound is no range");
        a.addKnown(bound);
        targets.endEvent(new int[16][], holder, bound);
        int[] first = holder[0];
        assertSame(first, a.knownSlots());
        assertEquals(ReceiverTargets.MIN_RANGE_LENGTH, first.length);
        // an appended slot that the range holds needs no copy
        for (int slot = bound + 1; slot < first.length; ++slot) {
            a.addKnown(slot);
            a.addKnown(slot);
            assertSame(first, a.knownSlots());
        }
        assertEquals(first.length, a.knownCount());
        assertThrows(IllegalStateException.class, () -> a.addKnown(3));
        for (int slot = 0; slot < first.length; ++slot) {
            b.addKnown(slot);
        }
        targets.endEvent(new int[16][], holder, bound);
        assertSame(first, b.knownSlots());
        a.addKnown(first.length);
        assertNotSame(first, a.knownSlots());
        targets.endEvent(new int[16][], holder, bound);
        assertSame(holder[0], a.knownSlots());
        assertEquals(2 * first.length, holder[0].length);
        assertSame(first, b.knownSlots());
        // a slot left out ends the range of b alone
        b.addKnown(first.length + 1);
        int[] expected = Arrays.copyOf(first, first.length + 1);
        expected[first.length] = first.length + 1;
        assertArrayEquals(expected, known(b));
        targets.endEvent(new int[16][], holder, bound);
        assertNotSame(holder[0], b.knownSlots());
        assertEquals(first.length + 1, a.knownCount());
        assertUnwritten(new ArrayList<>(List.of(first)), holder);
    }

    /** A slot left out inside the range's room must not become the range's own slot. */
    @Test
    void aSkippedSlotInTheRoomLeavesTheRange() {
        int[][] holder = new int[1][];
        ReceiverTargets targets = new ReceiverTargets();
        ReceiverTargets.Target a = targets.add(ref(0));
        a.addKnown(0);
        a.addKnown(1);
        targets.endEvent(new int[16][], holder, 0);
        assertSame(holder[0], a.knownSlots());
        a.addKnown(3);
        assertArrayEquals(new int[]{0, 1, 3}, known(a));
        a.addKnown(4);
        assertArrayEquals(new int[]{0, 1, 3, 4}, known(a));
        assertUnwritten(new ArrayList<>(), holder);
    }

    /**
     * A remap gives a target its own list even if it gets no slot of the
     * event, and an unsorted list is no range whatever its last slot is.
     */
    @Test
    void aRemapLeavesTheRange() {
        int[][] holder = new int[1][];
        ReceiverTargets targets = new ReceiverTargets();
        ReceiverTargets.Target a = targets.add(ref(0));
        for (int slot = 0; slot < 3; ++slot) {
            a.addKnown(slot);
        }
        targets.endEvent(new int[16][], holder, 0);
        assertSame(holder[0], a.knownSlots());
        targets.remapKnown(grouping(List.of(10, 11, 12)), grouping(List.of(11, 10, 12, 13)));
        targets.sortKnown();
        assertArrayEquals(new int[]{0, 1, 2}, known(a));
        targets.endEvent(new int[16][], holder, 0);
        targets.remapKnown(grouping(List.of(11, 10, 12)), grouping(List.of(10, 11, 12, 13)));
        assertArrayEquals(new int[]{1, 0, 2}, known(a));
        ReceiverTargets.shareKnown(a, new int[16][], holder, 0);
        assertNotSame(holder[0], a.knownSlots());
        assertArrayEquals(new int[]{1, 0, 2}, known(a));
        assertUnwritten(new ArrayList<>(), holder);
    }

    /** As the first remap above, without a share before the sort. */
    @Test
    void aRemappedListIsSortedWithoutNewSlots() {
        int[][] holder = new int[1][];
        ReceiverTargets targets = new ReceiverTargets();
        ReceiverTargets.Target a = targets.add(ref(0));
        for (int slot = 0; slot < 3; ++slot) {
            a.addKnown(slot);
        }
        targets.endEvent(new int[16][], holder, 0);
        targets.remapKnown(grouping(List.of(10, 11, 12)), grouping(List.of(13, 11, 10, 12)));
        targets.sortKnown();
        assertArrayEquals(new int[]{1, 2, 3}, known(a));
        assertUnwritten(new ArrayList<>(), holder);
    }

    private record Run(List<String> events, List<String> known, int ranges) {
    }

    private static Run solve(String classPath, String main, String options, boolean on) {
        Probe.EVENTS.clear();
        Probe.KNOWN.clear();
        Probe.ranges = 0;
        Main.main("-cp", classPath, "-m", main, "-a",
                "pta=implicit-entries:false;only-app:true;handle-invokedynamic:true;"
                        + "lambda-deterministic-order:true;lambda-shared-edges:true;"
                        + "lambda-skip-repeated-call:true;share-points-to-sets:true;"
                        + options + "lambda-shared-slot-ranges:" + on + ";"
                        + "plugins:[" + Probe.class.getName() + "];");
        return new Run(List.copyOf(Probe.EVENTS), List.copyOf(Probe.KNOWN), Probe.ranges);
    }

    /** Same facts in the same order, with ranges of any length shared. */
    @ParameterizedTest
    @ValueSource(strings = {
            "cs:ci;", "cs:1-obj;", "cs:1-call;", "cs:ci;lambda-shared-receiver-groups:true;",
            "cs:1-obj;lambda-shared-receiver-groups:true;pack-cold-deltas:1;"})
    void solvesKeepFactsAndOrder(String options) throws IOException {
        int ranges = 0;
        for (int seed = 0; seed < 8; ++seed) {
            String main = "R" + seed;
            Path file = dir.resolve(main + ".java");
            Files.writeString(file, LambdaEventReuseTest.RandomProgram.make(
                    main, new Random(seed * 17L + 2)));
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                    "-nowarn", "-Xlint:none", "-g:source,lines", "--release", "8",
                    "-d", dir.toString(), file.toString()));
            Run off = solve(dir.toString(), main, options, false);
            Run on = solve(dir.toString(), main, options, true);
            assertTrue(off.events().size() > 20, main);
            assertIterableEquals(off.events(), on.events(), main + " " + options);
            assertIterableEquals(off.known(), on.known(), main + " " + options);
            assertEquals(0, off.ranges());
            ranges += on.ranges();
        }
        assertTrue(ranges > 0, options + " ranges: " + ranges);
    }

    /**
     * Lowers the bound of the run's {@link LambdaAnalysis} and records the
     * events in order, and the known slots at each phase end.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        static final List<String> KNOWN = new ArrayList<>();

        private static int ranges;

        private Solver solver;

        private LambdaAnalysis lambda;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            for (Object plugin : (List<?>) get(get(solver, "plugin"), "allPlugins")) {
                if (plugin instanceof LambdaAnalysis l) {
                    lambda = l;
                }
            }
            try {
                field(lambda, "slotRangeAbove").set(lambda, 0);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            EVENTS.add("method " + csMethod);
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EVENTS.add("edge " + edge);
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            StringBuilder line = new StringBuilder("pts " + csVar.getIndex() + " " + csVar);
            for (CSObj obj : pts) {
                line.append(' ').append(obj.getIndex());
            }
            EVENTS.add(line.toString());
        }

        @Override
        public void onPhaseFinish() {
            int[][] holder = (int[][]) get(lambda, "knownSlotRange");
            int[] range = holder == null || holder[0] == null ? NONE : holder[0];
            for (int i = 0; i < range.length; ++i) {
                assertEquals(i, range[i], "the range was written");
            }
            List<String> lines = new ArrayList<>();
            for (Map.Entry<?, ?> e : ((Map<?, ?>) get(lambda, "targetsByVar")).entrySet()) {
                for (Object target : (Object[]) get(e.getValue(), "byRef")) {
                    if (target instanceof ReceiverTargets.Target t) {
                        lines.add(e.getKey() + " " + t.ref() + " " + Arrays.toString(known(t)));
                        ranges += range.length > 0 && t.knownSlots() == range ? 1 : 0;
                    }
                }
            }
            lines.sort(null);
            KNOWN.addAll(lines);
        }

        private static Object get(Object o, String name) {
            try {
                return field(o, name).get(o);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(name, e);
            }
        }

        private static Field field(Object o, String name) throws NoSuchFieldException {
            Field f = Objects.requireNonNull(o).getClass().getDeclaredField(name);
            f.setAccessible(true);
            return f;
        }
    }
}
