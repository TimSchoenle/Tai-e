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

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.config.ConfigException;
import pascal.taie.language.type.IntType;
import pascal.taie.language.type.LongType;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.lang.reflect.InvocationHandler;
import java.lang.reflect.Proxy;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;
import java.util.Random;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The options {@code pfg-cycle-collapse-keep-boundaries},
 * {@code pfg-cycle-collapse-pace} and {@code pfg-cycle-collapse-stats}: less
 * work of the cycle detection, the same groups (kept boundaries) and the same
 * result.
 */
class CycleDetectionCostTest {

    private static final String BASE = CycleCollapseTest.NEEDS + CycleCollapseTest.ON;

    private static final String KEEP = "pfg-cycle-collapse-keep-boundaries:true;";

    private static final String PACE = "pfg-cycle-collapse-pace:1;";

    private static final String STATS = "pfg-cycle-collapse-stats:true;";

    private static final CycleCollapse.Settings REBUILT = new CycleCollapse.Settings(false, 0, true);

    private static final CycleCollapse.Settings KEPT = new CycleCollapse.Settings(true, 0, true);

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        CycleCollapseTest.Probe.clear();
        World.reset();
    }

    /**
     * Pointers, their edges by the union of the solver's flow graph, and the
     * groups found on them.
     */
    private static final class Graph {

        private final Pointer[] pointers;

        private final PointerFlowGraph edges;

        private final CycleCollapse collapse;

        /** Passes everything: its guard is the type given as the object type. */
        private final TypeFilter objectFilter;

        private final TypeFilter narrowFilter;

        Graph(int size, CycleCollapse.Settings settings) {
            pointers = new Pointer[size];
            for (int i = 0; i < size; ++i) {
                pointers[i] = TestElements.pointer(i);
            }
            CSManager manager = stub(CSManager.class, (proxy, method, args) -> null);
            edges = new PointerFlowGraph(manager, true, null);
            Solver solver = stub(Solver.class, (proxy, method, args) ->
                    method.getName().equals("getCSManager") ? manager : null);
            objectFilter = new TypeFilter(IntType.INT, solver);
            narrowFilter = new TypeFilter(LongType.LONG, solver);
            collapse = new CycleCollapse(IntType.INT, settings);
        }

        private static <T> T stub(Class<T> type, InvocationHandler handler) {
            return type.cast(Proxy.newProxyInstance(
                    type.getClassLoader(), new Class<?>[]{type}, handler));
        }

        /**
         * Adds the edge as {@code DefaultSolver#addToPFG} does.
         *
         * @param kind 0 identity, 1 the filter of the object type, 2 another
         *             filter, 3 a foreign transfer, 4 identity on an edge of
         *             another class, 5 a foreign transfer on one
         */
        void add(int from, int to, int kind) {
            Pointer source = pointers[from];
            Pointer target = pointers[to];
            Transfer transfer = switch (kind) {
                case 0, 4 -> Identity.INSTANCE;
                case 1 -> objectFilter;
                case 2 -> narrowFilter;
                default -> FOREIGN;
            };
            PointerFlowEdge edge = kind >= 4 ? new ForeignEdge(source, target)
                    : new PointerFlowEdge(FlowKind.LOCAL_ASSIGN, source, target);
            PointerFlowEdge added = edges.addEdge(edge, transfer);
            collapse.transferOffered(target, transfer);
            if (added != null) {
                collapse.outEdgesChanged(source, added, transfer);
            }
        }

        void offer(int from, int to) {
            collapse.offer(pointers[from], pointers[to]);
        }

        void hold(PointsToSet set) {
            for (Pointer pointer : pointers) {
                pointer.setPointsToSet(set);
            }
        }

        List<List<Integer>> groups() {
            return collapse.groupsForTesting().stream()
                    .map(g -> g.stream().map(Pointer::getIndex).toList())
                    .sorted((a, b) -> Integer.compare(a.get(0), b.get(0)))
                    .toList();
        }

        long stat(String name) {
            return CycleDetectionCostTest.stat(collapse.statsLine(), name);
        }
    }

    private static final Transfer FOREIGN = (edge, input) -> input;

    private static final class ForeignEdge extends OtherEdge {
        ForeignEdge(Pointer source, Pointer target) {
            super(source, target);
        }
    }

    private static long stat(@Nullable String line, String name) {
        Matcher found = Pattern.compile("(?:^| )" + name + "=(-?\\d+)")
                .matcher(Objects.requireNonNull(line, "no counters"));
        assertTrue(found.find(), name + " in " + line);
        return Long.parseLong(found.group(1));
    }

    /**
     * @return sets of 1, 3, 7, ... objects: each is searched again after the
     * one before, as its size plus one is twice that of the other
     */
    private static PointsToSet[] growingSets(int count) {
        CSObj[] objs = TestElements.objects((1 << count) - 1);
        PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet[] sets = new PointsToSet[count];
        for (int i = 0; i < count; ++i) {
            sets[i] = factory.make();
            for (int j = 0; j < (2 << i) - 1; ++j) {
                sets[i].addObject(objs[j]);
            }
        }
        return sets;
    }

    // kept boundaries

    /**
     * Edges added to members of every kind (new targets, a filter that gives
     * way to identity, a second transfer, edges of another class whose entry
     * changes places) between the rounds.
     */
    @Test
    void keptBoundariesGiveTheGroupsOfRebuiltOnes() {
        PointsToSet[] sets = growingSets(12);
        long merged = 0;
        long rebuilds = 0;
        long keeps = 0;
        for (int seed = 0; seed < 300; ++seed) {
            Random random = new Random(seed);
            int size = 8 + random.nextInt(40);
            Graph rebuilt = new Graph(size, REBUILT);
            Graph kept = new Graph(size, KEPT);
            for (PointsToSet set : sets) {
                for (int i = random.nextInt(size); i >= 0; --i) {
                    int from = random.nextInt(size);
                    int to = random.nextInt(size);
                    int kind = random.nextInt(6);
                    if (from != to) {
                        rebuilt.add(from, to, kind);
                        kept.add(from, to, kind);
                    }
                }
                rebuilt.hold(set);
                kept.hold(set);
                for (int i = random.nextInt(4); i >= 0; --i) {
                    int from = random.nextInt(size);
                    int to = random.nextInt(size);
                    rebuilt.offer(from, to);
                    kept.offer(from, to);
                }
                rebuilt.collapse.detect();
                kept.collapse.detect();
                assertEquals(rebuilt.groups(), kept.groups(), "seed " + seed);
            }
            merged += kept.collapse.memberCount();
            rebuilds += rebuilt.stat("boundaries_built");
            keeps += kept.stat("boundaries_built");
        }
        assertTrue(merged > 1000, "members " + merged);
        assertTrue(keeps * 2 < rebuilds, "built " + keeps + " of " + rebuilds);
    }

    /**
     * Pointers 0 and 1 are a group; 1 -> 2 comes next, with 2 -> 0 there
     * before: the group must take 2 in without a new walk of its members.
     */
    @Test
    void anEdgeAddedToAMemberExtendsTheBoundary() {
        Graph kept = groupOfTwo(KEPT);
        assertEquals(List.of(List.of(0, 1, 2)), closeCycleThrough2(kept, 0));
        assertEquals(0, kept.stat("boundaries_built"));
        assertEquals(0, kept.stat("boundaries_dropped"));
        Graph rebuilt = groupOfTwo(REBUILT);
        assertEquals(List.of(List.of(0, 1, 2)), closeCycleThrough2(rebuilt, 0));
        assertEquals(1, rebuilt.stat("boundaries_built"));
        // 0 -> 1, 1 -> 0 and 1 -> 2: the build is work a round is paid for
        assertEquals(3, rebuilt.stat("boundary_edges"));
    }

    /**
     * The only edge 1 -> 2 is filtered when the boundary is built, then it
     * takes identity in the place of the filter: not a new edge, yet the
     * boundary has no pair for it.
     */
    @Test
    void anEdgeThatTurnsUnfilteredDropsTheBoundary() {
        Graph kept = new Graph(4, KEPT);
        kept.add(1, 2, 2);
        kept.add(1, 3, 2);
        assertEquals(List.of(List.of(0, 1, 2)), closeCycleThrough2(groupOfTwo(kept), 0));
        assertEquals(1, kept.stat("boundaries_dropped"));
    }

    /**
     * The same two changes on a member with so many targets that its out
     * edges are stored in the split form, where an edge object takes the
     * place of the filter: first on an entry inside, then on the last one.
     */
    @Test
    void aMemberOfManyTargetsKeepsItsPairs() {
        for (int turned : new int[]{3, 399}) {
            Graph kept = new Graph(400, KEPT);
            for (int to = 3; to < 399; ++to) {
                kept.add(1, to, 2);
            }
            kept.add(turned, 2, 0);
            groupOfTwo(kept);
            kept.add(1, 399, 2);
            assertEquals(0, kept.stat("boundaries_dropped"));
            kept.add(1, turned, 0);
            assertEquals(turned == 3 ? 1 : 0, kept.stat("boundaries_dropped"));
            kept.hold(growingSets(4)[3]);
            kept.offer(1, turned);
            kept.collapse.detect();
            assertEquals(List.of(List.of(0, 1, 2, turned)), kept.groups());
        }
    }

    private static Graph groupOfTwo(CycleCollapse.Settings settings) {
        return groupOfTwo(new Graph(4, settings));
    }

    /**
     * Makes the group of 0 and 1; the merge builds its boundary.
     */
    private static Graph groupOfTwo(Graph graph) {
        graph.add(0, 1, 0);
        graph.add(1, 0, 1);
        graph.add(2, 0, 0);
        graph.hold(growingSets(1)[0]);
        graph.offer(0, 1);
        graph.collapse.detect();
        assertEquals(List.of(List.of(0, 1)), graph.groups());
        return graph;
    }

    private static List<List<Integer>> closeCycleThrough2(Graph graph, int kind) {
        graph.add(1, 2, kind);
        graph.hold(growingSets(4)[3]);
        graph.offer(1, 2);
        graph.collapse.detect();
        return graph.groups();
    }

    // pace

    /**
     * One round looks at the 100 edges of pointer 0, so the next one waits
     * until polls and fan-outs paid 4 times as many; its candidate stays.
     */
    @Test
    void aRoundWaitsUntilFanOutsPaidForTheLast() {
        CycleCollapse.Settings paced = new CycleCollapse.Settings(false, 1, true);
        Graph graph = new Graph(110, paced);
        PointsToSet set = growingSets(1)[0];
        for (int to = 1; to <= 100; ++to) {
            graph.add(0, to, 2);
        }
        graph.add(104, 105, 0);
        graph.add(105, 104, 0);
        graph.add(106, 105, 0);
        graph.add(104, 106, 0);
        graph.hold(set);
        graph.offer(106, 0);
        graph.collapse.detect();
        assertEquals(100, graph.stat("edges"));
        assertEquals(100 * CycleCollapse.PACE_FACTOR, graph.stat("debt"));

        graph.offer(104, 105);
        graph.collapse.detect();
        assertEquals(List.of(), graph.groups());
        assertEquals(1, graph.stat("waiting"));
        assertEquals(399, graph.stat("debt"));
        for (int i = 0; i < 3; ++i) {
            graph.collapse.fannedOut(graph.pointers[0]);
        }
        assertEquals(99, graph.stat("debt"));
        // the poll pays for one more edge
        graph.collapse.detect();
        assertEquals(List.of(), graph.groups());
        graph.collapse.fannedOut(graph.pointers[0]);
        assertEquals(0, graph.stat("debt"));
        graph.collapse.detect();
        assertEquals(List.of(List.of(104, 105, 106)), graph.groups());
        assertEquals(0, graph.stat("waiting"));
        assertEquals(2, graph.stat("rounds"));
    }

    @Test
    void withoutThePaceNoRoundWaits() {
        Graph graph = new Graph(110, REBUILT);
        for (int to = 1; to <= 100; ++to) {
            graph.add(0, to, 2);
        }
        graph.add(104, 105, 0);
        graph.add(105, 104, 0);
        graph.hold(growingSets(1)[0]);
        graph.add(0, 106, 0);
        graph.offer(106, 0);
        graph.collapse.detect();
        graph.offer(104, 105);
        graph.collapse.detect();
        assertEquals(List.of(List.of(104, 105)), graph.groups());
        assertEquals(0, graph.stat("debt"));
    }

    /**
     * The shape of the last minutes of the full client run: poll after poll,
     * another pointer takes the set of a large region it leads to, and each
     * round walks the whole region again for no merge. With the pace the
     * candidates wait, and one round walks the region once for all of them
     * and still finds the one cycle among them.
     */
    @Test
    void aLargeRegionIsNotWalkedAtEveryPoll() {
        Graph unpaced = regionBehindManyPolls(new CycleCollapse.Settings(true, 0, true));
        assertEquals(200, unpaced.stat("rounds"));
        assertTrue(unpaced.stat("edges") > 200 * 1000, unpaced.collapse.statsLine());
        assertEquals(List.of(List.of(1000, 1200)), unpaced.groups());

        Graph paced = regionBehindManyPolls(new CycleCollapse.Settings(true, 1000, true));
        assertEquals(1, paced.stat("rounds"));
        assertEquals(199, paced.stat("waiting"));
        paced.add(0, 1201, 2);
        while (paced.stat("debt") > 1000) {
            paced.collapse.fannedOut(paced.pointers[0]);
        }
        paced.collapse.detect();
        assertEquals(2, paced.stat("rounds"));
        assertTrue(paced.stat("edges") < 3 * 1000, paced.collapse.statsLine());
        assertEquals(unpaced.groups(), paced.groups());
    }

    /**
     * Pointers 0 to 999 are a chain, 1000 leads to 1001 to 1200, and each of
     * them to 0; 1200 leads back to 1000, too. One poll per candidate
     * (1000, i).
     */
    private static Graph regionBehindManyPolls(CycleCollapse.Settings settings) {
        Graph graph = new Graph(1202, settings);
        for (int i = 0; i < 999; ++i) {
            graph.add(i, i + 1, 0);
        }
        for (int i = 1001; i <= 1200; ++i) {
            graph.add(1000, i, 0);
            graph.add(i, 0, 0);
        }
        graph.add(1200, 1000, 0);
        graph.hold(growingSets(1)[0]);
        for (int i = 1001; i <= 1200; ++i) {
            graph.offer(1000, i);
            graph.collapse.detect();
        }
        return graph;
    }

    /** Ends that changed while their candidate waited are not merged. */
    @Test
    void aWaitingCandidateIsCheckedWhenItsRoundRuns() {
        PointsToSet[] sets = growingSets(2);
        Graph graph = new Graph(110, new CycleCollapse.Settings(true, 1, true));
        for (int to = 1; to <= 100; ++to) {
            graph.add(0, to, 2);
        }
        graph.add(101, 0, 0);
        for (int i : new int[]{102, 104, 106}) {
            graph.add(i, i + 1, 0);
            graph.add(i + 1, i, 0);
        }
        graph.add(102, 101, 0);
        graph.hold(sets[0]);
        graph.offer(101, 0);
        graph.collapse.detect();
        graph.offer(102, 103);
        graph.offer(104, 105);
        graph.offer(106, 107);
        graph.collapse.detect();
        assertEquals(3, graph.stat("waiting"));
        graph.pointers[102].setPointsToSet(sets[1]);
        graph.pointers[104].addFilter(o -> true);
        while (graph.stat("debt") > 1) {
            graph.collapse.fannedOut(graph.pointers[0]);
        }
        graph.collapse.detect();
        assertEquals(List.of(List.of(106, 107)), graph.groups());
    }

    @Test
    void onlySoManyCandidatesWait() {
        Graph paced = new Graph(2, new CycleCollapse.Settings(false, 1, true));
        Graph unpaced = new Graph(2, REBUILT);
        for (int i = 0; i < CycleCollapse.MAX_WAITING + 3; ++i) {
            paced.offer(0, 1);
            unpaced.offer(0, 1);
        }
        assertEquals(CycleCollapse.MAX_WAITING, paced.stat("waiting"));
        assertEquals(3, paced.stat("left_out"));
        assertEquals(CycleCollapse.MAX_WAITING + 3, unpaced.stat("waiting"));
    }

    // counters

    /** A round that joins two groups adds no pointer, but is not futile. */
    @Test
    void aJoinOfTwoGroupsIsNotFutile() {
        PointsToSet[] sets = growingSets(2);
        Graph graph = new Graph(4, KEPT);
        graph.add(0, 1, 0);
        graph.add(1, 0, 0);
        graph.add(2, 3, 0);
        graph.add(3, 2, 0);
        graph.hold(sets[0]);
        graph.offer(0, 1);
        graph.offer(2, 3);
        graph.collapse.detect();
        assertEquals(List.of(List.of(0, 1), List.of(2, 3)), graph.groups());
        graph.add(1, 2, 0);
        graph.add(3, 0, 0);
        graph.hold(sets[1]);
        graph.offer(1, 2);
        graph.collapse.detect();
        assertEquals(List.of(List.of(0, 1, 2, 3)), graph.groups());
        assertEquals(3, graph.stat("merges"));
        assertEquals(4, graph.stat("joined"));
        assertEquals(0, graph.stat("futile_edges"));
    }

    // the solver with the options

    private void compile(String name, String code) throws IOException {
        Path file = dir.resolve(name + ".java");
        Files.writeString(file, code);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "8",
                "-d", dir.toString(), file.toString()));
    }

    private void solve(String main, String options) {
        CycleCollapseTest.Probe.clear();
        Main.main("-cp", dir.toString(), "-m", main, "-a",
                "pta=implicit-entries:false;only-app:true;" + options
                        + "plugins:[" + CycleCollapseTest.Probe.class.getName() + "];");
    }

    private static CycleCollapse detection() {
        return Objects.requireNonNull(((DefaultSolver) CycleCollapseTest.Probe.solver)
                .cycleCollapseForTesting(), "no groups");
    }

    private static @Nullable String statsLine() {
        return detection().statsLine();
    }

    private static CycleCollapse.Settings settings() {
        return detection().settingsForTesting();
    }

    /**
     * The fixtures of {@link CycleCollapseTest} with and without the options,
     * the pace at its tightest so that rounds wait even there.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;", "cs:1-call;", "cs:1-obj;",
            "cs:ci;worklist-order:lrf;", "cs:1-mixed;" + CycleCollapseTest.TRIAL,
            "cs:1-obj;worklist-order:lrf;" + CycleCollapseTest.TRIAL})
    void theFixturesGiveTheSameResult(String options) throws IOException {
        boolean hubs = options.contains("call-hubs:true");
        long groups = 0;
        for (int seed = -1; seed < 10; ++seed) {
            String main = seed < 0 ? "Cycles" : "P" + seed;
            compile(main, seed < 0 ? CycleCollapseTest.CYCLES
                    : CycleCollapseTest.program(main, new Random(seed)));
            solve(main, options + CycleCollapseTest.NEEDS);
            String off = CycleCollapseTest.Probe.exportView();
            String offFull = CycleCollapseTest.Probe.dump();
            assertFalse(off.isEmpty(), "no facts");
            for (String on : List.of(KEEP, PACE, KEEP + PACE + STATS)) {
                solve(main, options + BASE + on);
                assertEquals(off, CycleCollapseTest.Probe.exportView(), main + " " + on);
                if (!hubs) {
                    // call hubs link calls by the order of the work
                    assertEquals(offFull, CycleCollapseTest.Probe.dump(), main + " " + on);
                }
                groups += CycleCollapseTest.Probe.lastGroupCount();
            }
        }
        assertTrue(groups > 0, "no group: " + options);
    }

    /** The options reach the detection, and the counters are off by default. */
    @Test
    void theOptionsReachTheDetection() throws IOException {
        compile("P1", CycleCollapseTest.program("P1", new Random(1)));
        solve("P1", "cs:ci;" + BASE);
        assertNull(statsLine());
        assertEquals(CycleCollapse.Settings.NONE, settings());
        solve("P1", "cs:ci;" + BASE + KEEP);
        assertEquals(new CycleCollapse.Settings(true, 0, false), settings());
        solve("P1", "cs:ci;" + BASE + STATS);
        assertEquals(REBUILT, settings());
        String plain = statsLine();
        assertEquals(0, stat(plain, "debt"));
        solve("P1", "cs:ci;" + BASE + STATS + PACE);
        assertEquals(new CycleCollapse.Settings(false, 1, true), settings());
        String paced = statsLine();
        assertTrue(stat(paced, "rounds") < stat(plain, "rounds"), paced);
        // the fan-outs pay, not only the polls
        assertTrue(stat(paced, "paid_edges") > 0, paced);
    }

    @ParameterizedTest
    @ValueSource(strings = {KEEP, PACE, STATS})
    void anOptionWithoutTheGroupsIsRefused(String option) throws IOException {
        compile("Cycles", CycleCollapseTest.CYCLES);
        ConfigException refused = assertThrows(ConfigException.class,
                () -> solve("Cycles", "cs:ci;" + CycleCollapseTest.NEEDS + option));
        assertNotNull(refused.getMessage());
        assertTrue(refused.getMessage().endsWith("need pfg-cycle-collapse"), refused.getMessage());
    }

    @Test
    void aNegativePaceIsRefused() throws IOException {
        compile("Cycles", CycleCollapseTest.CYCLES);
        assertThrows(ConfigException.class,
                () -> solve("Cycles", "cs:ci;" + BASE + "pfg-cycle-collapse-pace:-1;"));
    }
}
