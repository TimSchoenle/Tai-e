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
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.config.ConfigException;

import java.util.ArrayList;
import java.util.List;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code worklist-order} (px/s118 fx1): the orders {@code topo} and
 * {@code lrf} poll the pending pointers by their priority and solve to the
 * same facts as {@code fifo}; the progress counters line gives the polls by
 * kind, derived from the counters kept anyway.
 */
class WorkListOrderTest {

    /**
     * The trial's work list and points-to set options that change how
     * pending entries are held and shared.
     */
    private static final String TRIAL = "call-hubs:true;share-points-to-sets:true;"
            + "pack-cold-deltas:1;pack-cold-sets:1;";

    private final CSObj[] objects = TestElements.objects(64);

    private final PointsToSetFactory factory =
            new PointsToSetFactory(TestElements.indexer(objects));

    private final Pointer[] pointers = IntStream.range(0, 6)
            .mapToObj(TestElements::pointer).toArray(Pointer[]::new);

    @AfterEach
    void restoreHook() {
        ProgressProbePlugin.hookIntervalNanos = ProgressProbePlugin.NO_HOOK;
    }

    @ParameterizedTest
    @CsvSource({"basic,Cycle,ci,", "basic,Cycle,1-obj,", "basic,Cycle,1-call,",
            "basic,Cycle,1-mixed,",
            "basic,LinkedQueue,ci,", "basic,LinkedQueue,1-obj,", "basic,LinkedQueue,1-call,",
            "basic,LinkedQueue,1-mixed,",
            "basic,Dispatch2,ci,", "basic,Dispatch2,1-obj,", "basic,Dispatch2,1-call,",
            "basic,Dispatch2,1-mixed,",
            "fan,FanOut,ci,", "fan,FanOut,1-obj,", "fan,FanOut,1-call,", "fan,FanOut,1-mixed,",
            "basic,LinkedQueue,1-mixed," + TRIAL, "fan,FanOut,1-mixed," + TRIAL,
            "basic,Dispatch2,1-call," + TRIAL})
    void everyOrderKeepsTheFacts(String dir, String main, String cs, @Nullable String extra) {
        String options = extra == null ? "" : extra;
        List<String> fifo = facts(dir, main, cs, options + "worklist-order:fifo;");
        assertFalse(fifo.isEmpty(), "no facts");
        assertEquals(fifo, facts(dir, main, cs, options), "fifo is the default");
        for (String order : List.of("topo", "lrf")) {
            List<String> ordered = facts(dir, main, cs, options + "worklist-order:" + order + ";");
            assertEquals(String.join("\n", fifo), String.join("\n", ordered), order);
        }
    }

    @Test
    void theRanksFollowTheComponentsSourcesFirst() {
        // 0 -> 1 <-> 2 -> 3, 4 alone, index 5 without a pointer
        addEdge(0, 1);
        addEdge(1, 2);
        addEdge(2, 1);
        addEdge(2, 3);
        Pointer[] byIndex = {pointers[0], pointers[1], pointers[2], pointers[3], pointers[4], null};
        assertArrayEquals(new int[]{2, 3, 3, 4, 1, 0}, PfgTopoRanks.of(byIndex));
    }

    @Test
    void lrfPollsTheLeastRecentlyPolledFirst() {
        WorkList list = new WorkList(factory, true, true, 0);
        PollPriority priority = PollPriority.of(WorkListOrder.LRF, source(3, 3));
        list.orderPolls(priority);
        list.addEntry(pointers[2], set(0, 1));
        list.addEntry(pointers[0], set(1, 2));
        // never polled: by index
        assertEquals(List.of("p0 1", "p2 1"), pollAll(list));
        list.addEntry(pointers[2], set(0, 2));
        list.addEntry(pointers[1], set(0, 3));
        list.addEntry(pointers[0], set(0, 4));
        // a merge into a pending entry keeps its place and takes the objects
        list.addEntry(pointers[1], set(10, 12));
        // p1 never polled, then p0 and p2 in the order of their last polls
        assertEquals(List.of("p1 5", "p0 4", "p2 2"), pollAll(list));
    }

    @Test
    void topoPollsTheSourcesFirstAndNewPointersBeforeThem() {
        // 2 -> 1 -> 0
        addEdge(2, 1);
        addEdge(1, 0);
        WorkList list = new WorkList(factory, true, true, 0);
        list.orderPolls(PollPriority.of(WorkListOrder.TOPO, source(3, 3)));
        list.addEntry(pointers[0], set(0, 1));
        list.addEntry(pointers[1], set(0, 2));
        list.addEntry(pointers[2], set(0, 3));
        assertEquals(List.of("p2 3", "p1 2", "p0 1"), pollAll(list));
        list.addEntry(pointers[0], set(0, 1));
        list.addEntry(pointers[1], set(0, 1));
        // index 3 was not ranked, and the count stays below the next ranking
        list.addEntry(pointers[3], set(0, 1));
        assertEquals(List.of("p3 1", "p1 1", "p0 1"), pollAll(list));
    }

    @Test
    void theOrderIsSetOnAnEmptyWorkListOnce() {
        WorkList list = new WorkList(factory, true, true, 0);
        list.addEntry(pointers[0], set(0, 1));
        assertThrows(IllegalStateException.class,
                () -> list.orderPolls(PollPriority.of(WorkListOrder.LRF, source(1, 1))));
        WorkList empty = new WorkList(factory, true, true, 0);
        empty.orderPolls(PollPriority.of(WorkListOrder.LRF, source(1, 1)));
        assertThrows(IllegalStateException.class,
                () -> empty.orderPolls(PollPriority.of(WorkListOrder.LRF, source(1, 1))));
    }

    @Test
    void theOptionValuesAreChecked() {
        assertEquals(WorkListOrder.FIFO, WorkListOrder.of("fifo"));
        assertEquals(WorkListOrder.TOPO, WorkListOrder.of("topo"));
        assertEquals(WorkListOrder.LRF, WorkListOrder.of("lrf"));
        assertThrows(ConfigException.class, () -> WorkListOrder.of("lifo"));
        assertEquals(null, PollPriority.of(WorkListOrder.FIFO, source(1, 1)));
    }

    @Test
    void theProgressCountersGiveThePollsByKind() {
        ProgressProbePlugin.clear();
        ProgressProbePlugin.hookIntervalNanos = 1;
        try {
            Main.main("-cp", "src/test/resources/pta",
                    "-cp", "src/test/resources/pta/basic",
                    "-m", "Assign",
                    "-a", "pta=cs:1-call;only-app:true;implicit-entries:false;"
                            + "progress-interval:60;"
                            + "plugins:[pascal.taie.analysis.pta.core.solver.ProgressProbePlugin];");
        } finally {
            ProgressProbePlugin.detachAppender();
        }
        List<String> messages = ProgressProbePlugin.loggedMessages.stream()
                .filter(m -> m.startsWith("PTA progress: ")
                        || m.startsWith("Work list counters at progress: "))
                .toList();
        assertTrue(messages.size() >= 2, "the probe reaches the progress line");
        long lastPointerPolls = 0;
        long lastCallPolls = 0;
        for (int i = 0; i < messages.size(); i += 2) {
            long iterations = value(messages.get(i), "iterations");
            String counters = messages.get(i + 1);
            long pointerPolls = value(counters, "pointer_polls");
            long callPolls = value(counters, "call_polls");
            assertEquals(value(counters, "new_entries") - value(counters, "pending_pointers"),
                    pointerPolls, counters);
            // the probe's line is logged at the head of an iteration
            assertEquals(iterations - 1, pointerPolls + callPolls, counters);
            assertTrue(pointerPolls >= lastPointerPolls && callPolls >= lastCallPolls, counters);
            lastPointerPolls = pointerPolls;
            lastCallPolls = callPolls;
        }
        assertTrue(lastPointerPolls > 0 && lastCallPolls > 0, "both kinds are polled");
    }

    private static long value(String line, String key) {
        Matcher m = Pattern.compile(" " + key + "=(-?[0-9]+)").matcher(" " + line);
        assertTrue(m.find(), key + " in " + line);
        return Long.parseLong(m.group(1));
    }

    private void addEdge(int from, int to) {
        pointers[from].addEdge(new PointerFlowEdge(FlowKind.LOCAL_ASSIGN,
                pointers[from], pointers[to]));
    }

    private PollPriority.PointerSource source(int count, int ranked) {
        return new PollPriority.PointerSource() {
            @Override
            public int count() {
                return count;
            }

            @Override
            public @Nullable Pointer[] byIndex() {
                Pointer[] byIndex = new Pointer[ranked];
                System.arraycopy(pointers, 0, byIndex, 0, ranked);
                return byIndex;
            }
        };
    }

    private PointsToSet set(int from, int to) {
        PointsToSet set = factory.make();
        for (int i = from; i < to; ++i) {
            set.addObject(objects[i]);
        }
        return set;
    }

    private static List<String> pollAll(WorkList list) {
        List<String> polled = new ArrayList<>();
        while (list.pointerEntryCount() > 0) {
            Pointer p = list.pollPointer();
            polled.add("p" + p.getIndex() + " " + list.takePolledDelta().size());
        }
        return polled;
    }

    private static List<String> facts(String dir, String main, String cs, String options) {
        Probe.EVENTS.clear();
        // the fixtures of basic call PTAAssert, which lies in the parent directory
        Main.main("-cp", "src/test/resources/pta", "-cp", "src/test/resources/pta/" + dir,
                "-m", main,
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:true;"
                        + "distinguish-string-constants:all;" + options
                        + "plugins:[" + Probe.class.getName() + "];");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        List<String> pointsTo = new ArrayList<>();
        for (CSVar v : pta.getCSVars()) {
            PointsToSet pts = v.getPointsToSet();
            pointsTo.add(v + " -> " + (pts == null ? List.of() : pts.objects()
                    .map(Object::toString).sorted().toList()));
        }
        pointsTo.sort(null);
        return Stream.concat(Probe.EVENTS.stream().sorted(), pointsTo.stream()).toList();
    }

    /**
     * Records the CS methods and the CS call edges.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            EVENTS.add("method " + csMethod);
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EVENTS.add("edge " + edge);
        }
    }
}
