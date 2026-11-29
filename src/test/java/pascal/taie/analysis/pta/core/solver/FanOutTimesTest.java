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
import pascal.taie.Main;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.New;

import java.util.List;
import java.util.concurrent.atomic.AtomicBoolean;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The fan-out time histogram: its bucket arithmetic and lines by hand, the
 * interval of its progress-time line, that the switch off creates nothing
 * and that switching it on changes no result.
 */
class FanOutTimesTest {

    @AfterEach
    void clearProperties() {
        System.clearProperty(DefaultSolver.FAN_OUT_TIMES_PROPERTY);
        System.clearProperty(DefaultSolver.FAN_OUT_TIMES_MIN_PROPERTY);
        System.clearProperty(DefaultSolver.FAN_OUT_TIMES_INTERVAL_PROPERTY);
    }

    @Test
    void timeBucketsAreLog2() {
        assertEquals(0, FanOutTimes.timeBucketOf(0));
        assertEquals(1, FanOutTimes.timeBucketOf(1));
        assertEquals(2, FanOutTimes.timeBucketOf(2));
        assertEquals(2, FanOutTimes.timeBucketOf(3));
        assertEquals(3, FanOutTimes.timeBucketOf(4));
        assertEquals(10, FanOutTimes.timeBucketOf(1023));
        assertEquals(11, FanOutTimes.timeBucketOf(1024));
        assertEquals(63, FanOutTimes.timeBucketOf(Long.MAX_VALUE));
    }

    @Test
    void minimumIsMeasuredAtAndAbove() {
        assertFalse(FanOutTimes.isMeasured(63, 64));
        assertTrue(FanOutTimes.isMeasured(64, 64));
        assertTrue(FanOutTimes.isMeasured(65, 64));
        assertFalse(FanOutTimes.isMeasured(0, 1));
        assertTrue(FanOutTimes.isMeasured(1, 1));
    }

    @Test
    void degreeBucketsHaveTheFourBounds() {
        assertEquals(0, FanOutTimes.degreeBucketOf(0));
        assertEquals(0, FanOutTimes.degreeBucketOf(63));
        assertEquals(1, FanOutTimes.degreeBucketOf(64));
        assertEquals(1, FanOutTimes.degreeBucketOf(255));
        assertEquals(2, FanOutTimes.degreeBucketOf(256));
        assertEquals(2, FanOutTimes.degreeBucketOf(1023));
        assertEquals(3, FanOutTimes.degreeBucketOf(1024));
        assertEquals(3, FanOutTimes.degreeBucketOf(Integer.MAX_VALUE));
    }

    @Test
    void recordSumsCountsTimesAndTargetsPerBucket() {
        FanOutTimes times = new FanOutTimes(1);
        times.record(64, 1000);   // time bucket 10, degree bucket 1
        times.record(64, 1023);   // time bucket 10, degree bucket 1
        times.record(300, 5000);  // time bucket 13, degree bucket 2
        times.record(2000, 1024); // time bucket 11, degree bucket 3
        times.record(70, -5);     // a negative time counts as 0: bucket 0

        assertEquals(2, times.timeCount(10));
        assertEquals(2023, times.timeNanos(10));
        assertEquals(128, times.timeTargets(10));
        assertEquals(1, times.timeCount(13));
        assertEquals(5000, times.timeNanos(13));
        assertEquals(300, times.timeTargets(13));
        assertEquals(1, times.timeCount(11));
        assertEquals(2000, times.timeTargets(11));
        assertEquals(1, times.timeCount(0));
        assertEquals(0, times.timeNanos(0));
        assertEquals(70, times.timeTargets(0));

        assertEquals(3, times.degreeCount(1));
        assertEquals(2023, times.degreeNanos(1));
        assertEquals(198, times.degreeTargets(1));
        assertEquals(1, times.degreeCount(2));
        assertEquals(5000, times.degreeNanos(2));
        assertEquals(300, times.degreeTargets(2));
        assertEquals(1, times.degreeCount(3));
        assertEquals(1024, times.degreeNanos(3));
        assertEquals(2000, times.degreeTargets(3));
        assertEquals(0, times.degreeCount(0));
    }

    @Test
    void lineListsTheNonEmptyBucketsInOrder() {
        FanOutTimes times = new FanOutTimes(1);
        assertEquals("decision: timed_fanouts=0 timed_total_us=0 big_fanouts(>=200000ns)=0"
                        + " big_total_us=0 big_share_of_timed_pct=n/a untimed_fanouts=0 untimed_edges=0"
                        + " | by time: none | by out-degree: none",
                times.line());
        times.record(64, 1_000_000);   // bucket 20, 1000 us
        times.record(300, 3_000_000);  // bucket 22, 3000 us
        assertEquals("decision: timed_fanouts=2 timed_total_us=4000 big_fanouts(>=200000ns)=2"
                        + " big_total_us=4000 big_share_of_timed_pct=100.0 untimed_fanouts=0"
                        + " untimed_edges=0"
                        + " | by time: <2^20ns: fanouts=1 total_us=1000 targets=64"
                        + "; <2^22ns: fanouts=1 total_us=3000 targets=300"
                        + " | by out-degree: 64..255: fanouts=1 total_us=1000 targets=64"
                        + " big=1 big_us=1000"
                        + "; 256..1023: fanouts=1 total_us=3000 targets=300"
                        + " big=1 big_us=3000",
                times.line());
    }

    @Test
    void bigFanOutsAreCountedPerOutDegreeBucket() {
        FanOutTimes times = new FanOutTimes(1);
        times.record(10, FanOutTimes.BIG_FANOUT_NANOS);         // bucket 0, big
        times.record(10, FanOutTimes.BIG_FANOUT_NANOS - 1);     // bucket 0, small
        times.record(100, FanOutTimes.BIG_FANOUT_NANOS - 1);    // bucket 1, small
        times.record(500, 2 * FanOutTimes.BIG_FANOUT_NANOS);    // bucket 2, big
        times.record(5000, 3 * FanOutTimes.BIG_FANOUT_NANOS);   // bucket 3, big
        times.record(5000, 5 * FanOutTimes.BIG_FANOUT_NANOS);   // bucket 3, big
        assertEquals(1, times.degreeBigCount(0));
        assertEquals(FanOutTimes.BIG_FANOUT_NANOS, times.degreeBigNanos(0));
        assertEquals(0, times.degreeBigCount(1));
        assertEquals(0, times.degreeBigNanos(1));
        assertEquals(1, times.degreeBigCount(2));
        assertEquals(2 * FanOutTimes.BIG_FANOUT_NANOS, times.degreeBigNanos(2));
        assertEquals(2, times.degreeBigCount(3));
        assertEquals(8 * FanOutTimes.BIG_FANOUT_NANOS, times.degreeBigNanos(3));
        assertEquals(4, times.bigFanOuts(), "the buckets add up to the big fan-outs");
        times.reset(0);
        for (int b = 0; b < FanOutTimes.DEGREE_BUCKETS; b++) {
            assertEquals(0, times.degreeBigCount(b));
            assertEquals(0, times.degreeBigNanos(b));
        }
    }

    @Test
    void decisionFiguresSplitAtTheBigBoundExactly() {
        FanOutTimes times = new FanOutTimes(1);
        times.record(10, FanOutTimes.BIG_FANOUT_NANOS - 1);
        times.record(10, FanOutTimes.BIG_FANOUT_NANOS);
        times.record(10, 100_000);
        times.recordUntimed(3);
        times.recordUntimed(5);
        assertEquals(3, times.timedFanOuts());
        assertEquals(499_999, times.timedNanos());
        assertEquals(1, times.bigFanOuts(), "the bound itself is big, one below it is not");
        assertEquals(200_000, times.bigNanos());
        assertEquals(2, times.untimedFanOuts());
        assertEquals(8, times.untimedTargets());
        assertEquals("decision: timed_fanouts=3 timed_total_us=499 big_fanouts(>=200000ns)=1"
                        + " big_total_us=200 big_share_of_timed_pct=40.0 untimed_fanouts=2"
                        + " untimed_edges=8", times.decisionText());
        times.reset(0);
        assertEquals(0, times.timedFanOuts());
        assertEquals(0, times.timedNanos());
        assertEquals(0, times.bigFanOuts());
        assertEquals(0, times.bigNanos());
        assertEquals(0, times.untimedFanOuts());
        assertEquals(0, times.untimedTargets());
    }

    @Test
    void dueLineFiresOnTheIntervalAndRestartsIt() {
        FanOutTimes times = new FanOutTimes(100);
        times.reset(1000);
        assertEquals(1000, times.lastLineNanos());
        assertNull(times.dueLine(1099));
        assertNotNull(times.dueLine(1100));
        assertNull(times.dueLine(1199));
        assertNotNull(times.dueLine(1200));
        times.record(64, 10);
        times.reset(5000);
        assertEquals(0, times.degreeCount(1), "reset forgets the counts");
        assertNull(times.dueLine(5099), "reset restarts the interval");
    }

    private static void solve() {
        solve("pascal.taie.analysis.pta.core.solver.ProgressProbePlugin");
    }

    private static void solve(String plugins) {
        ProgressProbePlugin.clear();
        try {
            Main.main("-cp", "src/test/resources/pta/fan", "-m", "FanOut",
                    "-a", "pta=cs:1-call;only-app:true;implicit-entries:false;"
                            + "plugins:[" + plugins + "];");
        } finally {
            // a solve that threw never reaches the plugin's onFinish
            ProgressProbePlugin.detachAppender();
        }
    }

    private static List<String> messagesStarting(String prefix) {
        return ProgressProbePlugin.loggedMessages.stream()
                .filter(m -> m.startsWith(prefix)).toList();
    }

    /**
     * Adds, when the first method is entered, an edge from the variable that
     * receives the first allocation to another variable with the transfer
     * {@link #edgeTransfer}; the edge is the first out edge, so the first
     * fan-out of that variable runs the transfer inside its timed loop.
     */
    public static class CustomEdgePlugin implements Plugin {

        static volatile Transfer edgeTransfer;

        private Solver solver;

        private boolean added;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
            ProgressProbePlugin.lastSolver = (DefaultSolver) solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            if (added) {
                return;
            }
            added = true;
            IR ir = csMethod.getMethod().getIR();
            Var source = ir.stmts()
                    .filter(New.class::isInstance)
                    .map(s -> ((New) s).getLValue())
                    .findFirst().orElseThrow();
            Var target = ir.getVar(0);
            solver.addPFGEdge(new PointerFlowEdge(FlowKind.LOCAL_ASSIGN,
                            solver.getCSManager().getCSVar(csMethod.getContext(), source),
                            solver.getCSManager().getCSVar(csMethod.getContext(), target)),
                    edgeTransfer);
        }
    }

    @Test
    void aFanOutThatThrowsIsNotRecorded() {
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_PROPERTY, "true");
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_MIN_PROPERTY, "0");
        AtomicBoolean thrown = new AtomicBoolean();
        CustomEdgePlugin.edgeTransfer = (edge, input) -> {
            // addPFGEdge applies the transfer to the still empty source set
            // at once; only a fan-out must throw
            if (input.isEmpty()) {
                return input;
            }
            thrown.set(true);
            throw new IllegalStateException("fan-out failure");
        };
        assertThrows(Throwable.class, () -> solve(CustomEdgePlugin.class.getName()));
        assertTrue(thrown.get(), "the solve reached the throwing edge in a fan-out");
        FanOutTimes times = ProgressProbePlugin.lastSolver.getFanOutTimes();
        assertNotNull(times);
        assertEquals(0, times.timedFanOuts(), "the fan-out that threw is not recorded");
        assertEquals(0, times.timedNanos());
    }

    @Test
    void aTimedFanOutTakesAtLeastTheTimeItsLoopTakes() {
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_PROPERTY, "true");
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_MIN_PROPERTY, "0");
        // the transfer runs inside the timed loop and takes 5 ms
        CustomEdgePlugin.edgeTransfer = (edge, input) -> {
            if (!input.isEmpty()) {
                try {
                    Thread.sleep(5);
                } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                }
            }
            return input;
        };
        solve(CustomEdgePlugin.class.getName());
        FanOutTimes times = ProgressProbePlugin.lastSolver.getFanOutTimes();
        assertNotNull(times);
        assertTrue(times.timedFanOuts() > 0);
        assertTrue(times.timedNanos() >= 1_000_000, "timed " + times.timedNanos() + " ns");
        assertTrue(times.bigFanOuts() > 0, "a fan-out of 5 ms is a big one");
        assertTrue(times.bigNanos() >= 1_000_000);
        assertEquals(times.timedNanos(), sumOfTimeBuckets(times));
    }

    @Test
    void theTableIsLoggedAtTheEndAndOnTheIntervalNotAtOnce() {
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_PROPERTY, "true");
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_MIN_PROPERTY, "1");
        ProgressProbePlugin.hookIntervalNanos = 1;
        try {
            // the default interval of 10 minutes has not passed: no line at a progress check
            solve();
            assertTrue(ProgressProbePlugin.progressLines > 0, "progress checks happened");
            assertTrue(messagesStarting("Fan-out times (out-degree >= 1) at ").isEmpty(),
                    "a first line must not fire at once");
            List<String> end = messagesStarting("Fan-out times (out-degree >= 1): ");
            assertEquals(1, end.size(), "one line at the end");
            assertTrue(end.get(0).contains("decision: timed_fanouts="), end.get(0));

            // an interval of 0 s: every progress check logs a line
            System.setProperty(DefaultSolver.FAN_OUT_TIMES_INTERVAL_PROPERTY, "0");
            solve();
            assertEquals(ProgressProbePlugin.progressLines,
                    messagesStarting("Fan-out times (out-degree >= 1) at ").size(),
                    "one table line per progress check");
            assertEquals(1, messagesStarting("Fan-out times (out-degree >= 1): ").size());
        } finally {
            ProgressProbePlugin.hookIntervalNanos = ProgressProbePlugin.NO_HOOK;
        }
    }

    /**
     * With an interval that never passes, no line moves the stamp, so after
     * the solve the stamp is the one {@code reset} took at the solve start,
     * between two clock readings around the solve.
     */
    @Test
    void resetStartsTheIntervalAtTheSolveStart() {
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_PROPERTY, "true");
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_MIN_PROPERTY, "1");
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_INTERVAL_PROPERTY, "1000000000");
        ProgressProbePlugin.hookIntervalNanos = 1;
        try {
            long before = System.nanoTime();
            solve();
            long after = System.nanoTime();
            assertTrue(ProgressProbePlugin.progressLines > 0, "progress checks happened");
            long stamp = ProgressProbePlugin.lastSolver.getFanOutTimes().lastLineNanos();
            assertTrue(stamp - before >= 0, "the stamp is not before the solve");
            assertTrue(after - stamp >= 0, "the stamp is not after the solve");
            assertTrue(messagesStarting("Fan-out times (out-degree >= 1) at ").isEmpty());
        } finally {
            ProgressProbePlugin.hookIntervalNanos = ProgressProbePlugin.NO_HOOK;
        }
    }

    @Test
    void switchOffCreatesNothingAndOnChangesNoResult() {
        solve();
        assertNull(ProgressProbePlugin.fanOutTimes, "switch off: no histogram");
        long iterations = ProgressProbePlugin.iterations;
        long csCallEdges = ProgressProbePlugin.csCallEdges;
        List<String> callEdges = ProgressProbePlugin.callEdges;
        List<String> pointsTo = ProgressProbePlugin.pointsTo;
        List<String> events = ProgressProbePlugin.events;
        assertFalse(events.isEmpty(), "the solve reports propagation events");
        assertTrue(iterations > 0);
        assertTrue(!pointsTo.isEmpty());

        System.setProperty(DefaultSolver.FAN_OUT_TIMES_PROPERTY, "true");
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_MIN_PROPERTY, "1");
        solve();
        FanOutTimes times = ProgressProbePlugin.fanOutTimes;
        assertNotNull(times, "switch on: a histogram");
        assertEquals(iterations, ProgressProbePlugin.iterations);
        assertEquals(csCallEdges, ProgressProbePlugin.csCallEdges);
        assertEquals(callEdges, ProgressProbePlugin.callEdges);
        assertEquals(pointsTo, ProgressProbePlugin.pointsTo);
        assertEquals(events, ProgressProbePlugin.events,
                "same new-points-to and call-edge events in the same order");

        long byTime = 0;
        for (int b = 0; b < FanOutTimes.TIME_BUCKETS; b++) {
            byTime += times.timeCount(b);
        }
        long byDegree = 0;
        for (int b = 0; b < FanOutTimes.DEGREE_BUCKETS; b++) {
            byDegree += times.degreeCount(b);
        }
        assertTrue(byTime > 0, "a minimum of 1 measures the small program's fan-outs");
        assertEquals(byTime, byDegree, "both views count the same fan-outs");
        assertEquals(byTime, times.timedFanOuts());
        assertEquals(times.timedNanos(), sumOfTimeBuckets(times));
        assertEquals(byTime, times.degreeCount(0),
                "the small program has no fan-out of 64 targets (the next test relies on it)");
    }

    @Test
    void fanOutsBelowTheMinimumAreNotMeasured() {
        System.setProperty(DefaultSolver.FAN_OUT_TIMES_PROPERTY, "true");
        solve();
        FanOutTimes times = ProgressProbePlugin.fanOutTimes;
        assertNotNull(times);
        for (int b = 0; b < FanOutTimes.TIME_BUCKETS; b++) {
            assertEquals(0, times.timeCount(b), "default minimum is "
                    + DefaultSolver.DEFAULT_FAN_OUT_TIME_MIN_DEGREE);
        }
        assertEquals(0, times.timedFanOuts());
        assertTrue(times.untimedFanOuts() > 0, "the fan-outs below the minimum are counted");
        assertTrue(times.untimedTargets() > 0, "with their edges");
    }

    private static long sumOfTimeBuckets(FanOutTimes times) {
        long sum = 0;
        for (int b = 0; b < FanOutTimes.TIME_BUCKETS; b++) {
            sum += times.timeNanos(b);
        }
        return sum;
    }
}
