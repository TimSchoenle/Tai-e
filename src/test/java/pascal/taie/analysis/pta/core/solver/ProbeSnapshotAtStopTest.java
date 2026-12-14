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
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.analysis.pta.plugin.Plugin;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code probe-snapshot-at-stop}: a solve stopped by its time
 * limit writes the probe snapshot when the time limit ends the main loop,
 * before the plugins' phase-end work, and names that cut in one summary
 * row; without the option the snapshot is written after the phase end, as
 * before; a solve that reaches its fixed point writes nothing either way.
 */
class ProbeSnapshotAtStopTest {

    /** The new points-to set the fixture plugin sleeps at. */
    private static final int STOP_AT = 5;

    private static final String WRITTEN = "Probe snapshot written to ";

    private static final List<String> SUMMARY_COUNTERS = List.of(
            "elapsed_s", "iterations", "pending_pointers", "pending_call_edges",
            "cs_methods", "methods", "cs_call_edges", "pointers", "heap_used_mb");

    private static final String CUT_ROW = "cut\ttime-limit, before phase end";

    /** The log of the last solve (ProgressProbePlugin's appender). */
    private final List<String> logged = ProgressProbePlugin.loggedMessages;

    /**
     * Records whether the snapshot summary exists in {@link #dir} at the
     * first phase end after the fixture slept past the time limit: the
     * phase end that runs after the stop.
     */
    public static class PhaseEndWatch implements Plugin {

        static volatile Path dir = Path.of("unset");

        /** Phase ends seen after the stop in the last solve. */
        static volatile int phaseEnds;

        /** Whether the summary existed at the first phase end after the stop. */
        static volatile boolean summaryAtPhaseEndAfterStop;

        @Override
        public void onStart() {
            phaseEnds = 0;
            summaryAtPhaseEndAfterStop = false;
        }

        @Override
        public void onPhaseFinish() {
            if (SnapshotStopPlugin.slept && phaseEnds++ == 0) {
                summaryAtPhaseEndAfterStop = Files.exists(dir.resolve(ProbeSnapshot.SUMMARY));
            }
        }
    }

    @AfterEach
    void reset() {
        SnapshotStopPlugin.stopAt = SnapshotStopPlugin.NEVER;
        ProgressProbePlugin.detachAppender();
    }

    private static void solve(int stopAt, Path dir, String extraOptions) {
        SnapshotStopPlugin.stopAt = stopAt;
        PhaseEndWatch.dir = dir;
        ProgressProbePlugin.clear();
        Main.main("-cp", "src/test/resources/pta",
                "-cp", "src/test/resources/pta/basic",
                "-m", "LinkedQueue",
                "-a", "pta=cs:1-obj;only-app:true;implicit-entries:false;"
                        + extraOptions
                        + "plugins:[pascal.taie.analysis.pta.core.solver.SnapshotStopPlugin,"
                        + PhaseEndWatch.class.getName() + ","
                        + "pascal.taie.analysis.pta.core.solver.ProgressProbePlugin];");
    }

    private static String snapshot(Path dir) {
        return "probe-snapshot:" + dir.toString().replace('\\', '/') + ";";
    }

    private static List<String> summaryLines(Path dir) throws IOException {
        return Files.readAllLines(dir.resolve(ProbeSnapshot.SUMMARY), StandardCharsets.UTF_8);
    }

    private static List<String> keys(List<String> lines) {
        return lines.subList(1, lines.size()).stream()
                .map(l -> l.substring(0, l.indexOf('\t'))).toList();
    }

    private long written() {
        return logged.stream().filter(m -> m.startsWith(WRITTEN)).count();
    }

    @Test
    void atStopTheSnapshotIsWrittenBeforeThePhaseEndAndNamesTheCut(@TempDir Path tmp)
            throws IOException {
        Path dir = tmp.resolve("snap");
        solve(STOP_AT, dir, "time-limit:1;" + snapshot(dir) + "probe-snapshot-at-stop:true;");
        assertTrue(SnapshotStopPlugin.stopped, "the fixture stops the solve by the time limit");
        assertEquals(1, PhaseEndWatch.phaseEnds, "one phase end after the stop");
        assertTrue(PhaseEndWatch.summaryAtPhaseEndAfterStop,
                "the snapshot exists when the phase-end plugins run");
        List<String> lines = summaryLines(dir);
        assertEquals("counter\tvalue", lines.get(0));
        assertEquals(CUT_ROW, lines.get(lines.size() - 1), "the last row names the cut");
        List<String> counters = keys(lines.subList(0, lines.size() - 1));
        assertEquals(SUMMARY_COUNTERS, counters, "the counters are unchanged");
        assertEquals(1, written(), "written once, not again after the phase end");
        assertTrue(logged.stream().noneMatch(m -> m.startsWith("Probe snapshot to ")),
                "no failed second write");
    }

    @Test
    void withoutTheOptionTheSnapshotIsWrittenAfterThePhaseEndAsBefore(@TempDir Path tmp)
            throws IOException {
        Path dir = tmp.resolve("snap");
        solve(STOP_AT, dir, "time-limit:1;" + snapshot(dir));
        assertTrue(SnapshotStopPlugin.stopped, "the fixture stops the solve by the time limit");
        assertEquals(1, PhaseEndWatch.phaseEnds, "one phase end after the stop");
        assertFalse(PhaseEndWatch.summaryAtPhaseEndAfterStop,
                "no snapshot yet when the phase-end plugins run");
        assertEquals(SUMMARY_COUNTERS, keys(summaryLines(dir)), "no cut row");
        assertEquals(1, written());
    }

    @Test
    void aSolveThatReachesItsFixedPointWritesNothingWithTheOption(@TempDir Path tmp) {
        Path dir = tmp.resolve("snap");
        solve(SnapshotStopPlugin.NEVER, dir,
                "time-limit:600;" + snapshot(dir) + "probe-snapshot-at-stop:true;");
        assertFalse(SnapshotStopPlugin.stopped);
        assertFalse(Files.exists(dir), "no snapshot without a stop");
        assertEquals(0, written());
    }

    @Test
    void theOptionWithoutASnapshotDirectoryEndsTheRun(@TempDir Path tmp) {
        RuntimeException failed = assertThrows(RuntimeException.class,
                () -> solve(SnapshotStopPlugin.NEVER, tmp.resolve("snap"),
                        "time-limit:600;probe-snapshot-at-stop:true;"));
        Throwable cause = failed;
        while (cause.getCause() != null && !(cause instanceof IllegalArgumentException)) {
            cause = cause.getCause();
        }
        assertTrue(cause instanceof IllegalArgumentException, failed.toString());
        assertTrue(cause.getMessage().startsWith("probe-snapshot-at-stop"), cause.getMessage());
    }

    @Test
    void atEndASolveThatReachesItsFixedPointWritesTheSnapshotWithTheCutRow(@TempDir Path tmp)
            throws IOException {
        Path dir = tmp.resolve("snap");
        solve(SnapshotStopPlugin.NEVER, dir,
                "time-limit:600;" + snapshot(dir) + "probe-snapshot-at-end:true;");
        assertFalse(SnapshotStopPlugin.stopped);
        List<String> lines = summaryLines(dir);
        assertEquals("cut\tfixed point", lines.get(lines.size() - 1), "the last row names the cut");
        assertEquals("pending_pointers\t0", lines.get(3), "nothing pending at the fixed point");
        assertEquals(SUMMARY_COUNTERS, keys(lines.subList(0, lines.size() - 1)));
        assertEquals(1, written());
    }

    @Test
    void atEndAStoppedSolveWritesOnceAsWithoutIt(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve(STOP_AT, dir, "time-limit:1;" + snapshot(dir) + "probe-snapshot-at-end:true;");
        assertTrue(SnapshotStopPlugin.stopped);
        assertEquals(SUMMARY_COUNTERS, keys(summaryLines(dir)), "no cut row");
        assertEquals(1, written());
    }

    @Test
    void atEndWithoutASnapshotDirectoryEndsTheRun(@TempDir Path tmp) {
        RuntimeException failed = assertThrows(RuntimeException.class,
                () -> solve(SnapshotStopPlugin.NEVER, tmp.resolve("snap"),
                        "time-limit:600;probe-snapshot-at-end:true;"));
        Throwable cause = failed;
        while (cause.getCause() != null && !(cause instanceof IllegalArgumentException)) {
            cause = cause.getCause();
        }
        assertTrue(cause instanceof IllegalArgumentException, failed.toString());
        assertTrue(cause.getMessage().startsWith("probe-snapshot-at-end"), cause.getMessage());
    }
}
