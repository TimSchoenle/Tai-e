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
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code probe-snapshot}: a solve stopped by its time limit
 * writes every table in its format; a solve that reaches its fixed point,
 * and a stopped solve without the option, write nothing.
 */
class ProbeSnapshotTest {

    /** The new points-to set the fixture plugin sleeps at. */
    private static final int STOP_AT = 5;

    private static final String SNAPSHOT_LINE = "Probe snapshot";

    private static final List<String> SUMMARY_COUNTERS = List.of(
            "elapsed_s", "iterations", "pending_pointers", "pending_call_edges",
            "cs_methods", "methods", "cs_call_edges", "pointers", "heap_used_mb");

    private static final List<String> TABLES = List.of(
            "summary.tsv", "context-kinds.tsv", "contexts-per-method.tsv",
            "edges-per-site.tsv", "edges-per-callee.tsv", "pts-per-method.tsv",
            "pts-per-field.tsv", "pending-per-owner.tsv", "arrays-per-site.tsv",
            "array-access-sites.tsv");

    private static final String ARRAYS_HEADER =
            "object\telement_type\tcs_arrays\tpts_sum\tpts_max\tload_out_edges";

    private static final String ACCESS_HEADER = "method\tstmt\tline\tkind\tself_store_skipped"
            + "\tstatement\tcs_bases\tbase_fanout\tset_size\tfanout_x_set";

    private static final Set<String> OWNER_KINDS = Set.of(
            "method", "instance-field", "static-field", "array", "mock", "other");

    /** The log of the last solve (ProgressProbePlugin's appender). */
    private final List<String> logged = ProgressProbePlugin.loggedMessages;

    @AfterEach
    void reset() {
        SnapshotStopPlugin.stopAt = SnapshotStopPlugin.NEVER;
        ProgressProbePlugin.detachAppender();
    }

    private static void solve(int stopAt, String extraOptions) {
        SnapshotStopPlugin.stopAt = stopAt;
        ProgressProbePlugin.clear();
        Main.main("-cp", "src/test/resources/pta",
                "-cp", "src/test/resources/pta/basic",
                "-m", "LinkedQueue",
                "-a", "pta=cs:1-obj;only-app:true;implicit-entries:false;"
                        + extraOptions
                        + "plugins:[pascal.taie.analysis.pta.core.solver.SnapshotStopPlugin,"
                        + "pascal.taie.analysis.pta.core.solver.ProgressProbePlugin];");
    }

    private static String option(Path dir) {
        return "probe-snapshot:" + dir.toString().replace('\\', '/') + ";";
    }

    /**
     * A time-limit stop writes every table in its format. The methods row
     * count is a lower bound: the CS methods of the snapshot include the
     * methods that {@code only-app} ignores, which the solver's
     * reachable-method counter leaves out (s118 ruling on cx20's first run:
     * the test that expected one row per method had a wrong expectation and
     * was removed).
     */
    @Test
    void aTimeLimitStopWritesEveryTableWithIgnoredMethodsAsRows(@TempDir Path tmp)
            throws IOException {
        Path dir = tmp.resolve("snap");
        solve(STOP_AT, "time-limit:1;" + option(dir));
        assertTrue(SnapshotStopPlugin.stopped, "the fixture stops the solve by the time limit");
        for (String table : TABLES) {
            assertTrue(Files.isRegularFile(dir.resolve(table)), table);
        }
        try (var files = Files.list(dir)) {
            assertEquals(TABLES.size(), files.count(), "no other file");
        }
        assertTrue(logged.stream().anyMatch(m -> m.startsWith("Probe snapshot written to ")));

        Map<String, Long> summary = summary(dir);
        assertEquals(SUMMARY_COUNTERS, new ArrayList<>(summary.keySet()));
        assertTrue(summary.get("elapsed_s") >= 1, "stopped after the one-second limit");
        assertTrue(summary.get("iterations") > 0);
        assertTrue(summary.get("cs_methods") > 0);

        List<String[]> kinds = table(dir, "context-kinds.tsv", "kind\tcs_methods", 1);
        assertEquals(ProbeSnapshot.KINDS, kinds.stream().map(r -> r[0]).toList());
        assertEquals(summary.get("cs_methods"), sum(kinds, 1));

        List<String[]> contexts = table(dir, "contexts-per-method.tsv",
                "method\tcontexts\tempty\tcall-site\tobject\ttype\tcreation\tmixed\tother", 8);
        assertFalse(contexts.isEmpty());
        sortedDown(contexts, 1);
        for (String[] row : contexts) {
            long byKind = 0;
            for (int c = 2; c < row.length; ++c) {
                byKind += Long.parseLong(row[c]);
            }
            assertEquals(Long.parseLong(row[1]), byKind, "kinds sum to the contexts");
        }
        assertEquals(summary.get("cs_methods"), sum(contexts, 1));
        assertTrue(contexts.size() >= summary.get("methods"), "a row per reachable method");

        List<String[]> callees = table(dir, "edges-per-callee.tsv",
                "callee\tcs_edges\tcs_callees", 2);
        sortedDown(callees, 1);
        assertEquals(summary.get("cs_call_edges"), sum(callees, 1));
        List<String[]> sites = table(dir, "edges-per-site.tsv",
                "caller\tsite\tline\tinvoked\tcs_edges", 1);
        sortedDown(sites, 4);
        assertEquals(summary.get("cs_call_edges"), sum(sites, 4));
        for (String[] row : sites) {
            Integer.parseInt(row[1]);
            Integer.parseInt(row[2]);
        }

        List<String[]> ptsMethods = table(dir, "pts-per-method.tsv",
                "method\tcs_vars\tpts_sum\tpts_max", 3);
        assertFalse(ptsMethods.isEmpty());
        sortedDown(ptsMethods, 2);
        for (String[] row : ptsMethods) {
            assertTrue(Long.parseLong(row[1]) >= 1);
            assertTrue(Long.parseLong(row[3]) <= Long.parseLong(row[2]));
        }
        List<String[]> ptsFields = table(dir, "pts-per-field.tsv",
                "kind\towner\tpointers\tpts_sum\tpts_max", 3);
        sortedDown(ptsFields, 3);
        for (String[] row : ptsFields) {
            assertTrue(OWNER_KINDS.contains(row[0]) && !"method".equals(row[0]), row[0]);
            assertTrue(Long.parseLong(row[4]) <= Long.parseLong(row[3]));
        }

        List<String[]> pending = table(dir, "pending-per-owner.tsv",
                "kind\towner\tpending", 1);
        sortedDown(pending, 2);
        for (String[] row : pending) {
            assertTrue(OWNER_KINDS.contains(row[0]), row[0]);
        }
        assertEquals(summary.get("pending_pointers"), sum(pending, 2));

        for (String[] row : arrays(dir)) {
            assertTrue(Long.parseLong(row[2]) >= 1, "an array row has a CS array");
        }
        for (String[] row : accessSites(dir)) {
            assertEquals(ProbeSnapshot.NOT_ASKED, row[4], "the option is off");
            assertTrue(Long.parseLong(row[9])
                    <= Long.parseLong(row[7]) * Long.parseLong(row[8]));
        }
    }

    /** Writes the snapshot at the fixed point, into {@link #dir}. */
    public static class FinishSnapshot implements Plugin {

        static Path dir = Path.of("unset");

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            ((DefaultSolver) solver).writeProbeSnapshot(dir);
        }
    }

    private static void solveSelfStores(Path dir, String extraOptions) {
        FinishSnapshot.dir = dir;
        Main.main("-cp", "src/test/resources/pta/selfstores", "-m", "SelfStores",
                "-a", "pta=cs:ci;implicit-entries:false;only-app:true;" + extraOptions
                        + "plugins:[" + FinishSnapshot.class.getName() + "];");
    }

    /**
     * The two array tables of the fixture of {@link ArraySelfStoresTest} at
     * its fixed point, without contexts: the rows of one context each, the
     * {@code Object[][]} array, the self stores of {@code swap} and
     * {@code viaCopy} and the kept stores.
     */
    @Test
    void theArrayTablesAtTheFixedPointOfTheSelfStoresFixture(@TempDir Path tmp)
            throws IOException {
        Path off = tmp.resolve("off");
        solveSelfStores(off, "");
        Path on = tmp.resolve("on");
        solveSelfStores(on, "array-self-stores:true;");
        List<Path> dirs = List.of(off, on);
        long[] objectSums = new long[dirs.size()];
        for (int at = 0; at < dirs.size(); ++at) {
            Path dir = dirs.get(at);
            List<String[]> arrays = arrays(dir);
            assertTrue(arrays.stream().allMatch(r -> "1".equals(r[2])), "one context each");
            List<String[]> rows = arrays.stream()
                    .filter(r -> "java.lang.Object[]".equals(r[1])).toList();
            assertEquals(1, rows.size(), "the Object[][] array");
            assertEquals("2", rows.get(0)[3]);
            assertEquals("2", rows.get(0)[4]);
            assertTrue(Long.parseLong(rows.get(0)[5]) >= 1, "the load of a row");
            objectSums[at] = arrays.stream().filter(r -> "java.lang.Object".equals(r[1]))
                    .mapToLong(r -> Long.parseLong(r[3])).sum();

            List<String[]> sites = accessSites(dir);
            for (String[] row : sites) {
                assertEquals("1", row[6], "one context each");
                assertEquals(Long.parseLong(row[7]) * Long.parseLong(row[8]),
                        Long.parseLong(row[9]));
            }
            if (at == 0) {
                assertTrue(sites.stream().allMatch(r -> ProbeSnapshot.NOT_ASKED.equals(r[4])));
                continue;
            }
            assertTrue(sites.stream().filter(r -> "load".equals(r[3]))
                    .allMatch(r -> ProbeSnapshot.NOT_ASKED.equals(r[4])));
            List<String[]> swap = stores(sites, "swap");
            assertEquals(List.of("yes", "yes"), swap.stream().map(r -> r[4]).toList());
            assertTrue(swap.stream().allMatch(r -> "2".equals(r[7])), "xs and ys");
            assertEquals(List.of("yes", "yes"),
                    stores(sites, "viaCopy").stream().map(r -> r[4]).toList());
            for (String method : List.of("reassigned", "inLoop", "loopCarried",
                    "loopCarriedCast")) {
                assertEquals(List.of("no"),
                        stores(sites, method).stream().map(r -> r[4]).toList(), method);
            }
        }
        assertTrue(objectSums[1] < objectSums[0], "on leaves elements out");
    }

    /**
     * @return the store rows of a method of the SelfStores fixture
     */
    private static List<String[]> stores(List<String[]> sites, String method) {
        return sites.stream()
                .filter(r -> "store".equals(r[3]) && r[0].startsWith("<SelfStores: ")
                        && r[0].contains(" " + method + "("))
                .toList();
    }

    private static List<String[]> arrays(Path dir) throws IOException {
        List<String[]> rows = table(dir, "arrays-per-site.tsv", ARRAYS_HEADER, 4);
        sortedDown(rows, 3);
        for (String[] row : rows) {
            assertTrue(Long.parseLong(row[4]) <= Long.parseLong(row[3]));
        }
        return rows;
    }

    private static List<String[]> accessSites(Path dir) throws IOException {
        List<String[]> rows = table(dir, "array-access-sites.tsv", ACCESS_HEADER, 4);
        sortedDown(rows, 9);
        for (String[] row : rows) {
            Integer.parseInt(row[1]);
            Integer.parseInt(row[2]);
            assertTrue(Set.of("store", "load").contains(row[3]), row[3]);
            assertTrue(Set.of(ProbeSnapshot.NOT_ASKED, "yes", "no").contains(row[4]), row[4]);
        }
        return rows;
    }

    @Test
    void aSolveThatReachesItsFixedPointWritesNothing(@TempDir Path tmp) {
        Path dir = tmp.resolve("snap");
        solve(SnapshotStopPlugin.NEVER, "time-limit:600;" + option(dir));
        assertFalse(SnapshotStopPlugin.stopped);
        assertFalse(Files.exists(dir), "no snapshot without a stop");
        assertTrue(logged.stream().noneMatch(m -> m.startsWith(SNAPSHOT_LINE)));
    }

    @Test
    void offWritesNothingAtATimeLimitStop() {
        solve(STOP_AT, "time-limit:1;");
        assertTrue(SnapshotStopPlugin.stopped, "the fixture stops the solve by the time limit");
        assertTrue(logged.stream().noneMatch(m -> m.startsWith(SNAPSHOT_LINE)));
    }

    // ---------- table readers ----------

    private static Map<String, Long> summary(Path dir) throws IOException {
        Map<String, Long> summary = Maps.newLinkedHashMap();
        for (String[] row : table(dir, "summary.tsv", "counter\tvalue", 1)) {
            summary.put(row[0], Long.parseLong(row[1]));
        }
        return summary;
    }

    /**
     * @return the rows of a table, checked: the header, the column count of
     * every row, at most {@link ProbeSnapshot#TOP} rows, and the last
     * {@code numbers} columns are non-negative integers
     */
    private static List<String[]> table(Path dir, String name, String header, int numbers)
            throws IOException {
        List<String> lines = Files.readAllLines(dir.resolve(name), StandardCharsets.UTF_8);
        assertFalse(lines.isEmpty(), name);
        assertEquals(header, lines.get(0), name);
        int columns = header.split("\t", -1).length;
        List<String[]> rows = new ArrayList<>();
        for (String line : lines.subList(1, lines.size())) {
            String[] row = line.split("\t", -1);
            assertEquals(columns, row.length, name + ": " + line);
            for (int c = columns - numbers; c < columns; ++c) {
                assertTrue(Long.parseLong(row[c]) >= 0, name + ": " + line);
            }
            rows.add(row);
        }
        assertTrue(rows.size() <= ProbeSnapshot.TOP, name);
        return rows;
    }

    private static void sortedDown(List<String[]> rows, int column) {
        for (int i = 1; i < rows.size(); ++i) {
            assertTrue(Long.parseLong(rows.get(i - 1)[column])
                    >= Long.parseLong(rows.get(i)[column]), "descending order");
        }
    }

    private static long sum(List<String[]> rows, int column) {
        return rows.stream().mapToLong(r -> Long.parseLong(r[column])).sum();
    }

}
