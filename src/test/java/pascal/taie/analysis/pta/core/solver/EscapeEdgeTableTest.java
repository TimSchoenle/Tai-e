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
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.regex.Pattern;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code probe-escape-edges} of the probe snapshot: the pointer
 * flow edges that move reflection member mock objects from pointers declared
 * {@code Method}/{@code Field}/{@code Constructor} to pointers of another
 * declared type (escape-edges.tsv) and back (escape-returns.tsv), per pair of
 * sites and edge kind, counted by the member objects of the target that the
 * source holds too (a Method-typed mock object that is no member does not
 * count), with a cap on the membership tests (escape-scan.tsv says how far
 * each scan got). Without the option or without {@code probe-snapshot} no
 * escape table is written.
 */
class EscapeEdgeTableTest {

    private static final String FIXTURE = "src/test/resources/pta/escapeedges";

    private static final String MAIN = "<EscapeEdges: void main(java.lang.String[])>";

    private static final String METHODS = "var methods in " + MAIN;

    private static final String FIELDS = "var fields in " + MAIN;

    private static void solve(String extraOptions) {
        Main.main("-cp", FIXTURE, "-m", "EscapeEdges",
                "-a", "pta=only-app:true;implicit-entries:false;"
                        + extraOptions
                        + "plugins:[" + EscapeEdgeFixturePlugin.class.getName() + "];");
    }

    private static String snapshot(Path dir) {
        return "probe-snapshot:" + dir.toString().replace('\\', '/') + ";"
                + "probe-snapshot-at-end:true;";
    }

    private static List<String> table(Path dir, String file) throws IOException {
        return Files.readAllLines(dir.resolve(file), StandardCharsets.UTF_8);
    }

    private static void row(String row, String source, String targetRegex, String kind,
                            String carried, String targetSize, String csEdges) {
        String[] cells = row.split("\t", -1);
        assertEquals(6, cells.length, row);
        assertEquals(source, cells[0], row);
        assertTrue(Pattern.matches(targetRegex, cells[1]), row);
        assertEquals(kind, cells[2], row);
        assertEquals(carried, cells[3], row);
        assertEquals(targetSize, cells[4], row);
        assertEquals(csEdges, cells[5], row);
    }

    /**
     * @return the cells of the scan row of a table
     */
    private static String[] scanRow(Path dir, String table) throws IOException {
        List<String> rows = table(dir, EscapeEdgeTable.SCAN);
        assertEquals(EscapeEdgeTable.SCAN_HEADER, rows.get(0));
        assertEquals(5, rows.size(), String.join("\n", rows));
        for (String row : rows.subList(1, rows.size())) {
            String[] cells = row.split("\t", -1);
            if (cells[0].equals(table)) {
                assertEquals(8, cells.length, row);
                return cells;
            }
        }
        throw new AssertionError("no scan row " + table + " in " + rows);
    }

    @Test
    void escapesAndReturnsAreListedByCarriedMemberObjects(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve("cs:ci;" + snapshot(dir) + "probe-escape-edges:1000;");
        List<String> rows = table(dir, EscapeEdgeTable.EDGES);
        assertEquals(EscapeEdgeTable.HEADER, rows.get(0));
        assertEquals(7, rows.size(), String.join("\n", rows));
        // the non-member Method mock is in each target of methods, not counted
        row(rows.get(1), METHODS, Pattern.quote("field <EscapeEdges: java.lang.Object any>"),
                "STATIC_STORE", "3", "4", "1");
        row(rows.get(2), METHODS, Pattern.quote(
                        "var member in <EscapeEdges: void takeMember(java.lang.reflect.Member)>"),
                "PARAMETER_PASSING", "3", "4", "1");
        row(rows.get(3), METHODS, Pattern.quote("var p in <EscapeEdges: void take(java.lang.Object)>"),
                "PARAMETER_PASSING", "3", "4", "1");
        row(rows.get(4), FIELDS, "array NewObj\\{" + Pattern.quote(MAIN) + ".* newarray java\\.lang\\.Object\\[.*",
                "ARRAY_STORE", "1", "1", "1");
        row(rows.get(5), FIELDS, Pattern.quote("var q in <TakerA: void take(java.lang.Object)>"),
                "PARAMETER_PASSING", "1", "1", "1");
        row(rows.get(6), FIELDS, Pattern.quote("var q in <TakerB: void take(java.lang.Object)>"),
                "PARAMETER_PASSING", "1", "1", "1");
        assertFalse(String.join("\n", rows).contains("keep("), "Method to Method is no escape");
        List<String> returns = table(dir, EscapeEdgeTable.RETURNS);
        assertEquals(EscapeEdgeTable.HEADER, returns.get(0));
        assertEquals(2, returns.size(), String.join("\n", returns));
        String back = "<EscapeEdges: java.lang.reflect.Method back(java.lang.Object)>";
        row(returns.get(1), "var o in " + back, "var \\S+ in " + Pattern.quote(back),
                "CAST", "3", "4", "1");
        // per escape edge one test per member object of the source:
        // methods 3 edges x 3, fields 3 edges x 1; per return edge one per
        // object of the target (the cast xs -> again of takeArray is tested
        // too: one object, no member mock, no row)
        String[] edges = scanRow(dir, EscapeEdgeTable.EDGES);
        assertEquals(List.of("6", "6", "12", "1000", "yes"), List.of(edges).subList(2, 7));
        String[] back2 = scanRow(dir, EscapeEdgeTable.RETURNS);
        assertEquals(List.of("2", "1", "5", "1000", "yes"), List.of(back2).subList(2, 7));
    }

    @Test
    void memberArraysAreCountedInTheArrayTables(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve("cs:ci;" + snapshot(dir) + "probe-escape-edges:1000;");
        List<String> rows = table(dir, EscapeEdgeTable.ARRAY_EDGES);
        assertEquals(EscapeEdgeTable.ARRAY_HEADER, rows.get(0));
        assertEquals(2, rows.size(), String.join("\n", rows));
        String takeArray = "<EscapeEdges: void takeArray(java.lang.Object[])>";
        row(rows.get(1), "var ms in " + MAIN, Pattern.quote("var xs in " + takeArray),
                "PARAMETER_PASSING", "1", "1", "1");
        List<String> returns = table(dir, EscapeEdgeTable.ARRAY_RETURNS);
        assertEquals(2, returns.size(), String.join("\n", returns));
        row(returns.get(1), "var xs in " + takeArray, "var \\S+ in " + Pattern.quote(takeArray),
                "CAST", "1", "1", "1");
        List<String> sources = table(dir, EscapeEdgeTable.SOURCES);
        String back = "<EscapeEdges: java.lang.reflect.Method back(java.lang.Object)>";
        assertEquals(List.of(EscapeEdgeTable.SOURCES_HEADER,
                EscapeEdgeTable.EDGES + '\t' + METHODS + "\t3\t3\t3",
                EscapeEdgeTable.EDGES + '\t' + FIELDS + "\t3\t1\t3",
                EscapeEdgeTable.RETURNS + "\tvar o in " + back + "\t1\t3\t1",
                EscapeEdgeTable.ARRAY_EDGES + "\tvar ms in " + MAIN + "\t1\t1\t1",
                EscapeEdgeTable.ARRAY_RETURNS + "\tvar xs in " + takeArray + "\t1\t1\t1"),
                sources);
    }

    @Test
    void theCapStopsTheScanAfterTheLargestSources(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve("cs:ci;" + snapshot(dir) + "probe-escape-edges:10;");
        List<String> rows = table(dir, EscapeEdgeTable.EDGES);
        // methods (4 objects) before fields (1): 9 tests, then one edge of
        // fields; the next edge would pass the cap
        assertEquals(5, rows.size(), String.join("\n", rows));
        for (int i = 1; i <= 3; ++i) {
            assertTrue(rows.get(i).startsWith(METHODS + '\t'), rows.get(i));
        }
        assertTrue(rows.get(4).startsWith(FIELDS + '\t'), rows.get(4));
        String[] edges = scanRow(dir, EscapeEdgeTable.EDGES);
        assertEquals(List.of("4", "4", "10", "10", "no"), List.of(edges).subList(2, 7));
        String[] returns = scanRow(dir, EscapeEdgeTable.RETURNS);
        assertEquals("yes", returns[6]);
    }

    @Test
    void underContextsTheCsEdgesOfOneSitePairAreOneRow(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve("cs:1-call;" + snapshot(dir) + "probe-escape-edges:1000;");
        List<String> rows = table(dir, EscapeEdgeTable.EDGES);
        // the two calls take(methods) give p two contexts: two CS edges of
        // one site pair, one row
        assertEquals(7, rows.size(), String.join("\n", rows));
        row(rows.get(3), METHODS, Pattern.quote("var p in <EscapeEdges: void take(java.lang.Object)>"),
                "PARAMETER_PASSING", "3", "4", "2");
    }

    @Test
    void throughACallHubTheRelayOfTheArgumentIsTheSource(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve("cs:ci;call-hubs:true;" + snapshot(dir) + "probe-escape-edges:1000;");
        List<String> rows = table(dir, EscapeEdgeTable.EDGES);
        String all = String.join("\n", rows);
        // the relay takes the type of the argument fields: fields -> relay is
        // no escape, relay -> q is
        String relay = "relay arg 0 at " + Pattern.quote(MAIN) + " stmt \\d+ line \\d+";
        for (String taker : new String[]{"TakerA", "TakerB"}) {
            String q = Pattern.quote("var q in <" + taker + ": void take(java.lang.Object)>");
            assertTrue(rows.stream().anyMatch(r -> Pattern.matches(
                    relay + "\t" + q + "\tPARAMETER_PASSING\t1\t1\t1", r)), all);
            assertFalse(rows.stream().anyMatch(r -> r.startsWith(FIELDS + '\t')
                    && Pattern.matches(".*\t" + q + "\t.*", r)), all);
        }
    }

    @Test
    void withoutTheOptionNoEscapeTableIsWritten(@TempDir Path tmp) {
        Path dir = tmp.resolve("snap");
        solve("cs:ci;" + snapshot(dir));
        assertTrue(Files.exists(dir.resolve(ProbeSnapshot.SUMMARY)));
        assertFalse(Files.exists(dir.resolve(EscapeEdgeTable.EDGES)));
        assertFalse(Files.exists(dir.resolve(EscapeEdgeTable.RETURNS)));
        assertFalse(Files.exists(dir.resolve(EscapeEdgeTable.SCAN)));
        assertFalse(Files.exists(dir.resolve(EscapeEdgeTable.ARRAY_EDGES)));
        assertFalse(Files.exists(dir.resolve(EscapeEdgeTable.SOURCES)));
    }

    @Test
    void aNegativeCapEndsTheRun() {
        RuntimeException failed = assertThrows(RuntimeException.class,
                () -> solve("cs:ci;probe-escape-edges:-1;"));
        Throwable cause = failed;
        while (cause.getCause() != null && !(cause instanceof IllegalArgumentException)) {
            cause = cause.getCause();
        }
        assertTrue(cause instanceof IllegalArgumentException, failed.toString());
        assertTrue(cause.getMessage().startsWith(EscapeEdgeTable.OPTION), cause.getMessage());
    }
}
