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
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code probe-array-writers} of the probe snapshot: per listed
 * array allocation site (named by its text in the arrays-per-site table,
 * white space removed), the objects first added to the index pointers of
 * its arrays, by origin (a store statement, an edge such as the one of
 * {@code System.arraycopy}, or the plugin that added them directly), and
 * the arrays that took them; with {@code top=N}, the N origins that added
 * the most objects to any array. Unlisted sites have no row, and without
 * the option (or without {@code probe-snapshot}) no table is written.
 */
class ArrayWriterTableTest {

    private static final String FIXTURE = "src/test/resources/pta/arraywriters";

    private static final String MAIN = "<ArrayWriters: void main(java.lang.String[])>";

    private static final String PLUGIN =
            "pascal.taie.analysis.pta.core.solver.ArrayWriterFixturePlugin#onNewPointsToSet";

    private static final String NOPE = "NewObj{<ArrayWriters:voidnope()>[0@L1]newarrayjava.lang.Object[%v0]}";

    private static void solve(String extraOptions) {
        Main.main("-cp", FIXTURE, "-m", "ArrayWriters",
                "-a", "pta=cs:ci;only-app:true;implicit-entries:false;time-limit:1;"
                        + extraOptions
                        + "plugins:[" + ArrayWriterFixturePlugin.class.getName() + "];");
    }

    private static String snapshot(Path dir) {
        return "probe-snapshot:" + dir.toString().replace('\\', '/') + ";";
    }

    /**
     * @return the source line of the fixture that holds the marker
     */
    private static int lineOf(String marker) throws IOException {
        List<String> lines = Files.readAllLines(
                Path.of(FIXTURE, "ArrayWriters.java"), StandardCharsets.UTF_8);
        for (int i = 0; i < lines.size(); ++i) {
            if (lines.get(i).endsWith("// " + marker)) {
                return i + 1;
            }
        }
        throw new AssertionError("no marker " + marker);
    }

    /**
     * @return the pattern of the array site at the marker: its text in the
     * arrays-per-site table of a snapshot taken without the option, white
     * space removed
     */
    private static String siteOf(Path tmp, String marker) throws IOException {
        Path dir = tmp.resolve("sites-" + marker);
        solve(snapshot(dir));
        String at = "@L" + lineOf(marker) + "]";
        List<String> objects = Files.readAllLines(dir.resolve(ProbeSnapshot.ARRAYS_BY_SITE),
                        StandardCharsets.UTF_8).stream()
                .map(r -> r.split("\t", -1)[0])
                .filter(o -> o.startsWith("NewObj{" + MAIN + "[") && o.contains(at))
                .toList();
        assertEquals(1, objects.size(), objects.toString());
        return objects.get(0).replaceAll("\\s", "");
    }

    private static List<String> table(Path dir) throws IOException {
        return Files.readAllLines(dir.resolve(ArrayWriterTable.FILE), StandardCharsets.UTF_8);
    }

    private static void row(String row, String site, String kind, String originRegex,
                            String objects, String arrays) {
        String[] cells = row.split("\t", -1);
        assertEquals(5, cells.length, row);
        assertEquals(site, cells[0], row);
        assertEquals(kind, cells[1], row);
        assertTrue(Pattern.matches(originRegex, cells[2]), row);
        assertEquals(objects, cells[3], row);
        assertEquals(arrays, cells[4], row);
    }

    private static String storeAt(String marker) throws IOException {
        return Pattern.quote(MAIN) + " line " + lineOf(marker) + " stmt \\d+";
    }

    private static final String COPY = "var %native-arraycopy-temp\\d+ in " + Pattern.quote(MAIN);

    @Test
    void aStoreAndAnArraycopyWritingAListedSiteAreBothListedWithExactCounts(
            @TempDir Path tmp) throws IOException {
        String listed = siteOf(tmp, "LISTED");
        String other = siteOf(tmp, "OTHER");
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir) + "probe-array-writers:" + listed + "|" + NOPE + ";");
        List<String> rows = table(dir);
        assertEquals("site\torigin_kind\torigin\tobjects_added\tarrays", rows.get(0));
        assertEquals(5, rows.size(), String.join("\n", rows));
        // COPY: B and C; STORE-1: A; the plugin's second add is not new
        row(rows.get(1), listed, "edge:ARRAY_STORE", COPY, "2", "1");
        row(rows.get(2), listed, "store", storeAt("STORE-1"), "1", "1");
        assertEquals(listed + "\tplugin\t" + PLUGIN + "\t1\t1", rows.get(3));
        assertEquals(NOPE + "\tunseen\t-\t0\t0", rows.get(4));
        assertTrue(rows.stream().noneMatch(r -> r.startsWith(other)),
                "the unlisted site has no row");
    }

    /**
     * Added with the mutants (s118 fx32): the array store edge whose source
     * holds its object already when the edge comes counts it by its initial
     * flow.
     */
    @Test
    void theInitialFlowOfANewStoreEdgeCounts(@TempDir Path tmp) throws IOException {
        String late = siteOf(tmp, "LATE");
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir) + "probe-array-writers:" + late + ";");
        List<String> rows = table(dir);
        assertEquals(2, rows.size(), String.join("\n", rows));
        row(rows.get(1), late, "store", storeAt("STORE-LATE"), "1", "1");
    }

    @Test
    void theTopModeListsTheLargestOriginFirst(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir) + "probe-array-writers:top=2;");
        List<String> rows = table(dir);
        assertEquals(3, rows.size(), String.join("\n", rows));
        // STORE-BIG: D, E and F into OTHER; then COPY: B and C into LISTED
        row(rows.get(1), "top", "store", storeAt("STORE-BIG"), "3", "-");
        row(rows.get(2), "top", "edge:ARRAY_STORE", COPY, "2", "-");
    }

    @Test
    void withoutTheOptionNoTableIsWritten(@TempDir Path tmp) {
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir));
        assertTrue(Files.isRegularFile(dir.resolve(ProbeSnapshot.SUMMARY)), "stopped");
        assertFalse(Files.exists(dir.resolve(ArrayWriterTable.FILE)));
    }

    @Test
    void withoutAProbeSnapshotTheOptionIsNotRead() {
        solve("probe-array-writers:top=2;");
        assertFalse(Files.exists(Path.of(ArrayWriterTable.FILE)), "no table in the working dir");
    }

    /**
     * The other tables of the snapshot do not change with the option (the
     * summary holds the elapsed time and the heap, which vary per run).
     */
    @Test
    void theOtherTablesAreTheSameWithAndWithoutTheOption(@TempDir Path tmp)
            throws IOException {
        String listed = siteOf(tmp, "LISTED");
        Path off = tmp.resolve("off");
        Path on = tmp.resolve("on");
        solve(snapshot(off));
        solve(snapshot(on) + "probe-array-writers:top=2|" + listed + ";");
        List<Path> tables;
        try (Stream<Path> files = Files.list(off)) {
            tables = files.map(Path::getFileName).sorted().toList();
        }
        try (Stream<Path> files = Files.list(on)) {
            assertEquals(tables.size() + 1, files.count(), "one table more");
        }
        for (Path table : tables) {
            if (!table.toString().equals(ProbeSnapshot.SUMMARY)) {
                assertArrayEquals(Files.readAllBytes(off.resolve(table)),
                        Files.readAllBytes(on.resolve(table)), table.toString());
            }
        }
    }
}
