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
 * The option {@code probe-field-writers} of the probe snapshot: per listed
 * field, the objects first added to its instance-field pointers, by origin
 * (a store statement, or the plugin that added them directly), and the
 * bases that took them; unlisted fields have no row, and without the option
 * (or without {@code probe-snapshot}) no table is written.
 */
class FieldWriterTableTest {

    private static final String FIXTURE = "src/test/resources/pta/fieldwriters";

    private static final String MAIN = "<FieldWriters: void main(java.lang.String[])>";

    private static final String PLUGIN =
            "pascal.taie.analysis.pta.core.solver.FieldWriterFixturePlugin#onNewPointsToSet";

    private static final String LISTED = "probe-field-writers:Holder#f|Holder#e|Holder#nope;";

    private static final String LATE_FIXTURE = "src/test/resources/pta/fieldwriterslate";

    private static final String LATE_MAIN = "<LateWriters: void main(java.lang.String[])>";

    private static void solve(String extraOptions) {
        Main.main("-cp", FIXTURE, "-m", "FieldWriters",
                "-a", "pta=cs:ci;only-app:true;implicit-entries:false;time-limit:1;"
                        + extraOptions
                        + "plugins:[" + FieldWriterFixturePlugin.class.getName() + "];");
    }

    private static String snapshot(Path dir) {
        return "probe-snapshot:" + dir.toString().replace('\\', '/') + ";";
    }

    /**
     * @return the source line of the fixture that holds the marker
     */
    private static int lineOf(String marker) throws IOException {
        List<String> lines = Files.readAllLines(
                Path.of(FIXTURE, "FieldWriters.java"), StandardCharsets.UTF_8);
        for (int i = 0; i < lines.size(); ++i) {
            if (lines.get(i).contains("// " + marker)) {
                return i + 1;
            }
        }
        throw new AssertionError("no marker " + marker);
    }

    private static void storeRow(String row, int line, String objects, String bases) {
        String[] cells = row.split("\t", -1);
        assertEquals(5, cells.length, row);
        assertEquals("Holder#f", cells[0], row);
        assertEquals("store", cells[1], row);
        assertTrue(Pattern.matches(Pattern.quote(MAIN) + " line " + line + " stmt \\d+",
                cells[2]), row);
        assertEquals(objects, cells[3], row);
        assertEquals(bases, cells[4], row);
    }

    @Test
    void aStoreAndAPluginWritingAListedFieldAreBothListedWithExactCounts(@TempDir Path tmp)
            throws IOException {
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir) + LISTED);
        List<String> rows = Files.readAllLines(dir.resolve(FieldWriterTable.FILE),
                StandardCharsets.UTF_8);
        assertEquals("field\torigin_kind\torigin\tobjects_added\tbases", rows.get(0));
        assertEquals(6, rows.size(), String.join("\n", rows));
        // STORE-1: A and B into the f of both holders; STORE-2: C into h1's
        storeRow(rows.get(1), lineOf("STORE-1"), "4", "2");
        storeRow(rows.get(2), lineOf("STORE-2"), "1", "1");
        // added twice, the second add is not new
        assertEquals("Holder#f\tplugin\t" + PLUGIN + "\t1\t1", rows.get(3));
        assertEquals("Holder#e\tnone\t-\t0\t0", rows.get(4));
        assertEquals("Holder#nope\tunresolved\t-\t0\t0", rows.get(5));
        assertTrue(rows.stream().noneMatch(r -> r.startsWith("Holder#g")),
                "the unlisted field has no row");
    }

    @Test
    void withoutTheOptionNoTableIsWritten(@TempDir Path tmp) {
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir));
        assertTrue(Files.isRegularFile(dir.resolve(ProbeSnapshot.SUMMARY)), "stopped");
        assertFalse(Files.exists(dir.resolve(FieldWriterTable.FILE)));
    }

    @Test
    void withoutAProbeSnapshotTheOptionIsNotRead(@TempDir Path tmp) {
        solve(LISTED);
        assertFalse(Files.exists(Path.of(FieldWriterTable.FILE)), "no table in the working dir");
    }

    /**
     * The other tables of the snapshot do not change with the option (the
     * summary holds the elapsed time and the heap, which vary per run).
     */
    @Test
    void theOtherTablesAreTheSameWithAndWithoutTheOption(@TempDir Path tmp)
            throws IOException {
        Path off = tmp.resolve("off");
        Path on = tmp.resolve("on");
        solve(snapshot(off));
        solve(snapshot(on) + LISTED);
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

    /**
     * A store edge added after its value holds its objects counts them by
     * its initial flow; an object the pointer holds already counts for no
     * origin (LATE-2 adds nothing).
     * <p>
     * Expectation changed after the first run (coordinator, s118 fx29): store
     * origins are keyed by the source variable, the documented design, so
     * EARLY and LATE-2, which both store {@code c} into the field, share one
     * row that lists both statements; one row naming both is enough to find
     * a writer. The first run expected an EARLY row of its own.
     */
    @Test
    void initialFlowsCountAndHeldObjectsDoNot(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        FieldWriterFixturePlugin.mainClass = "LateWriters";
        FieldWriterFixturePlugin.holderClass = "LHolder";
        try {
            Main.main("-cp", LATE_FIXTURE, "-m", "LateWriters",
                    "-a", "pta=cs:ci;only-app:true;implicit-entries:false;time-limit:1;"
                            + snapshot(dir) + "probe-field-writers:LHolder#f;"
                            + "plugins:[" + FieldWriterFixturePlugin.class.getName() + "];");
        } finally {
            FieldWriterFixturePlugin.mainClass = FieldWriterFixturePlugin.MAIN_CLASS;
            FieldWriterFixturePlugin.holderClass = FieldWriterFixturePlugin.HOLDER_CLASS;
        }
        List<String> rows = Files.readAllLines(dir.resolve(FieldWriterTable.FILE),
                StandardCharsets.UTF_8);
        List<String> source = Files.readAllLines(
                Path.of(LATE_FIXTURE, "LateWriters.java"), StandardCharsets.UTF_8);
        assertEquals(4, rows.size(), String.join("\n", rows));
        // the row of variable c: EARLY's object, nothing new from LATE-2
        lateStoreRow(rows.get(1), " line " + lineIn(source, "EARLY") + " stmt \\d+, line "
                + lineIn(source, "LATE-2") + " stmt \\d+");
        lateStoreRow(rows.get(2), " line " + lineIn(source, "LATE-1") + " stmt \\d+");
        assertEquals("LHolder#f\tplugin\t" + PLUGIN + "\t1\t1", rows.get(3));
    }

    private static int lineIn(List<String> source, String marker) {
        for (int i = 0; i < source.size(); ++i) {
            if (source.get(i).endsWith("// " + marker)) {
                return i + 1;
            }
        }
        throw new AssertionError("no marker " + marker);
    }

    /**
     * @param statements the regular expression of the statement list after
     *                   the method
     */
    private static void lateStoreRow(String row, String statements) {
        String[] cells = row.split("\t", -1);
        assertEquals(5, cells.length, row);
        assertEquals("LHolder#f", cells[0], row);
        assertEquals("store", cells[1], row);
        assertTrue(Pattern.matches(Pattern.quote(LATE_MAIN) + statements, cells[2]), row);
        assertEquals("1", cells[3], row);
        assertEquals("1", cells[4], row);
    }
}
