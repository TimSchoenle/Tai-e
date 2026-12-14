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
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@value FieldWriterTable#LAZY_ORIGIN_OPTION} (s120 pf1): the
 * field writer, array writer and pool origin tables walk the stack of a
 * direct add only when the add counts for its origin, and the snapshot is
 * the same as without the option. Fixtures of {@link FieldWriterTableTest}
 * and {@link ArrayWriterTableTest}.
 */
class LazyWriterOriginTest {

    private static final String FIELD_FIXTURE = "src/test/resources/pta/fieldwriters";

    private static final String ARRAY_FIXTURE = "src/test/resources/pta/arraywriters";

    private static final String LAZY = FieldWriterTable.LAZY_ORIGIN_OPTION + ":true;";

    /** Solves the field writer fixture; returns the walks at its phase end. */
    private static long solveFields(Path dir, String extraOptions) {
        FieldWriterFixturePlugin.mainClass = FieldWriterFixturePlugin.MAIN_CLASS;
        FieldWriterFixturePlugin.holderClass = FieldWriterFixturePlugin.HOLDER_CLASS;
        FieldWriterFixturePlugin.directWalks = -1;
        Main.main("-cp", FIELD_FIXTURE, "-m", "FieldWriters",
                "-a", "pta=cs:ci;only-app:true;implicit-entries:false;time-limit:1;"
                        + snapshot(dir) + extraOptions
                        + "plugins:[" + FieldWriterFixturePlugin.class.getName() + "];");
        return FieldWriterFixturePlugin.directWalks;
    }

    /** Solves the array writer fixture; returns the walks at its phase end. */
    private static long solveArrays(Path dir, String extraOptions) {
        ArrayWriterFixturePlugin.directWalks = -1;
        Main.main("-cp", ARRAY_FIXTURE, "-m", "ArrayWriters",
                "-a", "pta=cs:ci;only-app:true;implicit-entries:false;time-limit:1;"
                        + snapshot(dir) + extraOptions
                        + "plugins:[" + ArrayWriterFixturePlugin.class.getName() + "];");
        return ArrayWriterFixturePlugin.directWalks;
    }

    private static String snapshot(Path dir) {
        return "probe-snapshot:" + dir.toString().replace('\\', '/') + ";";
    }

    /**
     * Every table of the two snapshots but the summary (elapsed time and
     * heap) has the same bytes, and both have the same tables.
     */
    private static void assertSameTables(Path eager, Path lazy) throws IOException {
        List<Path> tables = tables(eager);
        assertEquals(tables, tables(lazy), "the same tables");
        for (Path table : tables) {
            if (!table.toString().equals(ProbeSnapshot.SUMMARY)) {
                assertArrayEquals(Files.readAllBytes(eager.resolve(table)),
                        Files.readAllBytes(lazy.resolve(table)), table.toString());
            }
        }
    }

    private static List<Path> tables(Path dir) throws IOException {
        try (Stream<Path> files = Files.list(dir)) {
            return files.map(Path::getFileName).sorted().toList();
        }
    }

    /**
     * The fixture adds one object twice to {@code Holder.f} of the base of
     * {@code h2}: the second add finds it pending and counts for no origin,
     * so only the first walks the stack.
     */
    @Test
    void theFieldWriterTableWalksOnlyForAnAddThatCounts(@TempDir Path tmp) throws IOException {
        String listed = "probe-field-writers:Holder#f|Holder#e;";
        long eager = solveFields(tmp.resolve("eager"), listed);
        long lazy = solveFields(tmp.resolve("lazy"), listed + LAZY);
        assertEquals(2, eager, "every direct add to a listed field walks");
        assertEquals(1, lazy, "only the add that counts walks");
        assertSameTables(tmp.resolve("eager"), tmp.resolve("lazy"));
        assertEquals(FieldWriterFixturePlugin.class.getName() + "#onNewPointsToSet",
                Files.readAllLines(tmp.resolve("lazy").resolve(FieldWriterTable.FILE),
                        StandardCharsets.UTF_8).stream()
                        .map(r -> r.split("\t", -1))
                        .filter(c -> c[1].equals("plugin"))
                        .map(c -> c[2]).findFirst().orElse("no plugin row"),
                "the lazy walk names the same adder");
    }

    /**
     * The fixture adds one object to the elements of the listed array twice,
     * and once more at the phase end when the array holds it: only the first
     * add counts.
     */
    @Test
    void theArrayWriterTableWalksOnlyForAnAddThatCounts(@TempDir Path tmp) throws IOException {
        String site = listedSite(tmp);
        String listed = "probe-array-writers:" + site + ";";
        long eager = solveArrays(tmp.resolve("eager"), listed);
        long lazy = solveArrays(tmp.resolve("lazy"), listed + LAZY);
        assertEquals(3, eager, "every direct add to the listed site walks");
        assertEquals(1, lazy, "only the add that counts walks");
        assertSameTables(tmp.resolve("eager"), tmp.resolve("lazy"));
    }

    /**
     * The pool origin table keeps no pending set: both adds before the poll
     * offer an object new to the pointer and walk; the add at the phase end,
     * which the array holds, does not.
     */
    @Test
    void thePoolOriginTableWalksOnlyForAnOfferOfANewObject(@TempDir Path tmp)
            throws IOException {
        String owners = "probe-pool-origins:array:java.lang.Object[];";
        long eager = solveArrays(tmp.resolve("eager"), owners);
        long lazy = solveArrays(tmp.resolve("lazy"), owners + LAZY);
        assertEquals(3, eager, "every direct add to an owner pointer walks");
        assertEquals(2, lazy, "only the offers of a new object walk");
        assertSameTables(tmp.resolve("eager"), tmp.resolve("lazy"));

        String fieldOwners = "probe-pool-origins:Holder#f;";
        assertEquals(2, solveFields(tmp.resolve("f-eager"), fieldOwners));
        assertEquals(2, solveFields(tmp.resolve("f-lazy"), fieldOwners + LAZY),
                "both adds before the poll offer a new object");
        assertSameTables(tmp.resolve("f-eager"), tmp.resolve("f-lazy"));
    }

    /** All three tables at once, with the top origins of every array. */
    @Test
    void allThreeTablesAreTheSameWithTheOption(@TempDir Path tmp) throws IOException {
        String site = listedSite(tmp);
        String all = "probe-array-writers:top=5|" + site + ";"
                + "probe-pool-origins:" + PoolOriginTable.DEFAULT + ";"
                + "probe-field-writers:Holder#f;";
        long eager = solveArrays(tmp.resolve("eager"), all);
        long lazy = solveArrays(tmp.resolve("lazy"), all + LAZY);
        assertSameTables(tmp.resolve("eager"), tmp.resolve("lazy"));
        assertTrue(lazy < eager, "fewer walks: " + lazy + " < " + eager);
    }

    /**
     * @return the site of the array of the variable {@code listed}: its text
     * in the arrays-per-site table, white space removed
     */
    private static String listedSite(Path tmp) throws IOException {
        Path dir = tmp.resolve("sites");
        solveArrays(dir, "");
        List<String> source = Files.readAllLines(Path.of(ARRAY_FIXTURE, "ArrayWriters.java"),
                StandardCharsets.UTF_8);
        int line = 0;
        for (int i = 0; i < source.size(); ++i) {
            if (source.get(i).endsWith("// LISTED")) {
                line = i + 1;
            }
        }
        String at = "@L" + line + "]";
        List<String> objects = Files.readAllLines(dir.resolve(ProbeSnapshot.ARRAYS_BY_SITE),
                        StandardCharsets.UTF_8).stream()
                .map(r -> r.split("\t", -1)[0])
                .filter(o -> o.startsWith("NewObj{<ArrayWriters: void main(java.lang.String[])>[")
                        && o.contains(at))
                .toList();
        assertEquals(1, objects.size(), objects.toString());
        return objects.get(0).replaceAll("\\s", "");
    }
}
