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
import java.util.Arrays;
import java.util.List;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The options {@code probe-member-doors} and {@code probe-largest-sites} of
 * the probe snapshot (s120 fx57): the getter door that first gave each
 * reflection meta object, and the objects of the largest points-to sets by
 * allocation key; without the options no table is written and the other
 * tables do not change. Fixture {@code memberdoors/MemberDoors}.
 */
class MemberDoorTableTest {

    private static final String FIXTURE = "src/test/resources/pta/memberdoors";

    private static final String META = "ReflectionMetaObj";

    private static final String DOORS = "probe-member-doors:true;";

    private static final String SITES = "probe-largest-sites:1;";

    private static void solve(String extraOptions) {
        Main.main("-cp", FIXTURE, "-m", "MemberDoors",
                "-a", "pta=cs:ci;only-app:true;implicit-entries:false;"
                        + "reflection-inference:string-constant;reflection-members:true;"
                        + "handle-invokedynamic:true;"
                        + "probe-snapshot-at-end:true;" + extraOptions);
    }

    private static String snapshot(Path dir) {
        return "probe-snapshot:" + dir.toString().replace('\\', '/') + ";";
    }

    /**
     * @return the line of the fixture that carries {@code marker}
     */
    private static int lineOf(String marker) throws IOException {
        List<String> lines = Files.readAllLines(Path.of(FIXTURE, "MemberDoors.java"),
                StandardCharsets.UTF_8);
        for (int i = 0; i < lines.size(); ++i) {
            if (lines.get(i).contains("// " + marker)) {
                return i + 1;
            }
        }
        throw new AssertionError("no marker " + marker);
    }

    @Test
    void eachGetterDoorHasTheMetaObjectsItGaveFirstAndTheirShareOfTheLargestSet(
            @TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir) + DOORS);
        List<String> rows = Files.readAllLines(dir.resolve(MemberDoorTable.FILE),
                StandardCharsets.UTF_8);
        String all = String.join("\n", rows);
        assertEquals(MemberDoorTable.HEADER, rows.get(0));
        assertEquals(4, rows.size(), all);
        String[] methods = row(rows, "array-of-invoke", "<MemberDoors: java.lang.Object[] doorMethods()>",
                lineOf("DOOR-METHODS"), "java.lang.Class.getDeclaredMethods");
        String[] one = row(rows, "invoke", "<MemberDoors: java.lang.Object doorOne()>",
                lineOf("DOOR-ONE"), "java.lang.Class.getDeclaredMethod");
        String[] field = row(rows, "invoke", "<MemberDoors: java.lang.Object doorField()>",
                lineOf("DOOR-FIELD"), "java.lang.Class.getDeclaredField");
        // gives (and of these in the largest set): every member each door returns
        assertArrayEquals(new String[]{"2", "0", "0", "2", "0", "0"}, gives(methods), all);
        assertArrayEquals(new String[]{"1", "0", "0", "1", "0", "0"}, gives(one), all);
        assertArrayEquals(new String[]{"0", "1", "0", "0", "1", "0"}, gives(field), all);
        // first: each meta object counts for exactly one door
        assertArrayEquals(new String[]{"0", "1", "0", "0", "1", "0"}, first(field), all);
        assertEquals(2, Integer.parseInt(first(methods)[0]) + Integer.parseInt(first(one)[0]), all);
        assertEquals(2, Integer.parseInt(first(methods)[3]) + Integer.parseInt(first(one)[3]), all);
        assertTrue(Integer.parseInt(first(methods)[0]) >= 1, all);
    }

    /**
     * @return the columns of the one row of {@code rows} with that door
     */
    private static String[] row(List<String> rows, String kind, String caller, int line,
                                String getter) {
        List<String[]> found = rows.stream().map(r -> r.split("\t", -1))
                .filter(c -> c[0].equals(kind) && c[1].equals(caller)
                        && c[2].equals(Integer.toString(line)) && c[3].equals(getter)
                        && c[4].equals(META))
                .toList();
        assertEquals(1, found.size(), caller + "\n" + String.join("\n", rows));
        return found.get(0);
    }

    /**
     * @return the first and first-largest columns of a door row
     */
    private static String[] first(String[] row) {
        return Arrays.copyOfRange(row, 5, 11);
    }

    /**
     * @return the gives and gives-largest columns of a door row
     */
    private static String[] gives(String[] row) {
        return Arrays.copyOfRange(row, 11, 17);
    }

    @Test
    void theLargestSetIsGroupedByAllocationKeyWithObjectsAndHeapContexts(@TempDir Path tmp)
            throws IOException {
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir) + SITES);
        List<String[]> rows = Files.readAllLines(dir.resolve(LargestSiteTable.FILE),
                        StandardCharsets.UTF_8).stream()
                .skip(1).map(r -> r.split("\t", -1)).toList();
        String all = String.join("\n", rows.stream().map(r -> String.join("\t", r)).toList());
        assertEquals(6, rows.size(), all);
        assertTrue(rows.stream().allMatch(r -> r[0].equals("1") && r[2].equals("7")), all);
        // a mock allocated at an invokedynamic (no method reference) is keyed by its site
        String lambda = " L" + lineOf("LAMBDA") + " invokedynamic ";
        assertEquals(1, rows.stream().filter(r -> r[3].equals("mock") && r[4].contains(lambda)
                && r[6].equals("1") && r[7].equals("1")).count(), all);
        // the two meta keys: two Method objects and one Field, one heap context each
        assertArrayEquals(new String[]{"meta", "Target " + META, "java.lang.reflect.Method", "2", "1"},
                tail(rows.get(0)), all);
        assertTrue(rows.stream().anyMatch(r -> String.join("\t", tail(r))
                .equals("meta\tTarget " + META + "\tjava.lang.reflect.Field\t1\t1")), all);
        for (String marker : List.of("NEW-1", "NEW-2", "NEW-3")) {
            String line = "@L" + lineOf(marker) + "]";
            assertEquals(1, rows.stream().filter(r -> r[3].equals("new") && r[4].contains(line)
                    && r[6].equals("1") && r[7].equals("1")).count(), marker + "\n" + all);
        }
    }

    @Test
    void withoutTheOptionsNoTableIsWrittenAndTheOtherTablesStayTheSame(@TempDir Path tmp)
            throws IOException {
        Path off = tmp.resolve("off");
        Path on = tmp.resolve("on");
        solve(snapshot(off));
        solve(snapshot(on) + DOORS + SITES);
        assertFalse(Files.exists(off.resolve(MemberDoorTable.FILE)));
        assertFalse(Files.exists(off.resolve(LargestSiteTable.FILE)));
        List<Path> tables;
        try (Stream<Path> files = Files.list(off)) {
            tables = files.map(Path::getFileName).sorted().toList();
        }
        try (Stream<Path> files = Files.list(on)) {
            assertEquals(tables.size() + 2, files.count(), "two tables more");
        }
        for (Path table : tables) {
            if (!table.toString().equals(ProbeSnapshot.SUMMARY)) {
                assertArrayEquals(Files.readAllBytes(off.resolve(table)),
                        Files.readAllBytes(on.resolve(table)), table.toString());
            }
        }
    }

    @Test
    void aNegativeNumberOfLargestSetsIsRefused(@TempDir Path tmp) {
        RuntimeException e = assertThrows(RuntimeException.class,
                () -> solve(snapshot(tmp.resolve("snap")) + "probe-largest-sites:-1;"));
        Throwable cause = e;
        while (cause.getCause() != null && !(cause instanceof IllegalArgumentException)) {
            cause = cause.getCause();
        }
        assertTrue(cause.getMessage().startsWith(LargestSiteTable.OPTION), cause.getMessage());
    }

    /**
     * @return the columns of a row after the pointer and its size
     */
    private static String[] tail(String[] row) {
        return new String[]{row[3], row[4], row[5], row[6], row[7]};
    }
}
