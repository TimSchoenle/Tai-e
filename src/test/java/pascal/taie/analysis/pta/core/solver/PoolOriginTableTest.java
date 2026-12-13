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
import pascal.taie.World;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * The option {@code probe-pool-origins} of the probe snapshot (s120 fx55b):
 * per owner, the objects offered new to its pointers by object kind and
 * origin, and the largest points-to set by object kind; without the option
 * no table is written and the other tables do not change. Fixture of
 * {@link FieldWriterTableTest}.
 */
class PoolOriginTableTest {

    private static final String FIXTURE = "src/test/resources/pta/fieldwriters";

    private static final String OWNERS =
            "probe-pool-origins:Holder#f|array:java.lang.Object[]|mock:CallHubRelay;";

    private static void solve(String extraOptions) {
        FieldWriterFixturePlugin.mainClass = "FieldWriters";
        FieldWriterFixturePlugin.holderClass = "Holder";
        Main.main("-cp", FIXTURE, "-m", "FieldWriters",
                "-a", "pta=cs:ci;only-app:true;implicit-entries:false;time-limit:1;"
                        + extraOptions
                        + "plugins:[" + FieldWriterFixturePlugin.class.getName() + "];");
    }

    private static String snapshot(Path dir) {
        return "probe-snapshot:" + dir.toString().replace('\\', '/') + ";";
    }

    @Test
    void theOwnersAndTheLargestSetHaveRowsByKindAndOrigin(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir) + OWNERS);
        List<String> rows = Files.readAllLines(dir.resolve(PoolOriginTable.FILE),
                StandardCharsets.UTF_8);
        String all = String.join("\n", rows);
        assertEquals("owner\tobject_kind\torigin_kind\torigin\tobjects_offered_new", rows.get(0));
        long stores = rows.stream().map(r -> r.split("\t", -1))
                .filter(c -> c[0].equals("Holder#f") && c[2].equals("edge:INSTANCE_STORE"))
                .peek(c -> assertEquals("other", c[1], all))
                .mapToLong(c -> Long.parseLong(c[4])).sum();
        // STORE-1: A and B into the f of both holders; STORE-2: C into h1's
        assertEquals(5, stores, all);
        assertTrue(rows.stream().anyMatch(r -> r.startsWith("Holder#f\tother\tplugin\t"
                + FieldWriterFixturePlugin.class.getName() + "#onNewPointsToSet\t")), all);
        assertTrue(rows.contains("array:java.lang.Object[]\t-\tnone\t-\t0"), all);
        assertTrue(rows.contains("mock:CallHubRelay\t-\tnone\t-\t0"), all);
        assertTrue(rows.stream().anyMatch(r -> r.startsWith("largest\tother\tpointer\t")), all);
        assertTrue(rows.stream().noneMatch(r -> r.startsWith("Holder#g")), all);
    }

    @Test
    void withoutTheOptionNoTableIsWrittenAndTheOtherTablesStayTheSame(@TempDir Path tmp)
            throws IOException {
        Path off = tmp.resolve("off");
        Path on = tmp.resolve("on");
        solve(snapshot(off));
        solve(snapshot(on) + OWNERS);
        assertFalse(Files.exists(off.resolve(PoolOriginTable.FILE)));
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
     * The default names {@code java.lang.Class#signers}, a field JDK 17 (the
     * tests' JDK) does not have: the owner gets the absent row, the others are
     * written.
     */
    @Test
    void theDefaultOwnersRunInAWorldWithoutClassSigners(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir) + "probe-pool-origins:" + PoolOriginTable.DEFAULT + ";");
        JClass clazz = World.get().getClassHierarchy().getJREClass("java.lang.Class");
        assumeTrue(clazz == null || clazz.getDeclaredField("signers") == null,
                "the world's java.lang.Class has a field signers");
        List<String> rows = Files.readAllLines(dir.resolve(PoolOriginTable.FILE),
                StandardCharsets.UTF_8);
        String all = String.join("\n", rows);
        assertTrue(rows.contains("mock:CallHubRelay\t-\tnone\t-\t0"), all);
        assertTrue(rows.stream().anyMatch(r -> r.startsWith("array:java.lang.Object[]\t")), all);
        assertEquals(List.of("java.lang.Class#signers\t-\t" + PoolOriginTable.ABSENT + "\t-\t0"),
                rows.stream().filter(r -> r.startsWith("java.lang.Class#")).toList(), all);
    }

    @Test
    void anOwnerFieldNotInTheWorldIsLeftOut(@TempDir Path tmp) throws IOException {
        Path dir = tmp.resolve("snap");
        solve(snapshot(dir) + "probe-pool-origins:Holder#nosuch|Holder#f;");
        List<String> rows = Files.readAllLines(dir.resolve(PoolOriginTable.FILE),
                StandardCharsets.UTF_8);
        String all = String.join("\n", rows);
        assertTrue(rows.stream().anyMatch(r -> r.startsWith("Holder#f\t")), all);
        assertEquals(List.of("Holder#nosuch\t-\t" + PoolOriginTable.ABSENT + "\t-\t0"),
                rows.stream().filter(r -> r.startsWith("Holder#nosuch")).toList(), all);

        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        assertNotNull(PoolOriginTable.of("Holder#nosuch|NoSuchClass#f|Holder#f", hierarchy, false),
                "a missing field and a missing class are left out");
        assertThrows(IllegalArgumentException.class,
                () -> PoolOriginTable.of("Holder", hierarchy, false),
                "a text of no owner form still fails");
    }
}
