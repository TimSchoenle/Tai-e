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

package pascal.taie.analysis.pta.plugin.util;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.config.ConfigException;
import pascal.taie.config.Options;

import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Option {@code library-data}: only the directories of the program's jars
 * (class path and application class path entries ending in {@code .jar})
 * and of the JDK are read.
 */
class LibraryDataTest {

    @TempDir
    Path dir;

    private void write(String jar, String kind, String text) throws IOException {
        Path file = dir.resolve("data").resolve(jar).resolve(kind);
        Files.createDirectories(file.getParent());
        Files.writeString(file, text);
    }

    private LibraryData data() throws IOException {
        for (Path jar : List.of(dir.resolve("lib/a-1.0.jar"), dir.resolve("app/b-2.0.jar"))) {
            Files.createDirectories(jar.getParent());
            if (!Files.exists(jar)) {
                Files.createFile(jar);
            }
        }
        Options world = Options.parse(
                "-cp", dir.resolve("lib/a-1.0.jar") + File.pathSeparator + dir.resolve("classes"),
                "-acp", dir.resolve("app/b-2.0.jar").toString(), "-m", "Main");
        return LibraryData.of(dir.resolve("data").toString(), world);
    }

    @Test
    void onlyTheProgramsJarsAndTheJdkAreRead() throws IOException {
        write("a-1.0.jar", "k", "# a\nx 1\n");
        write("b-2.0.jar", "k", "y 2\n");
        write("c-3.0.jar", "k", "z 3\n");
        write("classes", "k", "w 4\n");
        write(LibraryData.JDK, "k", "j 5\n");
        LibraryData data = data();
        Map<String, Path> files = data.files("k");
        assertEquals(List.of("a-1.0.jar", "b-2.0.jar"), List.copyOf(files.keySet()));
        assertEquals(Map.of("x", "1"), LibraryData.pins(files.get("a-1.0.jar")));
        assertNull(data.file("c-3.0.jar", "k"), "not a jar of the program");
        assertNull(data.file("classes", "k"), "a directory entry has no data");
        assertNull(data.file("a-1.0.jar", "other"));
        assertEquals(List.of("j 5"), LibraryData.lines(data.jdkFile("k")));
        assertNull(data.jdkFile("other"));
        assertEquals(Map.of(), LibraryData.NONE.files("k"));
        assertNull(LibraryData.NONE.jdkFile("k"));
    }

    @Test
    void malformedPinsAndAMissingDirectoryFail() throws IOException {
        write("a-1.0.jar", "twice", "x 1\nx 2\n");
        write("a-1.0.jar", "nospace", "x1\n");
        LibraryData data = data();
        assertThrows(IllegalStateException.class, () -> LibraryData.pins(data.file("a-1.0.jar", "twice")));
        assertThrows(IllegalStateException.class, () -> LibraryData.pins(data.file("a-1.0.jar", "nospace")));
        Options world = Options.parse("-cp", dir.toString(), "-m", "Main");
        assertThrows(ConfigException.class, () -> LibraryData.of(dir.resolve("missing").toString(), world));
        assertEquals(Map.of(), LibraryData.of(null, world).files("twice"));
    }

    /**
     * Owner ruling S124-P13: one line {@code #! accepted <option> <premise>}
     * per option; an option without its line is refused; a malformed
     * directive fails.
     */
    @Test
    void theAcceptanceLinesArePerOption() throws IOException {
        write("a-1.0.jar", "ok", "# a\n#! accepted gson-read-closure S1-P1 (S2-P2)\n#! accepted gson-reflect-guards none\nx 1\n");
        write("a-1.0.jar", "none", "# a\nx 1\n");
        write("a-1.0.jar", "twice", "#! accepted gson-read-closure P1\n#! accepted gson-read-closure P2\n");
        write("a-1.0.jar", "nopremise", "#! accepted gson-read-closure \n");
        write("a-1.0.jar", "nooption", "#! accepted  P1\n");
        write("a-1.0.jar", "unknown", "#! acceptd gson-read-closure P1\n");
        write("a-1.0.jar", "misspelled", "#! accepted gson-reflect-guard P1\n");
        LibraryData data = data();
        Path ok = data.file("a-1.0.jar", "ok");
        assertEquals(Map.of("gson-read-closure", "S1-P1 (S2-P2)", "gson-reflect-guards", "none"), LibraryData.accepted(ok));
        assertEquals(Map.of("x", "1"), LibraryData.pins(ok), "the directives are not pins");
        assertNull(LibraryData.refusal(ok, "gson-read-closure"));
        assertEquals(ok + " is not accepted for gson-reflect-guards-2 (no line \"#! accepted gson-reflect-guards-2 <premise>\")",
                LibraryData.refusal(ok, "gson-reflect-guards-2"));
        assertEquals(Map.of(), LibraryData.accepted(data.file("a-1.0.jar", "none")));
        assertNotNull(LibraryData.refusal(data.file("a-1.0.jar", "none"), "gson-read-closure"));
        for (String kind : List.of("twice", "nopremise", "nooption", "unknown", "misspelled")) {
            assertThrows(IllegalStateException.class, () -> LibraryData.accepted(data.file("a-1.0.jar", kind)),
                    kind);
        }
    }

    /**
     * An acceptance line may name only an option of the pointer analysis
     * defined in {@code tai-e-analyses.yml}: a misspelled name fails the
     * read (naming the line) instead of standing the option down unseen.
     */
    @Test
    void anAcceptanceOfAnUnknownOptionFailsTheRead() throws IOException {
        write("a-1.0.jar", "misspelled", "# a\n#! accepted gson-read-closure S118-P7\n"
                + "#! accepted gson-reflect-guards2 S118-P25\nx 1\n");
        Path file = data().file("a-1.0.jar", "misspelled");
        IllegalStateException e = assertThrows(IllegalStateException.class, () -> LibraryData.accepted(file));
        assertEquals("acceptance of an unknown option in " + file + ": #! accepted gson-reflect-guards2 S118-P25",
                e.getMessage());
        assertThrows(IllegalStateException.class, () -> LibraryData.refusal(file, "gson-read-closure"));
    }

    /**
     * The key of the data's user covers only {@code <dir>/<jar file name>/}
     * of the program's jars and {@code <dir>/jdk/} (s124 kx3), so nothing
     * else may be read. Malformed data, which fails when read, lies in the
     * directory of a jar the program does not have, of a class path
     * directory, of a class path directory named like a jar, directly in the
     * data directory and in its parent: every kind the fork reads is still
     * handed out only as {@code <dir>/a-1.0.jar/<kind>} and
     * {@code <dir>/jdk/<kind>}, and a name with a parent step is refused.
     */
    @Test
    void nothingButTheProgramsJarDirectoriesAndTheJdkIsOpened() throws IOException {
        String bad = "#! unknown\nx 1\nx 2\n";
        List<String> kinds = List.of("gson.pins", "guava-reflect.pins", "relay-holders.pins",
                "relay-urlhandler.pins", "mixer.pin", "mixer-audited");
        Files.createDirectories(dir.resolve("data"));
        for (String kind : kinds) {
            write("a-1.0.jar", kind, "#! accepted gson-read-closure P\nx 1\n");
            write(LibraryData.JDK, kind, "#! accepted gson-read-closure P\nj 1\n");
            write("c-3.0.jar", kind, bad);
            write("classes", kind, bad);
            write("d-4.0.jar", kind, bad);
            Files.writeString(dir.resolve("data").resolve(kind), bad);
            Files.writeString(dir.resolve(kind), bad);
        }
        Path jar = dir.resolve("lib/a-1.0.jar");
        Files.createDirectories(jar.getParent());
        Files.createFile(jar);
        Files.createDirectories(dir.resolve("lib/d-4.0.jar"));
        Path root = dir.resolve("data").toAbsolutePath().normalize();
        Options world = Options.parse(
                "-cp", jar + File.pathSeparator + dir.resolve("classes") + File.pathSeparator
                        + dir.resolve("lib/d-4.0.jar") + File.pathSeparator + dir.resolve("lib/c-3.0.jar"),
                "-m", "Main");
        LibraryData data = LibraryData.of(root.toString(), world);
        for (String kind : kinds) {
            Map<String, Path> files = data.files(kind);
            assertEquals(List.of("a-1.0.jar"), List.copyOf(files.keySet()), kind);
            Path a = files.get("a-1.0.jar");
            assertEquals(root.resolve("a-1.0.jar").resolve(kind), a, kind);
            assertEquals(Map.of("x", "1"), LibraryData.pins(a), kind);
            assertEquals(Map.of("gson-read-closure", "P"), LibraryData.accepted(a), kind);
            assertEquals(root.resolve(LibraryData.JDK).resolve(kind), data.jdkFile(kind), kind);
            assertNull(data.file("c-3.0.jar", kind), "a jar entry that is no file: " + kind);
            assertNull(data.file("d-4.0.jar", kind), "a directory entry named like a jar: " + kind);
            assertNull(data.file("classes", kind), kind);
            assertNull(data.file("../" + kind, kind), kind);
            assertNull(data.file("..", kind), kind);
        }
    }
}
