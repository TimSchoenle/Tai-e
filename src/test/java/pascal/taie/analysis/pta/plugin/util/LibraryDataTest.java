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

    private LibraryData data() {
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
}
