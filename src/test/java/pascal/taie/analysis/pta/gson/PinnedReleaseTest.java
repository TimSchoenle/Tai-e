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

package pascal.taie.analysis.pta.gson;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.language.classes.JClass;

import javax.tools.ToolProvider;
import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.jar.JarEntry;
import java.util.jar.JarOutputStream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * The pins of several releases of one library: the loaded classes hold only
 * when all of them are from one release.
 */
class PinnedReleaseTest {

    private static final String OTHER = "0".repeat(64);

    @TempDir
    private Path dir;

    private List<JClass> classes;

    private String one;

    private String two;

    @BeforeEach
    void buildWorld() throws IOException {
        Path source = dir.resolve("App.java");
        Files.writeString(source, """
                class App {
                    public static void main(String[] args) { new One(); new Two(); }
                }
                class One { }
                class Two { }
                """);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-d", dir.toString(), source.toString()));
        Main.buildWorld("-cp", dir.toString(), "-m", "App");
        classes = List.of(classNamed("One"), classNamed("Two"));
        one = GsonPins.sha256(Files.readAllBytes(dir.resolve("One.class")));
        two = GsonPins.sha256(Files.readAllBytes(dir.resolve("Two.class")));
    }

    private static JClass classNamed(String name) {
        JClass c = World.get().getClassHierarchy().getClass(name);
        assertNotNull(c, name);
        return c;
    }

    @AfterEach
    void reset() {
        World.reset();
    }

    @Test
    void theReleaseOfAllClassesIsPicked() {
        PinnedRelease old = new PinnedRelease("lib 1", Map.of("One", OTHER, "Two", two), Map.of());
        PinnedRelease current = new PinnedRelease("lib 2", Map.of("One", one, "Two", two), Map.of());
        for (List<PinnedRelease> releases : List.of(List.of(old, current), List.of(current, old))) {
            PinnedRelease picked = PinnedRelease.of(releases, classes);
            assertSame(current, picked);
            assertEquals(List.of(), picked.mismatches(classes));
        }
    }

    @Test
    void aMixtureOfTwoReleasesMatchesNone() {
        PinnedRelease first = new PinnedRelease("lib 1", Map.of("One", one, "Two", OTHER), Map.of());
        PinnedRelease second = new PinnedRelease("lib 2", Map.of("One", OTHER, "Two", two), Map.of());
        PinnedRelease picked = PinnedRelease.of(List.of(first, second), classes);
        assertSame(first, picked, "the first one of a tie");
        assertEquals(List.of("Two differs from lib 1"), picked.mismatches(classes));
    }

    @Test
    void aClassOfTheOtherReleaseOnlyIsAMismatch() {
        PinnedRelease first = new PinnedRelease("lib 1", Map.of("One", one), Map.of());
        PinnedRelease second = new PinnedRelease("lib 2", Map.of("Two", two), Map.of());
        assertEquals(List.of("Two is not a class of lib 1"),
                PinnedRelease.of(List.of(first, second), classes).mismatches(classes));
    }

    /**
     * No release (no jar of the program has the library data): every
     * loaded class is a mismatch, and no class none.
     */
    @Test
    void withoutAReleaseEveryClassIsAMismatch() {
        PinnedRelease none = PinnedRelease.of(List.of(), classes);
        assertSame(PinnedRelease.NONE, none);
        assertEquals(List.of("One is not a class of no jar with library data",
                "Two is not a class of no jar with library data"), none.mismatches(classes));
        assertEquals(List.of(), none.mismatches(List.of()));
    }

    /**
     * The releases are the program's jars with the file of the kind, named by
     * the jar file name; the directory of a jar the program does not have is
     * never read, and a missing option means no release.
     */
    @Test
    void theReleasesAreTheProgramsJarsWithTheirData() throws IOException {
        Path jar = dir.resolve("lib-1.0.jar");
        try (JarOutputStream out = new JarOutputStream(Files.newOutputStream(jar))) {
            out.putNextEntry(new JarEntry("Lib.class"));
            out.write(Files.readAllBytes(dir.resolve("One.class")));
            out.closeEntry();
        }
        World.reset();
        Main.buildWorld("-cp", dir + File.pathSeparator + jar, "-m", "App");
        Path data = dir.resolve("data");
        for (String name : List.of("lib-1.0.jar", "lib-2.0.jar")) {
            Path file = data.resolve(name).resolve(GsonPins.KIND);
            Files.createDirectories(file.getParent());
            Files.writeString(file, "# " + name + "\n" + LibraryData.ACCEPTED + "gson-read-closure S118-P7\n"
                    + "One " + one + "\n\nTwo " + two + "\n");
        }
        List<PinnedRelease> releases = GsonPins.releases(
                LibraryData.of(data.toString(), World.get().getOptions()));
        assertEquals(List.of(new PinnedRelease("lib-1.0.jar", Map.of("One", one, "Two", two),
                Map.of("gson-read-closure", "S118-P7"))), releases);
        assertNull(releases.get(0).refusal("gson-read-closure"));
        assertEquals("lib-1.0.jar is not accepted for gson-reflect-guards (no line \"#! accepted"
                + " gson-reflect-guards <premise>\")", releases.get(0).refusal("gson-reflect-guards"));
        assertNotNull(PinnedRelease.NONE.refusal("gson-read-closure"));
        assertEquals(List.of(), GsonPins.releases(LibraryData.NONE));
        assertEquals(List.of(), GuavaInvokableDoor.releases(
                LibraryData.of(data.toString(), World.get().getOptions())));
        Files.writeString(data.resolve("lib-1.0.jar").resolve(GsonPins.KIND), "One " + one + "\nOne " + two + "\n");
        assertThrows(IllegalStateException.class, () -> GsonPins.releases(
                LibraryData.of(data.toString(), World.get().getOptions())));
    }
}
