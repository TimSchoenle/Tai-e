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
import pascal.taie.language.classes.JClass;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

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
        PinnedRelease old = new PinnedRelease("lib 1", Map.of("One", OTHER, "Two", two));
        PinnedRelease current = new PinnedRelease("lib 2", Map.of("One", one, "Two", two));
        for (List<PinnedRelease> releases : List.of(List.of(old, current), List.of(current, old))) {
            PinnedRelease picked = PinnedRelease.of(releases, classes);
            assertSame(current, picked);
            assertEquals(List.of(), picked.mismatches(classes));
        }
    }

    @Test
    void aMixtureOfTwoReleasesMatchesNone() {
        PinnedRelease first = new PinnedRelease("lib 1", Map.of("One", one, "Two", OTHER));
        PinnedRelease second = new PinnedRelease("lib 2", Map.of("One", OTHER, "Two", two));
        PinnedRelease picked = PinnedRelease.of(List.of(first, second), classes);
        assertSame(first, picked, "the first one of a tie");
        assertEquals(List.of("Two differs from lib 1"), picked.mismatches(classes));
    }

    @Test
    void aClassOfTheOtherReleaseOnlyIsAMismatch() {
        PinnedRelease first = new PinnedRelease("lib 1", Map.of("One", one));
        PinnedRelease second = new PinnedRelease("lib 2", Map.of("Two", two));
        assertEquals(List.of("Two is not a class of lib 1"),
                PinnedRelease.of(List.of(first, second), classes).mismatches(classes));
    }

    /**
     * The shipped resources: the class counts of the four jars, and other
     * bytes in the two releases of a library for the classes the checks
     * read.
     */
    @Test
    void theShippedPinsAreOfTwoReleasesEach() {
        assertShipped(GsonPins.releases(), List.of("gson 2.14.0", "gson 2.15.0"), List.of(221, 220),
                "com/google/gson/internal/bind/ReflectiveTypeAdapterFactory$2");
        assertShipped(GuavaInvokableDoor.releases(), List.of("Guava 33.6.0", "Guava 33.8.0"), List.of(70, 70),
                "com/google/common/reflect/Invokable");
    }

    /**
     * Each shipped release of gson carries its own lambda number beside its
     * own pins.
     */
    @Test
    void theLambdaNumberIsPartOfTheGsonRelease() {
        assertEquals(List.of("gson 2.14.0 lambda$newUnsafeAllocator$4", "gson 2.15.0 lambda$newUnsafeAllocator$3"),
                GsonPins.releases().stream()
                        .map(r -> r.library() + " " + r.compilerNames().get(GsonPins.UNSAFE_LAMBDA)).toList());
    }

    private static void assertShipped(List<PinnedRelease> releases, List<String> libraries,
                                      List<Integer> sizes, String changed) {
        assertEquals(libraries, releases.stream().map(PinnedRelease::library).toList());
        assertEquals(sizes, releases.stream().map(r -> r.pins().size()).toList());
        for (PinnedRelease r : releases) {
            assertTrue(r.pins().values().stream().allMatch(d -> d.matches("[0-9a-f]{64}")), r.library());
            assertTrue(r.pins().containsKey(changed), r.library());
        }
        assertNotEquals(releases.get(0).pins().get(changed), releases.get(1).pins().get(changed));
    }
}
