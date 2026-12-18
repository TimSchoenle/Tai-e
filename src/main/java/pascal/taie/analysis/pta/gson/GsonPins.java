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

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.language.classes.ClassSource;
import pascal.taie.language.classes.JClass;

import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;
import java.util.stream.Collectors;

/**
 * The pinned class files of gson (option {@code gson-read-closure},
 * stand-down SD1): per jar of the program that has the library data file
 * {@value #KIND} ({@link LibraryData}), the SHA-256 of every class file of
 * that gson jar, by internal name. The world loads only the classes the
 * program references, so the check is per class: every loaded class of gson
 * must be a pinned class with the pinned bytes, all of one jar
 * ({@link PinnedRelease#of}). Each option that rests on these pins holds
 * only when the file of the matched jar has its acceptance line
 * ({@link GsonReadClosure.PinCheck#failure}, owner ruling S124-P13).
 */
final class GsonPins {

    /**
     * The library data file of a gson jar.
     */
    static final String KIND = "gson.pins";

    /**
     * The options that rest on the gson pins (each needs its own acceptance
     * line); the test hooks accept a fixture for all of them.
     */
    static final List<String> OPTIONS = List.of(GsonReadClosure.OPTION, GsonBoundFields.OPTION,
            GsonReadTargets.OPTION, GsonReflectGuards.OPTION, GsonReflectGuards2.OPTION,
            GsonWriteAccessors.OPTION);

    /**
     * The releases of a test fixture, or null for the library data.
     */
    private static volatile @Nullable List<PinnedRelease> testReleases;

    private GsonPins() {
    }

    /**
     * Test hook: replaces the pinned digests (null restores the library data).
     */
    static void setTestPins(@Nullable Map<String, String> pins) {
        setTestReleases(pins == null ? null
                : List.of(new PinnedRelease("the pinned gson", pins, acceptingAll(OPTIONS))));
    }

    /**
     * Test hook: replaces the pinned releases (null restores the library data).
     */
    static void setTestReleases(@Nullable List<PinnedRelease> releases) {
        testReleases = releases;
    }

    /**
     * @return the pinned releases of gson: one per jar of the program with
     * the file {@value #KIND}, named by the jar file name
     */
    static List<PinnedRelease> releases(LibraryData data) {
        List<PinnedRelease> releases = testReleases;
        return releases != null ? releases : data.files(KIND).entrySet().stream()
                .map(e -> PinnedRelease.read(e.getKey(), e.getValue()))
                .toList();
    }

    /**
     * @return an acceptance of a test fixture for each of {@code options}
     */
    static Map<String, String> acceptingAll(List<String> options) {
        return options.stream().collect(Collectors.toUnmodifiableMap(o -> o, o -> "test fixture"));
    }

    /**
     * @return the reason why the class does not match its pin in
     * {@code release}, or null if it does.
     */
    static @Nullable String mismatch(JClass c, PinnedRelease release) {
        String internal = c.getName().replace('.', '/');
        String pinned = release.pins().get(internal);
        if (pinned == null) {
            return c.getName() + " is not a class of " + release.library();
        }
        if (c.isPhantom()) {
            return c.getName() + " is phantom";
        }
        ClassSource source = c.getClassSource();
        if (!(source instanceof AsmClassSource asm)) {
            return c.getName() + " has no class file to check";
        }
        // ClassReader.b is the whole buffer the reader was made from: the
        // frontend makes it from the class file alone (DependencyResolver),
        // and ASM offers no other public access to the bytes
        String actual = sha256(asm.reader().b);
        return pinned.equals(actual) ? null : c.getName() + " differs from " + release.library();
    }

    static String sha256(byte[] bytes) {
        try {
            return HexFormat.of().formatHex(
                    MessageDigest.getInstance("SHA-256").digest(bytes));
        } catch (NoSuchAlgorithmException e) {
            // every JDK has SHA-256 (MessageDigest specification)
            throw new IllegalStateException(e);
        }
    }
}
