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
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.language.classes.ClassSource;
import pascal.taie.language.classes.JClass;
import pascal.taie.util.collection.Maps;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.io.UncheckedIOException;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;

/**
 * The pinned class files of gson 2.14.0 and 2.15.0 (option
 * {@code gson-read-closure}, stand-down SD1): per release the SHA-256 of
 * every class file of its jar, by internal name, in a resource of this
 * package. The world loads only the classes the program references, so the
 * check is per class: every loaded class of gson must be a pinned class with
 * the pinned bytes, all of one release ({@link PinnedRelease#of}).
 */
final class GsonPins {

    /**
     * The role of the lambda in {@code ConstructorConstructor
     * #newUnsafeAllocator} in {@link PinnedRelease#compilerNames}. The name
     * only selects the method; the pins of the same release fix its body.
     */
    static final String UNSAFE_LAMBDA = "the lambda of newUnsafeAllocator";

    /**
     * The releases of a test fixture, or null for the resources.
     */
    private static volatile @Nullable List<PinnedRelease> testReleases;

    private GsonPins() {
    }

    /**
     * Test hook: replaces the pinned digests (null restores the resources).
     */
    static void setTestPins(@Nullable Map<String, String> pins) {
        setTestReleases(pins == null ? null
                : List.of(release("the pinned gson", pins, 4)));
    }

    /**
     * Test hook: replaces the pinned releases (null restores the resources).
     */
    static void setTestReleases(@Nullable List<PinnedRelease> releases) {
        testReleases = releases;
    }

    /**
     * @return the pinned releases of gson
     */
    static List<PinnedRelease> releases() {
        List<PinnedRelease> releases = testReleases;
        return releases != null ? releases : List.of(
                // premise S118-P7
                release("gson 2.14.0", load("gson-2.14.0.pins"), 4),
                // S120-P49; the class has one lambda less before this one
                release("gson 2.15.0", load("gson-2.15.0.pins"), 3));
    }

    /**
     * @param unsafeLambda the number javac gave the lambda of the role
     *                     {@link #UNSAFE_LAMBDA} in these class files
     */
    static PinnedRelease release(String library, Map<String, String> pins, int unsafeLambda) {
        return new PinnedRelease(library, pins,
                Map.of(UNSAFE_LAMBDA, "lambda$newUnsafeAllocator$" + unsafeLambda));
    }

    /**
     * @return the pins in the resource {@code resource} of this package:
     * lines of an internal class name, a space and the SHA-256 of the class
     * file; empty lines and lines starting with {@code #} are skipped
     */
    static Map<String, String> load(String resource) {
        Map<String, String> pins = Maps.newMap();
        try (InputStream in = GsonPins.class.getResourceAsStream(resource)) {
            if (in == null) {
                throw new IllegalStateException("missing resource " + resource);
            }
            BufferedReader reader = new BufferedReader(
                    new InputStreamReader(in, StandardCharsets.US_ASCII));
            String line;
            while ((line = reader.readLine()) != null) {
                if (!line.isEmpty() && !line.startsWith("#")) {
                    int space = line.indexOf(' ');
                    pins.put(line.substring(0, space), line.substring(space + 1));
                }
            }
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
        return pins;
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
