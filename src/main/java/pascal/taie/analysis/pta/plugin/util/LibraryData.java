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

import org.jspecify.annotations.Nullable;
import pascal.taie.World;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.ConfigException;
import pascal.taie.config.Options;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.TreeSet;
import java.util.stream.Stream;

/**
 * Option {@code library-data}: the data the analysis reads about the
 * library jars of the program (pins of class files, audited members), one
 * directory per jar file name under the directory of the option
 * ({@code <dir>/<jar file name>/<kind>}), and the data about the JDK in
 * {@code <dir>/jdk/<kind>}. Only the directories of the program's own jars
 * are read: the file names, ending in {@code .jar}, of the class path and
 * application class path entries. A missing directory or file is no data;
 * the check that needs it then fails as a missing pin did.
 * <p>
 * The files are UTF-8 text; empty lines and lines starting with {@code #}
 * are skipped ({@link #lines}).
 */
public final class LibraryData {

    public static final String OPTION = "library-data";

    /**
     * The directory of the data about the JDK; never a jar's directory, as
     * it does not end in {@code .jar}.
     */
    public static final String JDK = "jdk";

    private static final String JAR_SUFFIX = ".jar";

    /**
     * No data at all (option not given).
     */
    public static final LibraryData NONE = new LibraryData(null, List.of());

    private final @Nullable Path root;

    /**
     * The jar file names of the program, sorted.
     */
    private final List<String> jars;

    private LibraryData(@Nullable Path root, List<String> jars) {
        this.root = root;
        this.jars = jars;
    }

    /**
     * @return the data of the solve: option {@code library-data} of
     * {@code options} and the class path of the world
     */
    public static LibraryData of(AnalysisOptions options) {
        return of(options.getString(OPTION), World.get().getOptions());
    }

    /**
     * @param dir   the directory of the option, or null
     * @param world the options of the world (its class paths name the jars)
     * @throws ConfigException if {@code dir} is not a directory
     */
    public static LibraryData of(@Nullable String dir, Options world) {
        if (dir == null) {
            return NONE;
        }
        Path root;
        try {
            root = Path.of(dir).toAbsolutePath().normalize();
        } catch (InvalidPathException e) {
            throw new ConfigException(OPTION + ": invalid path " + dir, e);
        }
        if (!Files.isDirectory(root)) {
            throw new ConfigException(OPTION + ": " + root + " is not a directory");
        }
        TreeSet<String> jars = new TreeSet<>();
        Stream.concat(world.getClassPath().stream(), world.getAppClassPath().stream())
                .map(LibraryData::fileName)
                .filter(name -> name != null && name.endsWith(JAR_SUFFIX))
                .forEach(jars::add);
        return new LibraryData(root, List.copyOf(jars));
    }

    /**
     * @return the file name of a class path entry, or null if it has none
     */
    private static @Nullable String fileName(String entry) {
        try {
            Path name = Path.of(entry).getFileName();
            return name == null ? null : name.toString();
        } catch (InvalidPathException e) {
            return null;
        }
    }

    /**
     * @return the jar file names of the program whose directory has the
     * file {@code kind}, with that file, in the order of the names
     */
    public Map<String, Path> files(String kind) {
        if (root == null) {
            return Map.of();
        }
        Map<String, Path> files = Maps.newLinkedHashMap();
        for (String jar : jars) {
            Path file = root.resolve(jar).resolve(kind);
            if (Files.isRegularFile(file)) {
                files.put(jar, file);
            }
        }
        return Collections.unmodifiableMap(files);
    }

    /**
     * @return the file {@code kind} of the jar {@code jar} (a file name),
     * or null if the jar is not one of the program's or has no such file
     */
    public @Nullable Path file(String jar, String kind) {
        if (root == null || !jars.contains(jar)) {
            return null;
        }
        Path file = root.resolve(jar).resolve(kind);
        return Files.isRegularFile(file) ? file : null;
    }

    /**
     * @return the file {@code kind} of the JDK, or null if there is none
     */
    public @Nullable Path jdkFile(String kind) {
        if (root == null) {
            return null;
        }
        Path file = root.resolve(JDK).resolve(kind);
        return Files.isRegularFile(file) ? file : null;
    }

    /**
     * @return the lines of {@code file} that are not empty and do not start
     * with {@code #}
     */
    public static List<String> lines(Path file) {
        try {
            List<String> lines = new ArrayList<>();
            for (String line : Files.readAllLines(file, StandardCharsets.UTF_8)) {
                if (!line.isEmpty() && !line.startsWith("#")) {
                    lines.add(line);
                }
            }
            return lines;
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    /**
     * @return the pins of {@code file}: lines of a class name, a space and
     * the SHA-256 of the class file, by class name
     * @throws IllegalStateException if a line has no space or a name twice
     */
    public static Map<String, String> pins(Path file) {
        Map<String, String> pins = Maps.newMap();
        for (String line : lines(file)) {
            int space = line.indexOf(' ');
            if (space <= 0) {
                throw new IllegalStateException("not a pin line in " + file + ": " + line);
            }
            if (pins.put(line.substring(0, space), line.substring(space + 1)) != null) {
                throw new IllegalStateException("pinned twice in " + file + ": " + line);
            }
        }
        return pins;
    }
}
