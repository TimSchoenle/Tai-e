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
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.ConfigException;
import pascal.taie.config.Configs;
import pascal.taie.config.Options;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.io.InputStream;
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
 * application class path entries that are regular files. Nothing else
 * under or above the directory is opened: no other name, no listing of a
 * directory; each file read is {@code <dir>/<name>/<kind>} for one of those
 * names or {@code jdk} and a fixed kind (the key of the data's user covers
 * exactly these files). A missing directory or file is no data;
 * the check that needs it then fails as a missing pin did.
 * <p>
 * The files are UTF-8 text; empty lines and lines starting with {@code #}
 * are skipped ({@link #lines}).
 * <p>
 * Acceptance (owner ruling S124-P13): a file that turns options on (pins of
 * a library jar or of the JDK) names each option it is accepted for, with
 * the premise or ruling its reading rests on, in a line
 * {@code #! accepted <option> <premise>} ({@link #accepted}). An option the
 * file has no such line for stands down for that jar ({@link #refusal}):
 * the data itself never turns an option on that was not accepted for it.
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
     * The start of a directive line; the only directive is
     * {@value #ACCEPTED}.
     */
    private static final String DIRECTIVE = "#!";

    /**
     * The start of an acceptance line: {@code #! accepted <option> <premise>}.
     */
    public static final String ACCEPTED = DIRECTIVE + " accepted ";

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
     * @return the file name of a class path entry that is a regular file,
     * or null for any other entry (a directory named like a jar has no
     * data: the data, and the key of its user, are filed by jar files)
     */
    private static @Nullable String fileName(String entry) {
        try {
            Path path = Path.of(entry);
            Path name = path.getFileName();
            return name == null || !Files.isRegularFile(path) ? null : name.toString();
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
        List<String> lines = new ArrayList<>();
        for (String line : allLines(file)) {
            if (!line.isEmpty() && !line.startsWith("#")) {
                lines.add(line);
            }
        }
        return lines;
    }

    /**
     * @return the options {@code file} is accepted for, each with the text
     * of its premise: its lines {@code #! accepted <option> <premise>}
     * (owner ruling S124-P13)
     * @throws IllegalStateException if a line starting with {@code #!} is not
     *                               such a line, has no premise, names an
     *                               option that is not a pointer analysis
     *                               option of the option definitions
     *                               ({@code tai-e-analyses.yml}), or names
     *                               an option twice
     */
    public static Map<String, String> accepted(Path file) {
        Map<String, String> accepted = Maps.newLinkedHashMap();
        for (String line : allLines(file)) {
            if (!line.startsWith(DIRECTIVE)) {
                continue;
            }
            if (!line.startsWith(ACCEPTED)) {
                throw new IllegalStateException("unknown directive in " + file + ": " + line);
            }
            String rest = line.substring(ACCEPTED.length());
            int space = rest.indexOf(' ');
            if (space <= 0 || rest.substring(space + 1).isBlank()) {
                throw new IllegalStateException("acceptance without option or premise in "
                        + file + ": " + line);
            }
            String option = rest.substring(0, space);
            if (!DefinedOptions.PTA.has(option)) {
                throw new IllegalStateException("acceptance of an unknown option in "
                        + file + ": " + line);
            }
            if (accepted.put(option, rest.substring(space + 1).strip()) != null) {
                throw new IllegalStateException("option accepted twice in " + file + ": " + line);
            }
        }
        return Collections.unmodifiableMap(accepted);
    }

    /**
     * The options of the pointer analysis as defined, with their defaults,
     * in {@code tai-e-analyses.yml}: the one list of option names an
     * acceptance line may name (read once, when first needed).
     */
    private static final class DefinedOptions {

        static final AnalysisOptions PTA = read();

        private DefinedOptions() {
        }

        private static AnalysisOptions read() {
            try (InputStream content = Configs.getAnalysisConfig()) {
                if (content == null) {
                    throw new IllegalStateException("the option definitions are missing");
                }
                return AnalysisConfig.parseConfigs(content).stream()
                        .filter(config -> config.getId().equals(PointerAnalysis.ID))
                        .findFirst()
                        .orElseThrow(() -> new IllegalStateException("no " + PointerAnalysis.ID
                                + " analysis in the option definitions"))
                        .getOptions();
            } catch (IOException e) {
                throw new UncheckedIOException(e);
            }
        }
    }

    /**
     * @return null if {@code file} is accepted for {@code option}
     * ({@link #accepted}), else the reason why the option stands down
     */
    public static @Nullable String refusal(Path file, String option) {
        return accepted(file).containsKey(option) ? null : refusal(file.toString(), option);
    }

    /**
     * @param what the data (a file, or a jar and the kind of its file)
     * @return the reason why {@code option} stands down for data without
     * an acceptance line for it
     */
    public static String refusal(String what, String option) {
        return what + " is not accepted for " + option + " (no line \"" + ACCEPTED + option
                + " <premise>\")";
    }

    private static List<String> allLines(Path file) {
        try {
            return Files.readAllLines(file, StandardCharsets.UTF_8);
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
