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

package pascal.taie.analysis.pta;

import javax.tools.ToolProvider;
import java.io.File;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Path;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Compiles fixture {@code pta/splits}, the library and the application to
 * directories of their own: a class file tells which class path entry it
 * comes from, a source file does not.
 */
public final class SplitsFixture {

    private static final String DIR = "src/test/resources/pta/splits/";

    private final String library;

    private final String application;

    public SplitsFixture(Path classes) {
        this(classes, DIR);
    }

    /**
     * @param sources the directory with the sources, in {@code lib/} and
     *                {@code app/}
     */
    public SplitsFixture(Path classes, String sources) {
        library = classes.resolve("library").toString();
        application = classes.resolve("app").toString();
        compile(library, sources + "lib");
        compile(application, sources + "app");
    }

    private void compile(String out, String sources) {
        String[] args = Stream.concat(Stream.of("-nowarn", "-d", out, "-cp", library),
                        Stream.of(Objects.requireNonNull(new File(sources).list()))
                                .map(name -> sources + '/' + name))
                .toArray(String[]::new);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, args));
    }

    /**
     * Runs the program on the JVM of the test.
     *
     * @return the content of the named static set of strings after the run
     */
    public Set<String> run(String main, String field) throws Exception {
        URL[] path = {Path.of(library).toUri().toURL(), Path.of(application).toUri().toURL()};
        try (URLClassLoader loader = new URLClassLoader(path,
                ClassLoader.getPlatformClassLoader())) {
            Class<?> program = loader.loadClass(main);
            Method method = program.getDeclaredMethod("main", String[].class);
            method.setAccessible(true);
            method.invoke(null, (Object) new String[0]);
            Field seen = program.getDeclaredField(field);
            seen.setAccessible(true);
            return ((Set<?>) seen.get(null)).stream().map(String.class::cast)
                    .collect(Collectors.toSet());
        }
    }

    /**
     * @return the command line that analyses the program
     */
    public String[] arguments(String main, String options) {
        return arguments(application, library, main, options);
    }

    /**
     * @return the same for the source files, whose classes do not tell where
     * they come from
     */
    public static String[] sourceArguments(String main, String options) {
        return arguments(DIR + "app", DIR + "lib", main, options);
    }

    /**
     * @return the same with every class on the class path of the libraries
     */
    public String[] argumentsWithoutApplication(String main, String options) {
        return new String[]{"-pp", "-cp", application, "-cp", library, "-m", main,
                "-a", PointerAnalysis.ID + "=implicit-entries:false;" + options};
    }

    private static String[] arguments(String application, String library,
                                      String main, String options) {
        return new String[]{"-pp", "-acp", application, "-cp", library, "-m", main,
                "-a", PointerAnalysis.ID + "=implicit-entries:false;" + options};
    }
}
