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

package pascal.taie.analysis.pta.core.cs.selector;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.config.ConfigException;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import javax.tools.ToolProvider;
import java.io.File;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code maker-result-types} on fixture {@code makersites}: the boxes
 * a static helper makes are one object without it, one per call of the helper
 * with it.
 */
class MakerSiteSelectorTest {

    private static final String DIR = "src/test/resources/pta/makersites";

    @TempDir
    private static Path classes;

    /**
     * Compiles the library and the application to directories of their own:
     * a class file tells which class path entry it comes from.
     */
    @BeforeAll
    static void compile() {
        String library = classes.resolve("library").toString();
        compile(library, library, DIR + "-lib");
        compile(classes.resolve("app").toString(), library, DIR);
    }

    private static void compile(String out, String classPath, String sources) {
        String[] args = Stream.concat(Stream.of("-nowarn", "-d", out, "-cp", classPath),
                        Stream.of(new File(sources).list()).map(name -> sources + "/" + name))
                .toArray(String[]::new);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, args));
    }

    private static final Set<String> BOTH = Set.of("One", "Two");

    private static final String SCOPED =
            "1-pascal.taie.analysis.pta.core.cs.selector.other.ScopedSelector";

    private static final List<String> MAKERS = List.of(
            "sinkMade", "sinkSub", "sinkPassed", "sinkCircle", "sinkLibrary");

    /**
     * {@code sinkInside}: the boxes a library makes for itself.
     */
    private static final List<String> OTHERS = List.of("sinkKept", "sinkOther", "sinkInside");

    @Test
    void withoutTheOptionTheBoxesOfAMakerAreOne() {
        Map<String, Set<String>> sinks = solve("ci", "");
        MAKERS.forEach(sink -> assertHolds(sinks, sink, BOTH, BOTH));
        OTHERS.forEach(sink -> assertHolds(sinks, sink, BOTH, BOTH));
    }

    @ParameterizedTest
    @ValueSource(strings = {"fifo", "topo", "lrf"})
    void eachCallOfAMakerHasItsBox(String order) {
        Map<String, Set<String>> sinks = solve("ci", "maker-result-types:[Box,LibraryBox];worklist-order:" + order + ";");
        MAKERS.forEach(sink -> assertHolds(sinks, sink, Set.of("One"), Set.of("Two")));
        OTHERS.forEach(sink -> assertHolds(sinks, sink, BOTH, BOTH));
    }

    @Test
    void anOptionThatChangesNothingIsRefused() {
        assertRefused("NoSuchBox", "ci", "maker-result-types:[NoSuchBox];");
        // no helper returns an object of this class
        assertRefused("changed nothing", "ci", "maker-result-types:[One];");
        assertRefused("changed nothing", SCOPED, "maker-result-types:[One];");
    }

    /**
     * Under a selector with contexts of its own a maker needs none of this
     * option: its objects are split by those contexts, which is a change too.
     */
    @Test
    void aSplitUnderAContextOfTheSelectorIsAChange() {
        assertHolds(solve("1-call", "maker-result-types:[Box];"), "sinkMade", Set.of("One"), Set.of("Two"));
        // every call of a maker comes from an instance method, which runs under its receiver
        run("ScopedMakers", SCOPED, "");
        assertHolds(sinks(), "sinkRoom", BOTH, BOTH);
        run("ScopedMakers", SCOPED, "maker-result-types:[Box];");
        assertHolds(sinks(), "sinkRoom", Set.of("One"), Set.of("Two"));
    }

    private static void assertRefused(String text, String cs, String options) {
        Throwable thrown = assertThrows(ConfigException.class, () -> run(cs, options));
        assertTrue(thrown.getMessage().contains(text), thrown.getMessage());
    }

    private static void assertHolds(Map<String, Set<String>> sinks, String sink,
                                    Set<String> first, Set<String> second) {
        assertEquals(first, sinks.get(sink + "1"), sink + "1");
        assertEquals(second, sinks.get(sink + "2"), sink + "2");
    }

    private static void run(String cs, String options) {
        run("MakerSites", cs, options);
    }

    private static void run(String main, String cs, String options) {
        Main.main("-cp", classes.resolve("library").toString(),
                "-acp", classes.resolve("app").toString(), "-m", main,
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:false;" + options);
    }

    /**
     * @return the classes of the objects that reach each sink
     */
    private static Map<String, Set<String>> solve(String cs, String options) {
        run(cs, options);
        return sinks();
    }

    private static Map<String, Set<String>> sinks() {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> sinks = Maps.newOrderedMap();
        for (JMethod method : World.get().getMainMethod().getDeclaringClass().getDeclaredMethods()) {
            if (method.getName().startsWith("sink")) {
                sinks.put(method.getName(), pta.getPointsToSet(method.getIR().getParam(0)).stream()
                        .map(o -> o.getType().getName())
                        .collect(Collectors.toSet()));
            }
        }
        return sinks;
    }
}
