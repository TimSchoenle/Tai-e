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
import pascal.taie.analysis.pta.SplitsFixture;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code collect-site-contexts} on fixture {@code collects}: each call
 * of {@code collect} gives its own container, and a collector or a path the
 * option does not know gives what it gave without the option.
 */
class CollectSiteSelectorTest {

    private static final String DIR = "src/test/resources/pta/collects/";

    private static final String BASE = "only-app:false;cs:ci;"
            + "identity-call-passthrough:lambda;pfg-transfer-union:true;";

    private static final String ON = CollectSiteSelector.OPTION + ":true;";

    /**
     * The sinks with one container class, and that class.
     */
    private static final Map<String, Set<String>> APART = Map.ofEntries(
            Map.entry("sinkList", Set.of("java.util.ArrayList")),
            Map.entry("sinkSet", Set.of("java.util.HashSet")),
            Map.entry("sinkMap", Set.of("java.util.HashMap")),
            Map.entry("sinkLinked", Set.of("java.util.LinkedList")),
            Map.entry("sinkTree", Set.of("java.util.TreeSet")),
            Map.entry("sinkGrouped", Set.of("java.util.HashMap")),
            Map.entry("sinkTreeMap", Set.of("java.util.TreeMap")),
            Map.entry("sinkOwn", Set.of("Collects$Box")),
            Map.entry("sinkThree", Set.of("Collects$Box")),
            Map.entry("sinkParallel", Set.of("java.util.LinkedList")),
            Map.entry("sinkConcurrent", Set.of("java.util.concurrent.ConcurrentHashMap")),
            Map.entry("sinkOnce", Set.of("Gather$Shelf")),
            Map.entry("sinkHelper", Set.of("java.util.LinkedList", "java.util.TreeSet")));

    /**
     * What stays as it was: a library that collects and {@code collect}
     * through a method reference.
     */
    private static final List<String> SHARED = List.of("sinkLibrary", "sinkNamed");

    private static SplitsFixture fixture;

    @BeforeAll
    static void compile(@TempDir Path classes) {
        fixture = new SplitsFixture(classes, DIR);
    }

    @Test
    void withoutTheOptionEveryCallGivesEveryContainer() {
        Map<String, Set<String>> sinks = solve("");
        APART.forEach((sink, own) -> assertTrue(sinks.get(sink).size() > own.size(),
                sink + " " + sinks.get(sink)));
    }

    @ParameterizedTest
    @ValueSource(strings = {"fifo", "topo", "lrf"})
    void eachCallGivesItsOwnContainer(String order) {
        Map<String, Set<String>> sinks = solve(ON + "worklist-order:" + order + ";");
        APART.forEach((sink, own) -> assertEquals(own, sinks.get(sink), sink));
        SHARED.forEach(sink -> assertTrue(sinks.get(sink).contains("java.util.LinkedList")
                && sinks.get(sink).contains("java.util.ArrayList"), sink + " " + sinks.get(sink)));
    }

    /**
     * Whatever arrives at a sink in a run of the program is in its set.
     */
    @Test
    void nothingThatARunGivesIsMissing() throws Exception {
        Map<String, Set<String>> sinks = solve(ON);
        Set<String> seen = fixture.run("Collects", "SEEN");
        assertEquals(sinks.keySet(),
                seen.stream().map(one -> one.split(" ")[0]).collect(Collectors.toSet()));
        for (String one : seen) {
            String[] part = one.split(" ");
            assertTrue(sinks.get(part[0]).contains(part[1]),
                    one + " is not in " + sinks.get(part[0]));
        }
    }

    @Test
    void theOptionOnlyRemovesFacts() {
        Map<String, Set<String>> without = solve("");
        solve(ON).forEach((sink, types) -> {
            Set<String> more = new TreeSet<>(types);
            more.removeAll(without.get(sink));
            assertEquals(Set.of(), more, sink + " without the option: " + without.get(sink));
        });
    }

    private static Map<String, Set<String>> solve(String options) {
        Main.main(fixture.arguments("Collects", BASE + options));
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass("Collects"));
        Map<String, Set<String>> sinks = Maps.newMap();
        for (JMethod method : main.getDeclaredMethods()) {
            if (method.getName().startsWith("sink")) {
                sinks.put(method.getName(), pta.getPointsToSet(method.getIR().getParam(0)).stream()
                        .map(obj -> obj.getType().getName()).collect(Collectors.toSet()));
            }
        }
        return sinks;
    }
}
