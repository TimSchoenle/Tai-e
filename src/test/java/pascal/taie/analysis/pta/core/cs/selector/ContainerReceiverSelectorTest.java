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

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code container-receiver-contexts} on fixture {@code containerctx}
 * (the JDK analysed, its methods under the empty context of {@code cs:ci}
 * as under the consumer's scope selector): without the option the two
 * containers of a kind merge what their users store; with it each user reads
 * back only its own objects, through gets, entry views, value views,
 * iterators, list nodes and tree entries, and the context-insensitive facts
 * only shrink.
 */
class ContainerReceiverSelectorTest {

    private static final Set<String> FIXTURE = Set.of("MapA", "MapB", "ListC", "ListD",
            "LinkE", "LinkF", "TreeG", "TreeH", "OwnI");

    /**
     * Each sink and the one fixture class that its user stores.
     */
    private static final Map<String, String> OWN = Map.ofEntries(
            Map.entry("sinkMapGet1", "MapA"), Map.entry("sinkMapGet2", "MapB"),
            Map.entry("sinkMapEntry1", "MapA"), Map.entry("sinkMapEntry2", "MapB"),
            Map.entry("sinkMapValues1", "MapA"), Map.entry("sinkMapValues2", "MapB"),
            Map.entry("sinkListGet1", "ListC"), Map.entry("sinkListGet2", "ListD"),
            Map.entry("sinkListIter1", "ListC"), Map.entry("sinkListIter2", "ListD"),
            Map.entry("sinkLinkFirst1", "LinkE"), Map.entry("sinkLinkFirst2", "LinkF"),
            Map.entry("sinkCopy1", "LinkE"), Map.entry("sinkCopy2", "LinkF"),
            Map.entry("sinkTreeGet1", "TreeG"), Map.entry("sinkTreeGet2", "TreeH"),
            Map.entry("sinkOwnGet", "OwnI"));

    /**
     * Each sink and the class that the other container of its kind holds.
     */
    private static final Map<String, String> OTHER = Map.ofEntries(
            Map.entry("sinkMapGet1", "MapB"), Map.entry("sinkMapGet2", "MapA"),
            Map.entry("sinkMapEntry1", "MapB"), Map.entry("sinkMapEntry2", "MapA"),
            Map.entry("sinkMapValues1", "MapB"), Map.entry("sinkMapValues2", "MapA"),
            Map.entry("sinkListGet1", "ListD"), Map.entry("sinkListGet2", "ListC"),
            Map.entry("sinkListIter1", "ListD"), Map.entry("sinkListIter2", "ListC"),
            Map.entry("sinkLinkFirst1", "LinkF"), Map.entry("sinkLinkFirst2", "LinkE"),
            Map.entry("sinkCopy1", "LinkF"), Map.entry("sinkCopy2", "LinkE"),
            Map.entry("sinkTreeGet1", "TreeH"), Map.entry("sinkTreeGet2", "TreeG"),
            Map.entry("sinkOwnGet", "MapA"));

    private record Facts(Map<String, Set<String>> sinkTypes, Map<String, Set<String>> sinkObjs,
                         Set<String> methods, Set<String> edges) {
    }

    @Test
    void withoutTheOptionTheContainersOfAKindMerge() {
        Facts off = solve("ci", false);
        assertEquals(OWN.keySet(), off.sinkTypes().keySet(), "sinks");
        OWN.forEach((sink, own) -> {
            Set<String> types = off.sinkTypes().get(sink);
            assertTrue(types.contains(own) && types.contains(OTHER.get(sink)),
                    sink + " " + types);
        });
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-throwableObj"})
    void withTheOptionEachUserReadsOnlyItsOwnObjects(String cs) {
        Facts on = solve(cs, true);
        assertEquals(OWN.keySet(), on.sinkTypes().keySet(), "sinks");
        OWN.forEach((sink, own) ->
                assertEquals(Set.of(own), on.sinkTypes().get(sink), sink));
    }

    @Test
    void theOptionOnlyRemovesContextInsensitiveFacts() {
        Facts off = solve("ci", false);
        Facts on = solve("ci", true);
        assertSubset("methods", off.methods(), on.methods());
        assertSubset("edges", off.edges(), on.edges());
        OWN.keySet().forEach(sink -> assertSubset(sink,
                off.sinkObjs().get(sink), on.sinkObjs().get(sink)));
    }

    @Test
    void theContainerClassesComeFromTheHierarchy() {
        solve("ci", false);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        ContainerReceiverSelector selector = new ContainerReceiverSelector(
                ContextSelectorFactory.makeCISelector(), hierarchy);
        for (String name : List.of("java.util.HashMap", "java.util.HashMap$Node",
                "java.util.HashMap$EntryIterator", "java.util.TreeMap$Entry",
                "java.util.LinkedList$Node", "java.util.ArrayList$Itr",
                "java.util.Collections", "java.util.Arrays", "java.util.Map$Entry")) {
            assertTrue(selector.isContainerClass(classOf(hierarchy, name)), name);
        }
        for (String name : List.of("MyMap", "java.util.Optional", "java.util.Scanner",
                "java.lang.Object", "java.lang.String")) {
            assertFalse(selector.isContainerClass(classOf(hierarchy, name)), name);
        }
    }

    private static JClass classOf(ClassHierarchy hierarchy, String name) {
        return Objects.requireNonNull(hierarchy.getClass(name), name);
    }

    private static void assertSubset(String what, Set<String> off, Set<String> on) {
        Set<String> gained = Sets.newOrderedSet();
        gained.addAll(on);
        gained.removeAll(off);
        assertEquals(Set.of(), gained, "gained " + what);
    }

    private static Facts solve(String cs, boolean option) {
        Main.main("-cp", "src/test/resources/pta/containerctx", "-m", "ContainerCtx",
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:false;"
                        + ContainerOwnersTest.PASSED + "container-receiver-contexts:" + option + ";");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> sinkTypes = Maps.newOrderedMap();
        Map<String, Set<String>> sinkObjs = Maps.newOrderedMap();
        for (CSVar v : pta.getCSVars()) {
            JMethod method = v.getVar().getMethod();
            if (!method.getName().startsWith("sink")
                    || v.getVar() != method.getIR().getParam(0)) {
                continue;
            }
            PointsToSet pts = v.getPointsToSet();
            Set<String> types = sinkTypes.computeIfAbsent(method.getName(), k -> Sets.newOrderedSet());
            Set<String> objs = sinkObjs.computeIfAbsent(method.getName(), k -> Sets.newOrderedSet());
            if (pts != null) {
                pts.objects().forEach(o -> {
                    String type = o.getObject().getType().getName();
                    if (FIXTURE.contains(type)) {
                        types.add(type);
                    }
                    objs.add(o.getObject().toString());
                });
            }
        }
        Set<String> methods = pta.getCallGraph().reachableMethods()
                .map(JMethod::getSignature)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        Set<String> edges = pta.getCallGraph().edges()
                .map(e -> e.getKind() + " " + e.getCallSite() + " -> " + e.getCallee())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        return new Facts(sinkTypes, sinkObjs, methods, edges);
    }
}
