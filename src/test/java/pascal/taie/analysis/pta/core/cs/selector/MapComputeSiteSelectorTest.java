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
import pascal.taie.language.classes.Subsignature;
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
 * Option {@code map-compute-site-contexts} on fixture {@code mapcompute}
 * (the JDK analysed, without reflection members, so the JDK carries no
 * universe pool): without the option the functions of the computeIfAbsent
 * calls of one map kind get each other's keys; with it each function gets
 * only the keys of the calls that pass it, also through the delegating
 * Properties and SynchronizedMap and TreeMap's helper; a function passed
 * to two calls and called directly keeps all three keys, a reflective call
 * keeps its key, and the context-insensitive facts only shrink.
 */
class MapComputeSiteSelectorTest {

    private static final Set<String> KEYS = Set.of("ChmKey1", "ChmKey2", "HashKey1", "HashKey2",
            "TreeKey1", "TreeKey2", "PropKey1", "PropKey2", "SyncKey1", "SyncKey2", "FnKey1", "FnKey2",
            "SharedKey1", "SharedKey2", "SharedDirect", "ReflKey");

    /**
     * Each sink of one call and the key class of its call.
     */
    private static final Map<String, String> OWN = Map.ofEntries(
            Map.entry("sinkChm1", "ChmKey1"), Map.entry("sinkChm2", "ChmKey2"),
            Map.entry("sinkHash1", "HashKey1"), Map.entry("sinkHash2", "HashKey2"),
            Map.entry("sinkTree1", "TreeKey1"), Map.entry("sinkTree2", "TreeKey2"),
            Map.entry("sinkProp1", "PropKey1"), Map.entry("sinkProp2", "PropKey2"),
            Map.entry("sinkSync1", "SyncKey1"), Map.entry("sinkSync2", "SyncKey2"),
            Map.entry("sinkFn1", "FnKey1"), Map.entry("sinkFn2", "FnKey2"));

    /**
     * Each sink of one call and the key class of the other call of its kind.
     */
    private static final Map<String, String> OTHER = Map.ofEntries(
            Map.entry("sinkChm1", "ChmKey2"), Map.entry("sinkChm2", "ChmKey1"),
            Map.entry("sinkHash1", "HashKey2"), Map.entry("sinkHash2", "HashKey1"),
            Map.entry("sinkTree1", "TreeKey2"), Map.entry("sinkTree2", "TreeKey1"),
            Map.entry("sinkProp1", "PropKey2"), Map.entry("sinkProp2", "PropKey1"),
            Map.entry("sinkSync1", "SyncKey2"), Map.entry("sinkSync2", "SyncKey1"),
            Map.entry("sinkFn1", "FnKey2"), Map.entry("sinkFn2", "FnKey1"));

    private static final Subsignature COMPUTE = Subsignature.get(
            "java.lang.Object computeIfAbsent(java.lang.Object,java.util.function.Function)");

    private record Facts(Map<String, Set<String>> sinkKeys, Map<String, Set<String>> sinkObjs,
                         Set<String> methods, Set<String> edges) {
    }

    @Test
    void withoutTheOptionTheCallsOfAKindShareTheirKeys() {
        Facts off = solve("ci", false);
        OWN.forEach((sink, own) -> {
            Set<String> keys = off.sinkKeys().get(sink);
            assertTrue(keys.contains(own) && keys.contains(OTHER.get(sink)), sink + " " + keys);
        });
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj"})
    void withTheOptionEachFunctionGetsTheKeysOfItsCalls(String cs) {
        Facts on = solve(cs, true);
        OWN.forEach((sink, own) -> assertEquals(Set.of(own), on.sinkKeys().get(sink), sink));
        assertEquals(Set.of("SharedKey1", "SharedKey2", "SharedDirect"), on.sinkKeys().get("sinkShared"));
        assertTrue(on.sinkKeys().get("sinkRefl").contains("ReflKey"), "sinkRefl " + on.sinkKeys());
    }

    @Test
    void theOptionOnlyRemovesContextInsensitiveFacts() {
        Facts off = solve("ci", false);
        Facts on = solve("ci", true);
        assertSubset("methods", off.methods(), on.methods());
        assertSubset("edges", off.edges(), on.edges());
        off.sinkObjs().keySet().forEach(sink -> assertSubset(sink,
                off.sinkObjs().get(sink), on.sinkObjs().getOrDefault(sink, Set.of())));
        assertEquals(off.sinkObjs().keySet(), on.sinkObjs().keySet(), "sinks");
    }

    @Test
    void theCoveredMethodsAreTheJdkComputeIfAbsentBodies() {
        solve("ci", false);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        MapComputeSiteSelector selector = new MapComputeSiteSelector(ContextSelectorFactory.makeCISelector());
        for (String name : List.of("java.util.HashMap", "java.util.concurrent.ConcurrentHashMap",
                "java.util.TreeMap", "java.util.Map", "java.util.Properties")) {
            assertTrue(selector.isCovered(compute(hierarchy, name)), name);
        }
        JMethod get = Objects.requireNonNull(classOf(hierarchy, "java.util.HashMap")
                .getDeclaredMethod(Subsignature.get("java.lang.Object get(java.lang.Object)")));
        assertFalse(selector.isCovered(get), "HashMap.get");
        JMethod apply = Objects.requireNonNull(classOf(hierarchy, "Fn1")
                .getDeclaredMethod(Subsignature.get("java.lang.Object apply(java.lang.Object)")));
        assertFalse(selector.isCovered(apply), "Fn1.apply");
    }

    private static JMethod compute(ClassHierarchy hierarchy, String name) {
        return Objects.requireNonNull(classOf(hierarchy, name).getDeclaredMethod(COMPUTE), name);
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
        Main.main("-cp", "src/test/resources/pta/mapcompute", "-m", "MapComputeCtx",
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:false;handle-invokedynamic:true;"
                        + "distinguish-string-constants:all;reflection-inference:string-constant;"
                        + "map-compute-site-contexts:" + option + ";");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> sinkKeys = Maps.newOrderedMap();
        Map<String, Set<String>> sinkObjs = Maps.newOrderedMap();
        for (CSVar v : pta.getCSVars()) {
            JMethod method = v.getVar().getMethod();
            if (!method.getName().startsWith("sink")
                    || v.getVar() != method.getIR().getParam(0)) {
                continue;
            }
            PointsToSet pts = v.getPointsToSet();
            Set<String> keys = sinkKeys.computeIfAbsent(method.getName(), k -> Sets.newOrderedSet());
            Set<String> objs = sinkObjs.computeIfAbsent(method.getName(), k -> Sets.newOrderedSet());
            if (pts != null) {
                pts.objects().forEach(o -> {
                    String type = o.getObject().getType().getName();
                    if (KEYS.contains(type)) {
                        keys.add(type);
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
        return new Facts(sinkKeys, sinkObjs, methods, edges);
    }
}
