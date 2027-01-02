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

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code boxed-values}: the types that each method of the program
 * {@code BoxedValues} returns, and the {@code valueOf} its call runs.
 */
class BoxedValuesTest {

    private static final String SHARED = "lambda-shared-edges:true;"
            + "lambda-own-args-direct:true;lambda-deterministic-order:true";

    private static final Map<String, Set<String>> WITH = Map.ofEntries(
            Map.entry("ofStatic", Set.of("java.lang.Integer")),
            Map.entry("ofInstance", Set.of("java.lang.Double")),
            Map.entry("ofReference", Set.of("java.lang.String")),
            Map.entry("ofIdentity", Set.of("java.lang.Integer")),
            Map.entry("ofFunctionCalledByFunction", Set.of("java.lang.Integer")),
            Map.entry("widenedInBetween", Set.of("java.lang.Long")),
            Map.entry("ofPrimitiveResult", Set.of()),
            Map.entry("ofArgument", Set.of("java.lang.Integer", "java.lang.Double")),
            Map.entry("ofArgumentBehindCaptured", Set.of("java.lang.Integer", "java.lang.Double")),
            Map.entry("ofArgumentOfConstructor", Set.of("java.lang.Long")),
            Map.entry("ofArgumentOfInstance", Set.of("java.lang.Integer")),
            Map.entry("ofArgumentOfInnerFunction", Set.of("java.lang.Integer")),
            Map.entry("ofArgumentWidenedInBetween", Set.of("java.lang.Long")),
            Map.entry("ofArgumentThroughTwo", Set.of("java.lang.Double")),
            Map.entry("ofArgumentBehindReceiver", Set.of("java.lang.Character")),
            Map.entry("ofArgumentInACircle", Set.of("java.lang.Integer")),
            // the Integer of the innermost function is one too many
            Map.entry("ofResultWidenedInBetween", Set.of("java.lang.Integer", "java.lang.Long")),
            Map.entry("byReflection", Set.of("java.lang.Boolean")),
            Map.entry("ofVoidByReflection", Set.of()));

    private static PointerAnalysisResult run(String... options) {
        List<String> all = new ArrayList<>(List.of(options));
        all.add("handle-invokedynamic:true");
        all.add("reflection-inference:string-constant");
        all.add("implicit-entries:false");
        all.add("only-app:false");
        Tests.testPTA(false, "lambda", "BoxedValues", all.toArray(String[]::new));
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static Map<String, Set<String>> returned(PointerAnalysisResult result) {
        Map<String, Set<String>> types = new TreeMap<>();
        for (JMethod method : program().getDeclaredMethods()) {
            if (WITH.containsKey(method.getName())) {
                types.put(method.getName(), method.getIR().getReturnVars().stream()
                        .flatMap(ret -> result.getPointsToSet(ret).stream())
                        .map(obj -> obj.getType().getName())
                        .collect(Collectors.toCollection(TreeSet::new)));
            }
        }
        return types;
    }

    private static JClass program() {
        return World.get().getClassHierarchy().getClass("BoxedValues");
    }

    private static Set<String> valueOfsOf(PointerAnalysisResult result, String name) {
        JMethod method = program().getDeclaredMethod(name);
        return result.getCallGraph().callSitesIn(method)
                .flatMap(site -> result.getCallGraph().edgesOutOf(site))
                .map(edge -> edge.getCallee())
                .filter(callee -> callee.getName().equals("valueOf"))
                .map(callee -> callee.getDeclaringClass().getSimpleName())
                .collect(Collectors.toSet());
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci", SHARED})
    void theResultHoldsTheBox(String options) {
        List<String> all = new ArrayList<>(List.of(options.split(";")));
        all.add("boxed-values:true");
        PointerAnalysisResult result = run(all.toArray(String[]::new));
        assertEquals(new TreeMap<>(WITH), returned(result));
        assertEquals(Set.of("Integer"), valueOfsOf(result, "ofStatic"));
        assertEquals(Set.of("Long"), valueOfsOf(result, "widenedInBetween"));
        assertEquals(Set.of("Integer"), valueOfsOf(result, "ofArgumentOfInnerFunction"));
        assertEquals(Set.of("Long"), valueOfsOf(result, "ofArgumentWidenedInBetween"));
        assertEquals(Set.of("Boolean"), valueOfsOf(result, "byReflection"));
        assertEquals(Set.of(), valueOfsOf(result, "ofPrimitiveResult"));
    }

    @Test
    void withoutTheOptionTheBoxIsMissing() {
        PointerAnalysisResult result = run();
        Map<String, Set<String>> types = returned(result);
        assertTrue(types.get("ofReference").contains("java.lang.String"));
        for (String name : List.of("ofStatic", "ofInstance", "widenedInBetween", "byReflection")) {
            assertEquals(Set.of(), types.get(name), name);
            assertFalse(valueOfsOf(result, name).iterator().hasNext(), name);
        }
    }
}
