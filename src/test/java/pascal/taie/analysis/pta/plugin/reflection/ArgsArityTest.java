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

package pascal.taie.analysis.pta.plugin.reflection;

import org.junit.jupiter.api.Test;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Sets;

import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-args-arity} ({@link ArityRelays}); fixture
 * {@code reflsound/ArgsArity}.
 */
class ArgsArityTest {

    private static final String DIR = "reflsound";

    private static final String MAIN = "ArgsArity";

    private static final String A = "ArgsArity$A";

    private static final String B = "ArgsArity$B";

    private static final String C = "ArgsArity$C";

    private static final String D = "ArgsArity$D";

    private static final String E = "ArgsArity$E";

    private static final String METHOD = "java.lang.reflect.Method";

    private static final String UNARY = "<ArgsArity: void unary(java.lang.Object)>";

    private static final String BINARY = "<ArgsArity: void binary(java.lang.Object,java.lang.Object)>";

    private static final String TERNARY = "<ArgsArity: void ternary(java.lang.Object,java.lang.Object,java.lang.Object)>";

    private static final String QUATERNARY = "<ArgsArity: void quaternary(java.lang.Object,java.lang.Object,"
            + "java.lang.Object,java.lang.Object)>";

    private static final String HOP = "<ArgsArity: java.lang.Object hop(java.lang.reflect.Method,"
            + "java.lang.Object,java.lang.Object[])>";

    private static final String TARGET_ONE = "<ArgsArity$Target: void <init>(java.lang.Object)>";

    private static final String TARGET_TWO = "<ArgsArity$Target: void <init>(java.lang.Object,java.lang.Object)>";

    @Test
    void offPassesEveryElementToEveryParameter() {
        PointerAnalysisResult pta = run(false);
        for (String callee : new String[]{UNARY, BINARY, TERNARY, QUATERNARY}) {
            assertTrue(types(pta, callee, 0).containsAll(Set.of(A, B, C, D)), callee + " " + types(pta, callee, 0));
        }
        assertEquals(Set.of(E), types(pta, TARGET_TWO, 0));
    }

    @Test
    void onPassesTheElementsOfAKnownLengthOnlyToThatManyParameters() {
        PointerAnalysisResult pta = run(true);
        assertEquals(Set.of(B, C), types(pta, UNARY, 0));
        assertEquals(Set.of(C), types(pta, BINARY, 0));
        assertEquals(Set.of(C), types(pta, BINARY, 1));
        assertEquals(Set.of(C), types(pta, QUATERNARY, 3));
        Set<String> ternary = types(pta, TERNARY, 0);
        assertTrue(ternary.containsAll(Set.of(A, C, D, METHOD)), ternary.toString());
        assertTrue(!ternary.contains(B) && !ternary.contains(E), ternary.toString());
        assertEquals(Set.of(E), types(pta, TARGET_ONE, 0));
        assertEquals(Set.of(), types(pta, TARGET_TWO, 0));
        assertEquals(Set.of(), types(pta, TARGET_TWO, 1));
    }

    /**
     * The second hop: the hop's own three-element array, which holds itself,
     * reaches its three parameters, and through them only the callees with
     * three parameters.
     */
    @Test
    void onKeepsTheHopArrayToThreeParameterCallees() {
        PointerAnalysisResult pta = run(true);
        Set<String> params = types(pta, HOP, 2);
        assertTrue(params.contains("java.lang.Object[]"), params.toString());
        assertTrue(types(pta, HOP, 0).contains(METHOD), types(pta, HOP, 0).toString());
        assertTrue(!types(pta, UNARY, 0).contains(D) && !types(pta, QUATERNARY, 0).contains(D));
    }

    @Test
    void onKeepsEveryCallEdge() {
        Set<String> off = edges(run(false));
        Set<String> on = edges(run(true));
        assertEquals(off, on);
        assertTrue(on.stream().anyMatch(e -> e.endsWith(UNARY)), on.toString());
        assertTrue(on.stream().anyMatch(e -> e.endsWith(TARGET_TWO)), on.toString());
    }

    /**
     * An array that reaches the argument variable after the call has its
     * targets (made by one of them) goes to the relay of its length only.
     */
    @Test
    void onPassesALateArrayByItsLength() {
        PointerAnalysisResult pta = run(true);
        assertEquals(Set.of("ArgsArity$F"), types(pta, "<ArgsArity$Late: void one(java.lang.Object)>", 0));
        String two = "<ArgsArity$Late: void two(java.lang.Object,java.lang.Object)>";
        assertEquals(Set.of(), types(pta, two, 0));
        assertEquals(Set.of(), types(pta, two, 1));
    }

    private static PointerAnalysisResult run(boolean on) {
        Tests.testPTA(false, DIR, MAIN,
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-args-arity:" + on);
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static Set<String> types(PointerAnalysisResult pta, String method, int index) {
        JMethod m = Objects.requireNonNull(World.get().getClassHierarchy().getMethod(method), method);
        Var param = m.getIR().getParam(index);
        return pta.getPointsToSet(param).stream()
                .map(Obj::getType)
                .map(Object::toString)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(ArgsArityTest::edge)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static String edge(Edge<Invoke, JMethod> edge) {
        return edge.getCallSite().getContainer().getSignature() + " " + edge.getCallSite().getIndex()
                + " -> " + edge.getCallee().getSignature();
    }
}
