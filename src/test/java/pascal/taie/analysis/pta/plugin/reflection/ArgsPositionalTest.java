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
 * Option {@code reflection-args-positional} ({@link PositionalArgs});
 * fixture {@code reflsound/ArgsPositional}, alone and with option
 * {@code reflection-args-arity}.
 */
class ArgsPositionalTest {

    private static final String DIR = "reflsound";

    private static final String MAIN = "ArgsPositional";

    private static final String A = "ArgsPositional$A";

    private static final String B = "ArgsPositional$B";

    private static final String C = "ArgsPositional$C";

    private static final String D = "ArgsPositional$D";

    private static final String E = "ArgsPositional$E";

    private static final String F = "ArgsPositional$F";

    private static final String TWO = "<ArgsPositional: void two(java.lang.Object,java.lang.Object)>";

    private static final String THREE = "<ArgsPositional: void three(java.lang.Object,java.lang.Object,"
            + "java.lang.Object)>";

    private static final String PAIR_INIT = "<ArgsPositional$Pair: void <init>(java.lang.Object,java.lang.Object)>";

    private static final String PAIR = "<ArgsPositional: void pair(java.lang.Object,java.lang.Object)>";

    @Test
    void offPassesEveryElementToEveryParameter() {
        PointerAnalysisResult pta = run(false, false, "ci");
        assertEquals(Set.of(A, B, C, D, E, F), types(pta, TWO, 0));
        assertEquals(Set.of(A, B, C, D, E, F), types(pta, TWO, 1));
        assertEquals(Set.of(A, C), types(pta, THREE, 0));
        assertEquals(Set.of(A, C), types(pta, THREE, 2));
        assertEquals(Set.of(A, B), types(pta, PAIR_INIT, 0));
        assertEquals(Set.of(A, B), types(pta, PAIR_INIT, 1));
        assertEquals(Set.of(C, D), types(pta, PAIR, 0));
        assertEquals(Set.of(C, D), types(pta, PAIR, 1));
    }

    /**
     * Static and instance methods and a constructor, with and without
     * reflection-args-arity, context-insensitive and under 1-call (the
     * elements are read in the caller's context, the parameters written in
     * the callee's).
     */
    @Test
    void onPassesAResolvedElementOnlyToTheParameterOfItsIndex() {
        for (String cs : new String[]{"ci", "1-call"}) {
            for (boolean arity : new boolean[]{false, true}) {
                PointerAnalysisResult pta = run(true, arity, cs);
                String mode = "cs " + cs + " arity " + arity;
                assertEquals(Set.of(A, C, E, F), types(pta, TWO, 0), mode);
                assertEquals(Set.of(B, D, E, F), types(pta, TWO, 1), mode);
                assertEquals(Set.of(), types(pta, THREE, 0), mode);
                assertEquals(Set.of(A), types(pta, THREE, 1), mode);
                assertEquals(Set.of(C), types(pta, THREE, 2), mode);
                assertEquals(Set.of(A), types(pta, PAIR_INIT, 0), mode);
                assertEquals(Set.of(B), types(pta, PAIR_INIT, 1), mode);
                assertEquals(Set.of(C), types(pta, PAIR, 0), mode);
                assertEquals(Set.of(D), types(pta, PAIR, 1), mode);
            }
        }
    }

    @Test
    void onKeepsEveryCallEdge() {
        Set<String> off = edges(run(false, false, "ci"));
        Set<String> on = edges(run(true, false, "ci"));
        assertEquals(off, on);
        assertTrue(on.stream().anyMatch(e -> e.endsWith(TWO)), on.toString());
        assertTrue(on.stream().anyMatch(e -> e.endsWith(THREE)), on.toString());
    }

    private static PointerAnalysisResult run(boolean positional, boolean arity, String cs) {
        Tests.testPTA(false, DIR, MAIN,
                "cs:" + cs,
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-args-arity:" + arity,
                PositionalArgs.OPTION + ":" + positional);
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
                .map(ArgsPositionalTest::edge)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static String edge(Edge<Invoke, JMethod> edge) {
        return edge.getCallSite().getContainer().getSignature() + " " + edge.getCallSite().getIndex()
                + " -> " + edge.getCallee().getSignature();
    }
}
