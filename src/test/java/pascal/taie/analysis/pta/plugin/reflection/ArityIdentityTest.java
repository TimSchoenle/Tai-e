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
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Options {@code reflection-args-arity} and {@code identity-call-passthrough}
 * in one analysis (s118 mg2, cb3); fixture {@code reflsound/ArityIdentity}.
 * Expectations written before the first run: each option alone removes its
 * own facts, both together remove at least the union of them (each
 * variable's set is within the intersection of the single-option sets), and
 * every run keeps the same call edges.
 */
class ArityIdentityTest {

    private static final String DIR = "reflsound";

    private static final String MAIN = "ArityIdentity";

    private static final String MAIN_SIG = "<ArityIdentity: void main(java.lang.String[])>";

    private static final String UNARY = "<ArityIdentity: java.lang.Object unary(java.lang.Object)>";

    private static final String BINARY = "<ArityIdentity: java.lang.Object binary(java.lang.Object,java.lang.Object)>";

    private static final String P = "ArityIdentity$P";

    private static final String Q = "ArityIdentity$Q";

    private static final String R = "ArityIdentity$R";

    private static final String S = "ArityIdentity$S";

    /** Variables of the fixture: a parameter or the result of the id call. */
    private static final String[] VARS = {"U.p", "U.r", "B.p", "B.q", "B.r", "M.r"};

    @Test
    void bothOff() {
        Map<String, Set<String>> off = run(false, "none");
        assertEquals(Set.of(P, Q, S), off.get("U.p"));
        assertEquals(Set.of(P, Q, S), off.get("B.p"));
        assertEquals(Set.of(P, Q, S), off.get("B.q"));
        assertEquals(Set.of(P, Q, S, R), off.get("U.r"));
        assertEquals(Set.of(P, Q, S, R), off.get("M.r"));
    }

    @Test
    void arityAlone() {
        Map<String, Set<String>> arity = run(true, "none");
        assertEquals(Set.of(P, S), arity.get("U.p"));
        assertEquals(Set.of(Q, S), arity.get("B.p"));
        assertEquals(Set.of(Q, S), arity.get("B.q"));
        assertEquals(Set.of(P, Q, S, R), arity.get("U.r"));
        assertEquals(Set.of(P, Q, S, R), arity.get("M.r"));
    }

    @Test
    void identityAlone() {
        Map<String, Set<String>> identity = run(false, "regular");
        assertEquals(Set.of(P, Q), identity.get("U.p"));
        assertEquals(Set.of(P, Q), identity.get("B.p"));
        assertEquals(Set.of(P, Q), identity.get("B.q"));
        assertEquals(Set.of(P, Q), identity.get("U.r"));
        assertEquals(Set.of(P, Q), identity.get("B.r"));
        assertEquals(Set.of(R), identity.get("M.r"));
    }

    @Test
    void bothRemoveTheUnionOfTheirFacts() {
        Map<String, Set<String>> arity = run(true, "none");
        Map<String, Set<String>> identity = run(false, "regular");
        Set<String> arityEdges = edges(World.get().getResult(PointerAnalysis.ID));
        Map<String, Set<String>> both = run(true, "regular");
        Set<String> bothEdges = edges(World.get().getResult(PointerAnalysis.ID));
        for (String var : VARS) {
            Set<String> meet = Sets.newSet(arity.get(var));
            meet.retainAll(identity.get(var));
            assertTrue(meet.containsAll(both.get(var)), var + " " + both.get(var) + " not in " + meet);
        }
        assertEquals(Set.of(P), both.get("U.p"));
        assertEquals(Set.of(Q), both.get("B.p"));
        assertEquals(Set.of(Q), both.get("B.q"));
        assertEquals(Set.of(P), both.get("U.r"));
        assertEquals(Set.of(Q), both.get("B.r"));
        assertEquals(Set.of(R), both.get("M.r"));
        assertEquals(arityEdges, bothEdges);
        assertTrue(bothEdges.stream().anyMatch(e -> e.endsWith(UNARY)), bothEdges.toString());
        assertTrue(bothEdges.stream().anyMatch(e -> e.endsWith(BINARY)), bothEdges.toString());
    }

    @Test
    void everyRunKeepsTheCallEdges() {
        run(false, "none");
        Set<String> off = edges(World.get().getResult(PointerAnalysis.ID));
        run(false, "regular");
        assertEquals(off, edges(World.get().getResult(PointerAnalysis.ID)));
        run(true, "regular");
        assertEquals(off, edges(World.get().getResult(PointerAnalysis.ID)));
    }

    private static Map<String, Set<String>> run(boolean arity, String identity) {
        Tests.testPTA(false, DIR, MAIN,
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-args-arity:" + arity,
                "identity-call-passthrough:" + identity);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        return Map.of(
                "U.p", types(pta, param(UNARY, 0)),
                "U.r", types(pta, idResult(UNARY)),
                "B.p", types(pta, param(BINARY, 0)),
                "B.q", types(pta, param(BINARY, 1)),
                "B.r", types(pta, idResult(BINARY)),
                "M.r", types(pta, idResult(MAIN_SIG)));
    }

    private static JMethod method(String sig) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getMethod(sig), sig);
    }

    private static Var param(String sig, int index) {
        return method(sig).getIR().getParam(index);
    }

    /** The result variable of the method's call to {@code Id.id}. */
    private static Var idResult(String sig) {
        for (Stmt stmt : method(sig).getIR().getStmts()) {
            if (stmt instanceof Invoke invoke
                    && invoke.getMethodRef().getName().equals("id")
                    && invoke.getResult() != null) {
                return invoke.getResult();
            }
        }
        throw new AssertionError("no id call with a result in " + sig);
    }

    private static Set<String> types(PointerAnalysisResult pta, Var var) {
        return pta.getPointsToSet(var).stream()
                .map(Obj::getType)
                .map(Object::toString)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(ArityIdentityTest::edge)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static String edge(Edge<Invoke, JMethod> edge) {
        return edge.getCallSite().getContainer().getSignature() + " " + edge.getCallSite().getIndex()
                + " -> " + edge.getCallee().getSignature();
    }
}
