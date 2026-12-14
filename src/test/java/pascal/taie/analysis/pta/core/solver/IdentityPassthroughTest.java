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

package pascal.taie.analysis.pta.core.solver;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code identity-call-passthrough} (px/s118 cx2): at a call edge into
 * a method that returns its parameter {@code i} unchanged, the call's result
 * gets argument {@code i} at the caller's context instead of the callee's
 * return, which merges every caller of the callee's context. Expectations
 * written before the first run: under {@code ci} the cut separates the two
 * callers of each identity; it never adds a fact, keeps every call edge into
 * an identity and every reachable method; {@code exact} cuts static and
 * special calls only, {@code regular} also virtual and interface calls, the
 * same with call hubs as without.
 */
public class IdentityPassthroughTest {

    private static final String DIR = "identity";

    private static final String MAIN = "IdentityCalls";

    private static final String MAIN_SIG = "<IdentityCalls: void main(java.lang.String[])>";

    private static final String OPTION = "identity-call-passthrough:";

    private static final String HUBS = "call-hubs:true";

    private static final String BATCHED = "call-batching:batched";

    private static final Set<String> A = Set.of("IdA");

    private static final Set<String> B = Set.of("IdB");

    private static final Set<String> AB = Set.of("IdA", "IdB");

    private static final Set<String> ABC = Set.of("IdA", "IdB", "IdC");

    /** The returned parameter of the fixture's methods, -1 for no identity. */
    private static final Map<String, Integer> SHAPES = Map.ofEntries(
            Map.entry("<Ids: java.lang.Object id(java.lang.Object)>", 0),
            Map.entry("<Ids: java.lang.Object check(java.lang.Object,java.lang.String)>", 0),
            Map.entry("<Ids: java.lang.Object second(java.lang.Object,java.lang.Object)>", 1),
            Map.entry("<Ids: java.lang.Object reassigned(java.lang.Object)>", -1),
            Map.entry("<Ids: java.lang.Object either(java.lang.Object,java.lang.Object,boolean)>", -1),
            Map.entry("<Ids: java.lang.Object viaField(java.lang.Object)>", -1),
            Map.entry("<Ids: int number(int)>", -1),
            Map.entry("<IdBase: java.lang.Object vid(java.lang.Object)>", 0),
            Map.entry("<IdBase: java.lang.Object self()>", -1),
            Map.entry("<IdSub: java.lang.Object superId(java.lang.Object)>", -1),
            Map.entry("<IdOther: java.lang.Object vid(java.lang.Object)>", 0),
            Map.entry("<IdMixed: java.lang.Object vid(java.lang.Object)>", -1));

    @Test
    void shapes() {
        Tests.testPTA(false, DIR, MAIN, "cs:ci");
        SHAPES.forEach((sig, param) ->
                assertEquals(param, IdentityReturns.paramOf(method(sig)),
                        () -> sig + " " + method(sig).getIR().getStmts()));
    }

    @Test
    void refusesAnUnknownValue() {
        Throwable thrown = assertThrows(Throwable.class,
                () -> Tests.testPTA(false, DIR, MAIN, OPTION + "all"));
        assertTrue(Stream.iterate(thrown, t -> t != null, Throwable::getCause)
                        .anyMatch(t -> t instanceof ConfigException
                                && t.getMessage().startsWith("identity-call-passthrough")),
                thrown::toString);
    }

    @Test
    void offMergesTheCallersOfAnIdentity() {
        Snapshot off = run("ci", "none");
        assertEquals(AB, off.result("id", 0));
        assertEquals(AB, off.result("id", 1));
        assertEquals(AB, off.result("check", 0));
        assertEquals(AB, off.result("id", 2));
        assertEquals(ABC, off.result("superId", 0));
        assertEquals(ABC, off.result("superFresh", 0));
        assertEquals(ABC, off.result("vid", 0));
        assertEquals(ABC, off.result("vid", 3));
        assertEquals(Set.of("IdA", "IdB", "IdC", "IdD"), off.result("vid", 4));
    }

    @Test
    void exactSeparatesStaticAndSpecialCallers() {
        Snapshot on = run("ci", "exact");
        assertEquals(A, on.result("id", 0));
        assertEquals(B, on.result("id", 1));
        assertEquals(A, on.result("check", 0));
        assertEquals(B, on.result("check", 1));
        assertEquals(A, on.result("id", 2));
        assertEquals(B, on.result("second", 0));
        assertEquals(A, on.result("superId", 0));
        assertEquals(Set.of("IdC"), on.result("superFresh", 0));
        // virtual calls keep the merged return
        assertEquals(ABC, on.result("vid", 0));
        assertEquals(ABC, on.result("vid", 1));
        assertEquals(ABC, on.result("vid", 3));
        assertNotIdentitiesUnchanged(on);
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void regularAlsoSeparatesVirtualCallers(boolean hubs) {
        Snapshot on = hubs ? run("ci", "regular", BATCHED, HUBS) : run("ci", "regular");
        assertEquals(A, on.result("id", 0));
        assertEquals(B, on.result("id", 1));
        assertEquals(A, on.result("superId", 0));
        assertEquals(A, on.result("vid", 0));
        assertEquals(B, on.result("vid", 1));
        // two identity targets
        assertEquals(A, on.result("vid", 2));
        assertEquals(B, on.result("vid", 3));
        // an identity and a target returning its own object
        assertEquals(Set.of("IdA", "IdD"), on.result("vid", 4));
        assertNotIdentitiesUnchanged(on);
    }

    @Test
    void callHubsGiveTheSameResult() {
        Snapshot plain = run("ci", "regular");
        Snapshot hubs = run("ci", "regular", BATCHED, HUBS);
        assertEquals(plain.edges(), hubs.edges());
        assertEquals(plain.reached(), hubs.reached());
        assertEquals(plain.pointsTo(), hubs.pointsTo());
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-call", "1-obj", "2-obj", "2-type"})
    void neverAddsAFactAndKeepsTheCalls(String cs) {
        Snapshot off = run(cs, "none");
        for (String mode : new String[]{"exact", "regular"}) {
            Snapshot on = run(cs, mode);
            String where = cs + " " + mode;
            assertTrue(off.edges().containsAll(on.edges()), where + ": call edges");
            assertEquals(off.reached(), on.reached(), where + ": reachable methods");
            assertEquals(off.pointsTo().keySet(), on.pointsTo().keySet(), where + ": variables");
            off.pointsTo().forEach((var, objs) ->
                    assertTrue(objs.containsAll(on.pointsTo().get(var)), where + ": " + var));
            // every call edge into an identity is kept
            off.edges().stream()
                    .filter(e -> SHAPES.entrySet().stream()
                            .anyMatch(s -> s.getValue() >= 0 && e.endsWith(s.getKey())))
                    .forEach(e -> assertTrue(on.edges().contains(e), where + ": " + e));
        }
    }

    private static void assertNotIdentitiesUnchanged(Snapshot on) {
        assertEquals(ABC, on.result("reassigned", 0));
        assertEquals(AB, on.result("either", 0));
        assertEquals(AB, on.result("viaField", 0));
    }

    private static JMethod method(String signature) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getMethod(signature),
                signature);
    }

    /**
     * @param results per "callee name#occurrence" in main the type names of
     *                the objects of the call's result
     */
    private record Snapshot(Set<String> edges, Set<String> reached,
                            Map<String, Set<String>> pointsTo,
                            Map<String, Set<String>> results) {

        Set<String> result(String callee, int occurrence) {
            return Objects.requireNonNull(results.get(callee + "#" + occurrence),
                    callee + "#" + occurrence);
        }
    }

    private static Snapshot run(String cs, String mode, String... more) {
        String[] opts = new String[2 + more.length];
        opts[0] = "cs:" + cs;
        opts[1] = OPTION + mode;
        System.arraycopy(more, 0, opts, 2, more.length);
        Tests.testPTA(false, DIR, MAIN, opts);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        CallGraph<Invoke, JMethod> callGraph = pta.getCallGraph();
        Set<String> edges = callGraph.edges()
                .map(e -> e.getKind() + " " + e.getCallSite().getContainer()
                        + "[" + e.getCallSite().getIndex() + "] -> " + e.getCallee())
                .collect(Collectors.toCollection(Sets::newSet));
        Set<String> reached = callGraph.reachableMethods()
                .map(JMethod::toString)
                .collect(Collectors.toCollection(Sets::newSet));
        Map<String, Set<String>> pointsTo = Maps.newMap();
        for (Var var : pta.getVars()) {
            pointsTo.put(var.getMethod() + "/" + var.getName(), texts(pta.getPointsToSet(var)));
        }
        Map<String, Set<String>> results = Maps.newMap();
        Map<String, Integer> seen = Maps.newMap();
        for (Stmt stmt : method(MAIN_SIG).getIR()) {
            if (stmt instanceof Invoke invoke && invoke.getResult() != null) {
                String name = invoke.getMethodRef().getName();
                int n = seen.merge(name, 1, Integer::sum) - 1;
                results.put(name + "#" + n, types(pta.getPointsToSet(invoke.getResult())));
            }
        }
        return new Snapshot(edges, reached, pointsTo, results);
    }

    private static Set<String> texts(Set<Obj> objs) {
        return objs.stream().map(Obj::toString).collect(Collectors.toCollection(Sets::newSet));
    }

    private static Set<String> types(Set<Obj> objs) {
        return objs.stream().map(o -> o.getType().getName())
                .collect(Collectors.toCollection(Sets::newSet));
    }
}
