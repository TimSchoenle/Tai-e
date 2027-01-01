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
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Options {@code getter-inlining}, {@code identity-call-passthrough} lambda
 * and {@code lambda-use-site-types} in one analysis (px/s118 mg3, jar cb5),
 * under {@code 1-obj}, where each of the three acts on the fixture
 * {@code TriMain}. Expectations written before the first run: the
 * context-insensitive facts of the combined run are a subset of each single
 * option's; its call edges are the identity-only run's less the edges
 * {@code lambda-use-site-types} alone removes, and its call edges and
 * points-to sets are those of the run with only the two lambda options
 * (getter-inlining keeps every context-insensitive fact); each option still
 * acts; the getter is no identity method, so no call edge takes both the
 * getter path and the identity path.
 */
class GetterIdentityUseSiteTest {

    private static final String DIR = "identity";

    private static final String MAIN = "TriMain";

    private static final String MAIN_SIG = "<TriMain: void main(java.lang.String[])>";

    private static final String BOX_GET = "<TriBox: java.lang.Object get()>";

    private static final String WRONG = "<TriMain: java.lang.Object wrongGetterRan()>";

    private static final String SUPPLIER = "<TriMain: java.lang.Object supplierRan()>";

    private static final String REFL_GET = "<TriRefl: java.lang.Object get()>";

    private static final String GETTER = "getter-inlining:true";

    private static final String GETTER_ALL = "getter-inlining:all";

    private static final String IDENTITY =
            "identity-call-passthrough:lambda;pfg-transfer-union:true";

    private static final String USE_SITES = "lambda-use-site-types:true";

    @Test
    void combinedFactsAreASubsetOfEachSingleOption() {
        Snapshot all = run(GETTER, IDENTITY, USE_SITES);
        for (Snapshot single : List.of(run(GETTER), run(IDENTITY), run(USE_SITES))) {
            String where = single.options().toString();
            assertTrue(single.edges().containsAll(all.edges()), where + ": call edges");
            assertTrue(single.reached().containsAll(all.reached()), where + ": reachable methods");
            all.pointsTo().forEach((var, objs) -> {
                Set<String> singleObjs = single.pointsTo().get(var);
                assertTrue(singleObjs != null && singleObjs.containsAll(objs),
                        where + ": " + var + " " + objs + " vs " + singleObjs);
            });
        }
    }

    @Test
    void combinedCallEdgesAreTheIdentityRunsLessTheUseSiteCuts() {
        Snapshot off = run();
        Snapshot useSites = run(USE_SITES);
        Snapshot identity = run(IDENTITY);
        Snapshot lambdas = run(IDENTITY, USE_SITES);
        Snapshot all = run(GETTER, IDENTITY, USE_SITES);
        Set<String> cut = Sets.newSet(off.edges());
        cut.removeAll(useSites.edges());
        assertFalse(cut.isEmpty(), "edges lambda-use-site-types removes");
        Set<String> expected = Sets.newSet(identity.edges());
        expected.removeAll(cut);
        assertEquals(expected, all.edges(), "call edges");
        assertEquals(lambdas.edges(), all.edges(), "call edges of the two lambda options");
        assertEquals(lambdas.reached(), all.reached(), "reachable methods");
        assertEquals(lambdas.pointsTo(), all.pointsTo(), "variables");
    }

    @Test
    void eachOptionStillActs() {
        Snapshot off = run();
        assertEquals(Set.of("TriA", "TriB"), off.result("apply", 0));
        assertEquals(Set.of("TriA", "TriB"), off.result("apply", 1));
        assertTrue(off.reached().contains(WRONG), "off: " + WRONG);
        assertTrue(off.contextLengths().get(BOX_GET).contains(1), "off: " + BOX_GET);
        // so the use-site cut below is that option's own in the combined run
        assertTrue(run(GETTER, IDENTITY).reached().contains(WRONG), "getter+identity: " + WRONG);
        Snapshot all = run(GETTER, IDENTITY, USE_SITES);
        assertEquals(Set.of("TriA"), all.result("apply", 0));
        assertEquals(Set.of("TriB"), all.result("apply", 1));
        assertFalse(all.reached().contains(WRONG), WRONG);
        assertTrue(all.reached().contains(SUPPLIER), SUPPLIER);
        assertEquals(List.of(0), all.contextLengths().get(BOX_GET), BOX_GET);
        JMethod boxGet = Objects.requireNonNull(
                World.get().getClassHierarchy().getMethod(BOX_GET), BOX_GET);
        assertEquals(IdentityReturns.NONE, IdentityReturns.paramOf(boxGet),
                "the getter is no identity method");
    }

    /**
     * Mode {@code all} of {@code getter-inlining} with the two lambda
     * options (px/s118 mg4, jar cb6). Expectations written before the first
     * run: the context-insensitive facts of the combined run are a subset of
     * each single option's and of the combined run with mode {@code exact};
     * each option still acts; the getter on the reflectively allocated
     * receiver (a mock object, whose object context the selector does not
     * report exact) keeps its object context with {@code exact} and runs in
     * the empty context only with {@code all}.
     */
    @Test
    void allModeWithBothLambdaOptions() {
        Snapshot exact = run(GETTER, IDENTITY, USE_SITES);
        Snapshot all = run(GETTER_ALL, IDENTITY, USE_SITES);
        for (Snapshot single : List.of(run(GETTER_ALL), run(IDENTITY), run(USE_SITES), exact)) {
            String where = single.options().toString();
            assertTrue(single.edges().containsAll(all.edges()), where + ": call edges");
            assertTrue(single.reached().containsAll(all.reached()), where + ": reachable methods");
            all.pointsTo().forEach((var, objs) -> {
                Set<String> singleObjs = single.pointsTo().get(var);
                assertTrue(singleObjs != null && singleObjs.containsAll(objs),
                        where + ": " + var + " " + objs + " vs " + singleObjs);
            });
        }
        // so the use-site cut below is that option's own in the combined run
        assertTrue(run(GETTER_ALL, IDENTITY).reached().contains(WRONG),
                "getter all+identity: " + WRONG);
        assertEquals(Set.of("TriA"), all.result("apply", 0));
        assertEquals(Set.of("TriB"), all.result("apply", 1));
        assertFalse(all.reached().contains(WRONG), WRONG);
        assertTrue(all.reached().contains(SUPPLIER), SUPPLIER);
        assertEquals(List.of(0), all.contextLengths().get(BOX_GET), BOX_GET);
        assertEquals(List.of(1), exact.contextLengths().get(REFL_GET), "exact: " + REFL_GET);
        assertEquals(List.of(0), all.contextLengths().get(REFL_GET), "all: " + REFL_GET);
    }

    /**
     * @param results per "callee name#occurrence" in main (invokedynamic
     *                left out) the type names of the objects of the call's
     *                result
     * @param contextLengths per reachable method the sorted context lengths
     *                       of its CS methods
     */
    private record Snapshot(List<String> options, Set<String> edges, Set<String> reached,
                            Map<String, Set<String>> pointsTo,
                            Map<String, Set<String>> results,
                            Map<String, List<Integer>> contextLengths) {

        Set<String> result(String callee, int occurrence) {
            return Objects.requireNonNull(results.get(callee + "#" + occurrence),
                    callee + "#" + occurrence);
        }
    }

    private static Snapshot run(String... options) {
        List<String> opts = new ArrayList<>(List.of("cs:1-obj",
                "plugins:[" + TriJoinPlugin.class.getName() + "]"));
        opts.addAll(List.of(options));
        Tests.testPTA(false, DIR, MAIN, opts.toArray(String[]::new));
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
            pointsTo.put(var.getMethod() + "/" + var.getName(),
                    pta.getPointsToSet(var).stream().map(Obj::toString)
                            .collect(Collectors.toCollection(Sets::newSet)));
        }
        Map<String, Set<String>> results = Maps.newMap();
        Map<String, Integer> seen = Maps.newMap();
        JMethod main = Objects.requireNonNull(
                World.get().getClassHierarchy().getMethod(MAIN_SIG), MAIN_SIG);
        for (Stmt stmt : main.getIR()) {
            if (stmt instanceof Invoke invoke && invoke.getResult() != null
                    && !(invoke.getInvokeExp() instanceof InvokeDynamic)) {
                String name = invoke.getMethodRef().getName();
                int n = seen.merge(name, 1, Integer::sum) - 1;
                results.put(name + "#" + n, pta.getPointsToSet(invoke.getResult()).stream()
                        .map(o -> o.getType().getName())
                        .collect(Collectors.toCollection(Sets::newSet)));
            }
        }
        Map<String, List<Integer>> contextLengths = Maps.newMap();
        pta.getCSCallGraph().reachableMethods()
                .forEach(m -> contextLengths.computeIfAbsent(m.getMethod().toString(),
                        k -> new ArrayList<>()).add(m.getContext().getLength()));
        contextLengths.values().forEach(lengths -> lengths.sort(Integer::compare));
        return new Snapshot(List.of(options), edges, reached, pointsTo, results, contextLengths);
    }
}
