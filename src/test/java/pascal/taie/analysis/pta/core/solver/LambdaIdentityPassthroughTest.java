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
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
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
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code identity-call-passthrough} value {@code lambda} (px/s118
 * cx9): at a lambda call edge into an implementation method that returns its
 * parameter {@code i} unchanged, the call's result gets the value passed to
 * that parameter (an argument of the call at the caller's context, an
 * argument a method reference passes, or a captured variable under the
 * lambda object's context) instead of the method's return, which merges
 * every caller of its context. Expectations written before the first run:
 * {@code none} and {@code regular} keep the merged lambda returns;
 * {@code lambda} separates the two callers of each identity under {@code ci},
 * also with {@code lambda-shared-edges} and call hubs, except a captured
 * value, which needs the edge's own source (not with
 * {@code lambda-shared-edges}); the narrower parameter type still filters;
 * it never adds a fact and keeps every lambda call edge and reachable
 * method.
 */
public class LambdaIdentityPassthroughTest {

    private static final String DIR = "identity";

    private static final String MAIN = "LambdaIdentityCalls";

    private static final String MAIN_SIG = "<LambdaIdentityCalls: void main(java.lang.String[])>";

    private static final String OPTION = "identity-call-passthrough:";

    private static final String UNION = "pfg-transfer-union:true";

    private static final String SHARED = "lambda-shared-edges:true";

    private static final String HUBS = "call-hubs:true";

    private static final String BATCHED = "call-batching:batched";

    private static final Set<String> A = Set.of("LidA");

    private static final Set<String> B = Set.of("LidB");

    private static final Set<String> AB = Set.of("LidA", "LidB");

    /** The pairs of "apply" occurrences in main that call one identity. */
    private static final int[] IDENTITY_PAIRS = {0, 2, 4, 6, 8, 10};

    @ParameterizedTest
    @ValueSource(strings = {"none", "regular"})
    void withoutLambdaTheReturnsStayMerged(String mode) {
        Snapshot off = run("ci", mode);
        for (int k : IDENTITY_PAIRS) {
            assertEquals(AB, off.result("apply", k), mode + " apply#" + k);
            assertEquals(AB, off.result("apply", k + 1), mode + " apply#" + (k + 1));
        }
        assertEquals(Set.of("LidC"), off.result("apply", 12));
        assertEquals(A, off.result("apply", 13));
        assertEquals(A, off.result("apply", 14));
        assertEquals(AB, off.result("get", 0));
        assertEquals(AB, off.result("get", 1));
    }

    @ParameterizedTest
    @CsvSource({"false, false", "true, false", "true, true"})
    void lambdaSeparatesTheCallersOfAnIdentity(boolean shared, boolean hubs) {
        List<String> more = new ArrayList<>();
        if (shared) {
            more.add(SHARED);
        }
        if (hubs) {
            more.add(BATCHED);
            more.add(HUBS);
        }
        Snapshot on = run("ci", "lambda", more.toArray(new String[0]));
        String where = "shared=" + shared + " hubs=" + hubs;
        for (int k : IDENTITY_PAIRS) {
            assertEquals(A, on.result("apply", k), where + " apply#" + k);
            assertEquals(B, on.result("apply", k + 1), where + " apply#" + (k + 1));
        }
        assertEquals(Set.of("LidC"), on.result("apply", 12), where);
        assertEquals(A, on.result("apply", 13), where);
        // the cast of the spun class to the parameter type LidA
        assertEquals(Set.of(), on.result("apply", 14), where);
        // under ci the captured variable itself holds both
        assertEquals(AB, on.result("get", 0), where);
        assertEquals(AB, on.result("get", 1), where);
    }

    @Test
    void aCapturedValueNeedsTheEdgesOwnSource() {
        Snapshot off = run("1-call", "none");
        assertEquals(AB, off.result("get", 0));
        assertEquals(AB, off.result("get", 1));
        Snapshot on = run("1-call", "lambda");
        assertEquals(A, on.result("get", 0));
        assertEquals(B, on.result("get", 1));
        Snapshot shared = run("1-call", "lambda", SHARED);
        assertEquals(AB, shared.result("get", 0));
        assertEquals(AB, shared.result("get", 1));
    }

    @ParameterizedTest
    @CsvSource({"ci, false", "1-call, false", "1-obj, false", "2-obj, false", "2-type, false",
            "ci, true", "1-call, true", "2-obj, true"})
    void neverAddsAFactAndKeepsTheCalls(String cs, boolean shared) {
        Snapshot off = shared ? run(cs, "none", SHARED) : run(cs, "none");
        Snapshot on = shared ? run(cs, "lambda", SHARED) : run(cs, "lambda");
        String where = cs + " shared=" + shared;
        assertTrue(off.edges().containsAll(on.edges()), where + ": call edges");
        // every lambda call edge is kept
        off.edges().stream()
                .filter(e -> e.startsWith("OTHER "))
                .forEach(e -> assertTrue(on.edges().contains(e), where + ": " + e));
        assertEquals(off.reached(), on.reached(), where + ": reachable methods");
        assertEquals(off.pointsTo().keySet(), on.pointsTo().keySet(), where + ": variables");
        off.pointsTo().forEach((var, objs) ->
                assertTrue(objs.containsAll(on.pointsTo().get(var)), where + ": " + var));
    }

    @Test
    void isRefusedWithoutTheUnionOfTheFilters() {
        Throwable thrown = assertThrows(Throwable.class,
                () -> Tests.testPTA(false, DIR, MAIN, "cs:ci", OPTION + "lambda"));
        assertTrue(Stream.iterate(thrown, t -> t != null, Throwable::getCause)
                        .anyMatch(t -> t instanceof ConfigException
                                && t.getMessage().endsWith("needs pfg-transfer-union")),
                thrown::toString);
    }

    /**
     * Two identities at one call, one that takes only a map: each passes
     * the argument to the result under its own filter, and neither takes
     * the place of the other.
     */
    @ParameterizedTest
    @ValueSource(strings = {"none", "regular", "lambda"})
    void twoIdentitiesOfOneCallKeepBothFilters(String mode) {
        Tests.testPTA(false, DIR, "LambdaIdentityFilters", "cs:ci", OPTION + mode, UNION);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        for (String sink : List.of("narrow", "wide")) {
            Var given = method("<LambdaIdentityFilters: void " + sink + "(java.lang.Object)>")
                    .getIR().getParam(0);
            assertEquals(Set.of("java.util.ArrayList", "java.util.HashMap"),
                    types(pta.getPointsToSet(given)), mode + " " + sink);
        }
    }

    private static JMethod method(String signature) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getMethod(signature),
                signature);
    }

    /**
     * @param results per "callee name#occurrence" in main (invokedynamic
     *                left out) the type names of the objects of the call's
     *                result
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
        opts[1] = OPTION + mode + ";" + UNION;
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
            if (stmt instanceof Invoke invoke && invoke.getResult() != null
                    && !(invoke.getInvokeExp() instanceof InvokeDynamic)) {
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
