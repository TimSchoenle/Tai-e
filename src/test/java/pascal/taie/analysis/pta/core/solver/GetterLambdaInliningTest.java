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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code getter-inlining} value {@code all-lambda} (px/s118 cx15):
 * mode {@code all}, and a lambda call edge into a trivial instance field
 * getter (a method reference to it) puts the getter in the empty context and
 * passes {@code o.f} of each receiver {@code o} of the edge to the call's
 * result instead of the getter's return. Under object contexts, which give
 * each receiver its own getter context, the context-insensitive results are
 * those of {@code all}; under call-site contexts, which merge the receivers
 * of two callers in the getter's context, the call reads only its own
 * receivers' fields; dispatch passes each getter only the receivers
 * resolved to it, an override that is no getter keeps its contexts and
 * return.
 */
class GetterLambdaInliningTest {

    private static final String DIR = "getterlambda";

    private static final String MAIN = "GlaMain";

    private static final String OFF = "getter-inlining:false";

    private static final String ALL = "getter-inlining:all";

    private static final String ALL_LAMBDA = "getter-inlining:all-lambda";

    private static final String VERIFY = "spd.lambda.verify";

    /**
     * The lambda options of the full runs (s118 trial29/trial30).
     */
    private static final String TRIAL_LAMBDA = "call-hubs:true;lambda-deterministic-order:true;"
            + "lambda-new-heap-context:selector;lambda-own-args-direct:true;"
            + "lambda-shared-captured-passes:true;lambda-shared-edges:true;"
            + "lambda-shared-receiver-groups:true;lambda-shared-slot-ranges:true;"
            + "lambda-site-sources:true;lambda-skip-repeated-call:true";

    private static final String BOX_GET = "<GlaBox: java.lang.Object get()>";

    private static final String BASE_VAL = "<GlaBase: java.lang.Object val()>";

    private static final String SUB_VAL = "<GlaSub: java.lang.Object val()>";

    private static final String OTHER_VAL = "<GlaOther: java.lang.Object val()>";

    private static final String MAIN_METHOD = "<GlaMain: void main(java.lang.String[])>";

    @AfterEach
    void clearVerify() {
        System.clearProperty(VERIFY);
    }

    /**
     * Object contexts give each receiver its own getter context, so the
     * getter's return holds the field of that receiver only: the per-receiver
     * loads give the same context-insensitive facts.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:1-obj", "cs:2-obj", "cs:1-obj;lambda-shared-edges:true",
            "cs:1-obj;" + TRIAL_LAMBDA})
    void objectContextsKeepTheFactsOfAll(String config) {
        Snapshot all = run(config, ALL);
        Snapshot allLambda = run(config, ALL_LAMBDA);
        assertEquals(all.edges(), allLambda.edges(), config + ": call edges");
        assertEquals(all.reached(), allLambda.reached(), config + ": reachable methods");
        assertEquals(all.varPointsTo(), allLambda.varPointsTo(), config + ": variables");
        assertEquals(all.fieldPointsTo(), allLambda.fieldPointsTo(),
                config + ": instance fields");
    }

    /**
     * Every context-insensitive points-to set and call edge of
     * {@code all-lambda} is one of {@code all} and of off; every narrowed
     * result of the fixture also reaches its callee through another call, so
     * the reachable methods stay.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:1-obj", "cs:1-call", "cs:ci", "cs:1-scopeLike",
            "cs:1-scopeLike;call-hubs:true", "cs:1-call;lambda-shared-edges:true",
            "cs:1-call;" + TRIAL_LAMBDA, "cs:1-scopeLike;" + TRIAL_LAMBDA})
    void allLambdaOnlyRemovesContextInsensitiveFacts(String config) {
        Snapshot off = run(config, OFF);
        Snapshot all = run(config, ALL);
        Snapshot allLambda = run(config, ALL_LAMBDA);
        for (Snapshot larger : List.of(off, all)) {
            assertEquals(larger.reached(), allLambda.reached(), config + ": reachable methods");
            assertTrue(larger.edges().containsAll(allLambda.edges()), config + ": call edges");
            assertSubsets(allLambda.varPointsTo(), larger.varPointsTo(),
                    config + ": variables");
            assertSubsets(allLambda.fieldPointsTo(), larger.fieldPointsTo(),
                    config + ": instance fields");
        }
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:1-obj", "cs:1-obj;" + TRIAL_LAMBDA})
    void lambdaCalledGettersCollapseToTheEmptyContext(String config) {
        Snapshot all = run(config, ALL);
        Snapshot allLambda = run(config, ALL_LAMBDA);
        for (String getter : List.of(BOX_GET, BASE_VAL, OTHER_VAL)) {
            assertEquals(List.of(0), allLambda.contextLengths().get(getter),
                    config + " all-lambda: " + getter);
            List<Integer> allLengths = all.contextLengths().get(getter);
            assertFalse(allLengths.contains(0), config + " all: " + getter + " " + allLengths);
        }
        assertFalse(allLambda.contextLengths().get(SUB_VAL).contains(0),
                config + " all-lambda: " + SUB_VAL + " " + allLambda.contextLengths().get(SUB_VAL));
    }

    /**
     * 1-call merges the receivers of the getter called in
     * {@code GlaUse#read} and {@code GlaUse#supply} from both callers in the
     * getter's call-site context: {@code all} passes both fields to each
     * caller, {@code all-lambda} the field of the caller's own receiver, for
     * the unbound and the bound reference, also when the edges hold only
     * their shape.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:1-call", "cs:1-call;lambda-shared-edges:true"})
    void callSiteContextsReadTheOwnReceiver(String config) {
        Snapshot all = run(config, ALL);
        Snapshot allLambda = run(config, ALL_LAMBDA);
        assertEquals(Set.of("GlaA", "GlaB"), all.read1(), config + " all: r1");
        assertEquals(Set.of("GlaA", "GlaB"), all.supply1(), config + " all: q1");
        assertOwnReceivers(config, allLambda);
        assertTrue(all.edges().size() > allLambda.edges().size(),
                config + ": all-lambda has fewer call edges");
    }

    @Test
    void callSiteContextsReadTheOwnReceiverWithTheTrialOptions() {
        String config = "cs:1-call;" + TRIAL_LAMBDA;
        assertOwnReceivers(config, run(config, ALL_LAMBDA));
    }

    /**
     * Each receiver goes to the method its class dispatches: the base getter
     * reads only the base object's field, the override that is no getter
     * returns its own object, the getter of another field reads that field.
     */
    @ParameterizedTest
    @ValueSource(strings = {OFF, ALL, ALL_LAMBDA})
    void overriddenGettersGetTheirOwnReceivers(String option) {
        Snapshot obj = run("cs:1-obj", option);
        assertEquals(Set.of("GlaA", "GlaC", "GlaD"), obj.values().get(0), "1-obj " + option);
        assertEquals(Set.of("GlaBase"), obj.baseValThis(), "1-obj " + option + ": this");
        assertEquals(Set.of("GlaOther"), obj.otherValThis(), "1-obj " + option + ": this");
        Snapshot call = run("cs:1-call", option);
        assertEquals(List.of(Set.of("GlaA"), Set.of("GlaC"), Set.of("GlaD")), call.values(),
                "1-call " + option);
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:1-obj", "cs:1-call", "cs:1-call;" + TRIAL_LAMBDA})
    void aCallThroughAnotherLambdaObjectReadsItsReceiver(String config) {
        assertEquals(Set.of("GlaA"), run(config, ALL_LAMBDA).chained(), config + ": c1");
    }

    /**
     * The lambda plugin's verify mode recomputes each grouping per object and
     * finds the getter's empty context there too.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:1-obj", "cs:1-call", "cs:1-call;" + TRIAL_LAMBDA})
    void theVerifyModeAgrees(String config) {
        System.setProperty(VERIFY, "true");
        Snapshot allLambda = run(config, ALL_LAMBDA);
        assertEquals(List.of(0), allLambda.contextLengths().get(BOX_GET), config);
    }

    @Test
    void anUnknownModeNamesAllLambda() {
        assertConfigException("getter-inlining must be false, exact (or true), all or all-lambda",
                "cs:1-obj", "getter-inlining:lambda");
    }

    private static void assertOwnReceivers(String config, Snapshot allLambda) {
        assertEquals(Set.of("GlaA"), allLambda.read1(), config + " all-lambda: r1");
        assertEquals(Set.of("GlaB"), allLambda.read2(), config + " all-lambda: r2");
        assertEquals(Set.of("GlaA"), allLambda.supply1(), config + " all-lambda: q1");
        assertEquals(Set.of("GlaB"), allLambda.supply2(), config + " all-lambda: q2");
        assertEquals(List.of(0), allLambda.contextLengths().get(BOX_GET),
                config + " all-lambda: " + BOX_GET);
    }

    private static void assertConfigException(String prefix, String... options) {
        Throwable thrown = assertThrows(Throwable.class,
                () -> Tests.testPTA(false, DIR, MAIN, options));
        assertTrue(Stream.iterate(thrown, t -> t != null, Throwable::getCause)
                        .anyMatch(t -> t instanceof ConfigException
                                && t.getMessage().startsWith(prefix)),
                thrown::toString);
    }

    /**
     * Asserts that every key of {@code smaller} is a key of {@code larger}
     * whose set holds the set of {@code smaller}.
     */
    private static void assertSubsets(Map<String, Set<String>> smaller,
                                      Map<String, Set<String>> larger, String label) {
        smaller.forEach((key, set) -> {
            Set<String> outer = larger.get(key);
            assertTrue(outer != null && outer.containsAll(set),
                    label + ": " + key + " " + set + " not within " + outer);
        });
    }

    private record Snapshot(Set<String> edges, Set<String> reached,
                            Map<String, Set<String>> varPointsTo,
                            Map<String, Set<String>> fieldPointsTo,
                            Map<String, List<Integer>> contextLengths,
                            Set<String> read1, Set<String> read2,
                            Set<String> supply1, Set<String> supply2,
                            List<Set<String>> values, Set<String> chained,
                            Set<String> baseValThis, Set<String> otherValThis) {
    }

    private static Snapshot run(String config, String option) {
        List<String> options = new ArrayList<>(Arrays.asList(config.split(";")));
        options.add(option);
        Tests.testPTA(false, DIR, MAIN, options.toArray(String[]::new));
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        CallGraph<Invoke, JMethod> callGraph = pta.getCallGraph();
        Set<String> edges = callGraph.edges()
                .map(e -> e.getKind() + " " + e.getCallSite().getContainer()
                        + "[" + e.getCallSite().getIndex() + "] -> " + e.getCallee())
                .collect(Collectors.toSet());
        Set<String> reached = callGraph.reachableMethods()
                .map(JMethod::toString)
                .collect(Collectors.toSet());
        Map<String, Set<String>> varPointsTo = Maps.newMap();
        for (Var var : pta.getVars()) {
            varPointsTo.put(var.getMethod() + "/" + var.getName(), texts(pta.getPointsToSet(var)));
        }
        Map<String, Set<String>> fieldPointsTo = Maps.newMap();
        for (InstanceField field : pta.getInstanceFields()) {
            fieldPointsTo.computeIfAbsent(field.getBase().getObject() + "." + field.getField(),
                    k -> Sets.newSet()).addAll(texts(field.getObjects().stream()
                    .map(CSObj::getObject).collect(Collectors.toSet())));
        }
        Map<String, List<Integer>> contextLengths = Maps.newMap();
        pta.getCSCallGraph().reachableMethods()
                .forEach(m -> contextLengths.computeIfAbsent(m.getMethod().toString(),
                        k -> new ArrayList<>()).add(m.getContext().getLength()));
        contextLengths.values().forEach(lengths -> lengths.sort(Integer::compare));
        JMethod main = method(MAIN_METHOD);
        List<Set<String>> values = new ArrayList<>();
        for (int i = 0; i < 3; ++i) {
            values.add(types(pta.getPointsToSet(resultOf(main, "GlaUse", "value", i))));
        }
        return new Snapshot(edges, reached, varPointsTo, fieldPointsTo, contextLengths,
                types(pta.getPointsToSet(resultOf(main, "GlaUse", "read", 0))),
                types(pta.getPointsToSet(resultOf(main, "GlaUse", "read", 1))),
                types(pta.getPointsToSet(resultOf(main, "GlaUse", "supply", 0))),
                types(pta.getPointsToSet(resultOf(main, "GlaUse", "supply", 1))),
                values,
                types(pta.getPointsToSet(
                        resultOf(main, "java.util.function.Function", "apply", 0))),
                types(pta.getPointsToSet(method(BASE_VAL).getIR().getThis())),
                types(pta.getPointsToSet(method(OTHER_VAL).getIR().getThis())));
    }

    /**
     * @return the result variable of call {@code n} (from 0) in
     * {@code method} of the method named {@code name} declared by class
     * {@code owner}
     */
    private static Var resultOf(JMethod method, String owner, String name, int n) {
        return method.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getDeclaringClass().getName().equals(owner)
                        && i.getMethodRef().getName().equals(name))
                .map(Invoke::getResult)
                .filter(Objects::nonNull)
                .skip(n)
                .findFirst()
                .orElseThrow(() -> new AssertionError("no call " + n + " of " + owner + "#" + name));
    }

    private static JMethod method(String signature) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getMethod(signature),
                signature);
    }

    private static Set<String> texts(Set<Obj> objs) {
        return objs.stream().map(Obj::toString).collect(Collectors.toSet());
    }

    private static Set<String> types(Set<Obj> objs) {
        return objs.stream().map(o -> o.getType().getName())
                .collect(Collectors.toSet());
    }
}
