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
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.heap.Obj;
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
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Options {@code lambda-creation-contexts}, {@code cast-operand-filter},
 * {@code getter-inlining} {@code all-lambda} and
 * {@code identity-call-passthrough} {@code lambda} in one analysis (px/s118
 * mg5, jar cb7) on the fixture {@code LcxMain}. Expectations written before
 * the first run: the context-insensitive call edges, variable and instance
 * field points-to sets of the combined run are a subset of each single
 * option's run; its reachable methods are those of the run with only the
 * getter option (every result the options narrow drives a call whose callee
 * another call reaches as well); under {@code 1-obj} each option still acts
 * in the combined run, and in its single run. The same with the value
 * {@code all-static} of {@code lambda-creation-contexts} (px/s118 mg6, jar
 * cb8), which also gives the static body of the identity lambda, whose
 * parameter is free, its creation context.
 */
class LambdaCutsInteractionTest {

    private static final String DIR = "lambdacuts";

    private static final String MAIN = "LcxMain";

    private static final String MAIN_SIG = "<LcxMain: void main(java.lang.String[])>";

    private static final String BOX_GET = "<LcxBox: java.lang.Object get()>";

    private static final String CREATION = "lambda-creation-contexts:true";

    private static final String CREATION_ALL_STATIC = "lambda-creation-contexts:all-static";

    /**
     * Prefixes (class.name) of the static bodies of the creation lambda of
     * {@code LcxHolder#make} (captured parameters only) and of the identity
     * lambda of {@code LcxMain#main} (a free parameter).
     */
    private static final String HOLDER_BODY = "LcxHolder.lambda$make$";

    private static final String IDENTITY_BODY = "LcxMain.lambda$main$";

    private static final String CAST = "cast-operand-filter:true";

    private static final String GETTER = "getter-inlining:all-lambda";

    private static final String IDENTITY =
            "identity-call-passthrough:lambda;pfg-transfer-union:true";

    /**
     * The lambda options of the full runs (s118 trial29/trial30), as in
     * {@code GetterLambdaInliningTest}.
     */
    private static final String TRIAL_LAMBDA = "call-hubs:true;lambda-deterministic-order:true;"
            + "lambda-new-heap-context:selector;lambda-own-args-direct:true;"
            + "lambda-shared-captured-passes:true;lambda-shared-edges:true;"
            + "lambda-shared-receiver-groups:true;lambda-shared-slot-ranges:true;"
            + "lambda-site-sources:true;lambda-skip-repeated-call:true";

    @ParameterizedTest
    @MethodSource("configsAndCreationValues")
    void combinedFactsAreASubsetOfEachSingleOption(String config, String creation) {
        Snapshot combined = run(config, creation, CAST, GETTER, IDENTITY);
        Snapshot getterOnly = run(config, GETTER);
        for (Snapshot single : List.of(run(config, creation), run(config, CAST), getterOnly,
                run(config, IDENTITY))) {
            String where = config + " " + single.options();
            assertTrue(single.edges().containsAll(combined.edges()), where + ": call edges");
            assertSubsets(combined.varPointsTo(), single.varPointsTo(), where + ": variables");
            assertSubsets(combined.fieldPointsTo(), single.fieldPointsTo(),
                    where + ": instance fields");
        }
        assertEquals(getterOnly.reached(), combined.reached(), config + ": reachable methods");
    }

    static Stream<Arguments> configsAndCreationValues() {
        return Stream.of("cs:1-obj", "cs:1-obj;" + TRIAL_LAMBDA)
                .flatMap(config -> Stream.of(CREATION, CREATION_ALL_STATIC)
                        .map(creation -> Arguments.of(config, creation)));
    }

    @Test
    void eachOptionStillActs() {
        String config = "cs:1-obj";
        Snapshot off = run(config);
        assertEquals(Set.of("LcxA"), off.probe("atR1"), "off: atR1");
        assertEquals(Set.of("LcxB"), off.probe("atR2"), "off: atR2");
        assertEquals(Set.of("LcxA", "LcxB"), off.probe("atI1"), "off: atI1");
        assertEquals(Set.of("LcxA", "LcxB"), off.probe("atI2"), "off: atI2");
        assertEquals(Set.of("LcxA", "LcxB"), off.probe("atA"), "off: atA");
        assertEquals(Set.of("LcxA", "LcxB"), off.probe("atB"), "off: atB");
        assertEquals(Set.of("LcxA", "LcxN"), off.mixed(), "off: m");
        assertFalse(off.contextLengths().get(BOX_GET).contains(0), "off: " + BOX_GET);
        // each option alone
        assertEquals(List.of(0), run(config, GETTER).contextLengths().get(BOX_GET),
                "getter: " + BOX_GET);
        assertEquals(Set.of("LcxA"), run(config, IDENTITY).probe("atI1"), "identity: atI1");
        Snapshot creation = run(config, CREATION);
        assertEquals(Set.of("LcxA"), creation.probe("atA"), "creation: atA");
        assertEquals(Set.of(HOLDER_BODY), creation.creationBodies(), "creation: bodies");
        Snapshot allStatic = run(config, CREATION_ALL_STATIC);
        assertEquals(Set.of("LcxA"), allStatic.probe("atA"), "all-static: atA");
        assertEquals(Set.of(HOLDER_BODY, IDENTITY_BODY), allStatic.creationBodies(),
                "all-static: bodies");
        assertEquals(Set.of("LcxA"), run(config, CAST).mixed(), "cast: m");
        // all four, with each creation value
        assertCombinedActs(run(config, CREATION, CAST, GETTER, IDENTITY),
                Set.of(HOLDER_BODY), "combined");
        assertCombinedActs(run(config, CREATION_ALL_STATIC, CAST, GETTER, IDENTITY),
                Set.of(HOLDER_BODY, IDENTITY_BODY), "combined all-static");
    }

    private static void assertCombinedActs(Snapshot combined, Set<String> creationBodies,
                                           String label) {
        assertEquals(Set.of("LcxA"), combined.probe("atR1"), label + ": atR1");
        assertEquals(Set.of("LcxB"), combined.probe("atR2"), label + ": atR2");
        assertEquals(Set.of("LcxA"), combined.probe("atI1"), label + ": atI1");
        assertEquals(Set.of("LcxB"), combined.probe("atI2"), label + ": atI2");
        assertEquals(Set.of("LcxA"), combined.probe("atA"), label + ": atA");
        assertEquals(Set.of("LcxB"), combined.probe("atB"), label + ": atB");
        assertEquals(Set.of("LcxA"), combined.mixed(), label + ": m");
        assertEquals(List.of(0), combined.contextLengths().get(BOX_GET),
                label + ": " + BOX_GET);
        assertEquals(creationBodies, combined.creationBodies(), label + ": bodies");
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

    /**
     * @param probes per probe method {@code at...} of {@code LcxMain} the type
     *               names of the objects of its parameter
     * @param mixed  the type names of the objects of the cast operand
     *               {@code m}, the result of {@code mixed}
     * @param creationBodies the prefixes {@link #HOLDER_BODY} and
     *               {@link #IDENTITY_BODY} of the lambda bodies reached
     *               under a creation context
     */
    private record Snapshot(List<String> options, Set<String> edges, Set<String> reached,
                            Map<String, Set<String>> varPointsTo,
                            Map<String, Set<String>> fieldPointsTo,
                            Map<String, List<Integer>> contextLengths,
                            Map<String, Set<String>> probes, Set<String> mixed,
                            Set<String> creationBodies) {

        Set<String> probe(String name) {
            return Objects.requireNonNull(probes.get(name), name);
        }
    }

    private static Snapshot run(String config, String... options) {
        List<String> opts = new ArrayList<>(Arrays.asList(config.split(";")));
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
        Map<String, Set<String>> probes = Maps.newMap();
        for (String probe : List.of("atR1", "atR2", "atI1", "atI2", "atA", "atB")) {
            JMethod method = method("<LcxMain: void " + probe + "(java.lang.Object)>");
            probes.put(probe, types(pta.getPointsToSet(method.getIR().getParam(0))));
        }
        Var m = method(MAIN_SIG).getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("mixed"))
                .map(Invoke::getResult)
                .filter(Objects::nonNull)
                .findFirst()
                .orElseThrow(() -> new AssertionError("no call of mixed"));
        Set<String> creationBodies = pta.getCSCallGraph().reachableMethods()
                .filter(csMethod -> LambdaCreation.isContext(csMethod.getContext()))
                .map(csMethod -> csMethod.getMethod().getDeclaringClass().getName() + "."
                        + csMethod.getMethod().getName())
                .flatMap(name -> Stream.of(HOLDER_BODY, IDENTITY_BODY).filter(name::startsWith))
                .collect(Collectors.toCollection(Sets::newSet));
        return new Snapshot(List.of(options), edges, reached, varPointsTo, fieldPointsTo,
                contextLengths, probes, types(pta.getPointsToSet(m)), creationBodies);
    }

    private static JMethod method(String signature) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getMethod(signature),
                signature);
    }

    private static Set<String> texts(Set<Obj> objs) {
        return objs.stream().map(Obj::toString).collect(Collectors.toCollection(Sets::newSet));
    }

    private static Set<String> types(Set<Obj> objs) {
        return objs.stream().map(o -> o.getType().getName())
                .collect(Collectors.toCollection(Sets::newSet));
    }
}
