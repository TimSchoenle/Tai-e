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
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelector;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelectorFactory;
import pascal.taie.analysis.pta.core.heap.ConstantObj;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.NewObj;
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
 * Option {@code getter-inlining} (s118 N2): a call of a trivial instance
 * field getter whose callee context the selector reports exact reads the
 * field at the call site, and the getter runs once in the empty context.
 * The context-insensitive results (call edges, reachable methods, points-to
 * sets of every variable, the getters' too, and of every instance field) are
 * those of the run without the option, and so are the points-to sets of the
 * CS variables outside the getters; the getters' CS methods collapse to the
 * empty context; a getter under call-site or empty contexts, a getter a
 * plugin ignores and a getter under a heap limit that cuts the receiver keep
 * their contexts; dispatch passes only the receivers each getter is resolved
 * for. Mode {@code all} inlines for every receiver whatever the selector
 * reports: the context-insensitive results can only shrink.
 */
class GetterInliningTest {

    private static final String DIR = "getterinline";

    private static final String MAIN = "GinMain";

    private static final String ON = "getter-inlining:true";

    private static final String OFF = "getter-inlining:false";

    private static final String EXACT = "getter-inlining:exact";

    private static final String ALL = "getter-inlining:all";

    private static final String PLUGIN = "plugins:[" + GetterFixturePlugin.class.getName() + "]";

    private static final String BOX_GET = "<Box: java.lang.Object get()>";

    private static final String BASE_VAL = "<Base: java.lang.Object val()>";

    private static final String SUB1_VAL = "<Sub1: java.lang.Object val()>";

    private static final String CELL_GET = "<Cell: java.lang.Object get()>";

    private static final String PLAIN_GET = "<Plain: java.lang.Object get()>";

    private static final String ENT_GET = "<Ent: GinA get()>";

    private static final String REFL_GET = "<Refl: java.lang.Object get()>";

    private static final String MAIN_METHOD = "<GinMain: void main(java.lang.String[])>";

    /** The trivial getters of the fixture, whose CS variables the option changes. */
    private static final Set<String> GETTERS = Set.of(BOX_GET, "<Box: java.lang.Object peek()>",
            BASE_VAL, SUB1_VAL, CELL_GET, PLAIN_GET, ENT_GET, REFL_GET,
            GetterFixturePlugin.IGNORED);

    @ParameterizedTest
    @ValueSource(strings = {"cs:1-obj", "cs:2-obj", "cs:1-call", "cs:1-scopeLike",
            "cs:1-scopeLike;call-hubs:true", "cs:1-obj;call-batching:per-object", "cs:ci"})
    void contextInsensitiveFactsAreTheSame(String config) {
        Snapshot off = run(config, OFF);
        Snapshot on = run(config, ON);
        assertEquals(off.edges(), on.edges(), config + ": call edges");
        assertEquals(off.reached(), on.reached(), config + ": reachable methods");
        assertEquals(off.varPointsTo(), on.varPointsTo(), config + ": variables");
        assertEquals(off.fieldPointsTo(), on.fieldPointsTo(), config + ": instance fields");
        assertEquals(off.csVarPointsTo(), on.csVarPointsTo(),
                config + ": CS variables outside the getters");
        assertTrue(on.reached().contains("<GinD: void run()>"), config);
    }

    /**
     * Call-site contexts are not exact (1-call cuts the caller context of
     * {@code Use#read}, so the call's result there would lose the other
     * caller's receiver, and the difference flows back into main): nothing
     * is inlined.
     */
    @Test
    void callSiteContextsKeepTheirContexts() {
        Snapshot on = run("cs:1-call", ON);
        for (String getter : List.of(BOX_GET, BASE_VAL, SUB1_VAL)) {
            assertFalse(on.contextLengths().get(getter).contains(0),
                    "1-call on: " + getter + " " + on.contextLengths().get(getter));
        }
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:1-obj", "cs:2-obj", "cs:1-scopeLike"})
    void gettersCollapseToTheEmptyContext(String config) {
        Snapshot off = run(config, OFF);
        Snapshot on = run(config, ON);
        for (String getter : List.of(BOX_GET, BASE_VAL, SUB1_VAL, ENT_GET)) {
            assertEquals(List.of(0), on.contextLengths().get(getter), config + " on: " + getter);
            List<Integer> offLengths = off.contextLengths().get(getter);
            assertFalse(offLengths.contains(0), config + " off: " + getter + " " + offLengths);
        }
        assertTrue(off.contextLengths().get(BOX_GET).size() >= 2, config + " off: " + BOX_GET);
        assertTrue(off.contextLengths().get(ENT_GET).size() >= 2, config + " off: " + ENT_GET);
    }

    @Test
    void callSiteAndEmptyContextsStay() {
        Snapshot off = run("cs:1-scopeLike", OFF);
        Snapshot on = run("cs:1-scopeLike", ON);
        assertEquals(List.of(1, 1), off.contextLengths().get(CELL_GET), "off: " + CELL_GET);
        assertEquals(List.of(1, 1), on.contextLengths().get(CELL_GET), "on: " + CELL_GET);
        // outside the scopes: the empty context merges both receivers, with
        // and without the option
        assertEquals(List.of(0), off.contextLengths().get(PLAIN_GET), "off: " + PLAIN_GET);
        assertEquals(List.of(0), on.contextLengths().get(PLAIN_GET), "on: " + PLAIN_GET);
        assertEquals(Set.of("GinC", "GinD"), on.fromPlainTypes(), "on: p1.get()");
        assertEquals(off.fromPlainTypes(), on.fromPlainTypes(), "p1.get()");
    }

    @Test
    void aGetterAPluginIgnoresIsNotInlined() {
        Snapshot on = run("cs:1-obj", ON);
        assertEquals(List.of(1), on.contextLengths().get(GetterFixturePlugin.IGNORED),
                "on: " + GetterFixturePlugin.IGNORED);
        assertEquals(Set.of(), on.fromIgnoredTypes(), "on: ignored.get()");
    }

    @Test
    void aHeapLimitThatCutsTheReceiverKeepsTheContexts() {
        Snapshot on = run("cs:1-obj-1h", ON);
        assertFalse(on.contextLengths().get(BOX_GET).contains(0),
                "on: " + BOX_GET + " " + on.contextLengths().get(BOX_GET));
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:1-obj", "cs:1-scopeLike"})
    void dispatchPassesOnlyTheResolvedReceivers(String config) {
        for (String option : List.of(OFF, ON)) {
            Snapshot snapshot = run(config, option);
            assertEquals(Set.of("GinA", "GinC", "GinD"), snapshot.dispatchedTypes(),
                    config + " " + option + ": k.val()");
            assertEquals(Set.of("Base", "Sub2"), snapshot.baseValThisTypes(),
                    config + " " + option + ": this of Base#val");
        }
    }

    /**
     * The selectors' answers on an allocation-site, an entry and a constant
     * receiver: object contexts with a heap limit below the method limit only,
     * through a selective selector only for its context-sensitive methods.
     */
    @Test
    void selectorsReportOnlyObjectContextsThatHoldTheWholeReceiver() {
        run("cs:1-obj", OFF);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JMethod getter = method(BOX_GET);
        CSObj box = pta.getCSObjects().stream()
                .filter(o -> o.getObject() instanceof NewObj
                        && o.getObject().getType().getName().equals("Box"))
                .findFirst().orElseThrow();
        CSObj entry = pta.getCSObjects().stream()
                .filter(o -> o.getObject() instanceof MockObj mock
                        && mock.getDescriptor().equals(Descriptor.ENTRY_DESC))
                .findFirst().orElseThrow();
        CSObj constant = pta.getCSObjects().stream()
                .filter(o -> o.getObject() instanceof ConstantObj)
                .findFirst().orElseThrow();
        CSCallSite site = pta.getCSCallGraph().edges().findFirst().orElseThrow().getCallSite();
        for (String cs : List.of("1-obj", "2-obj", "2-obj-1h")) {
            ContextSelector selector = ContextSelectorFactory.makePlainSelector(cs);
            assertTrue(selector.isInstanceContextReceiverExact(site, box, getter), cs);
            assertTrue(selector.isInstanceContextReceiverExact(site, entry, getter),
                    cs + " entry object");
            assertFalse(selector.isInstanceContextReceiverExact(site, constant, getter),
                    cs + " constant object");
        }
        for (String cs : List.of("ci", "1-obj-1h", "1-call", "2-call", "1-type")) {
            assertFalse(ContextSelectorFactory.makePlainSelector(cs)
                    .isInstanceContextReceiverExact(site, box, getter), cs);
        }
        assertTrue(ContextSelectorFactory.makeSelectiveSelector("1-obj", m -> true, o -> true)
                .isInstanceContextReceiverExact(site, box, getter), "selective, CS method");
        assertFalse(ContextSelectorFactory.makeSelectiveSelector("1-obj", m -> false, o -> true)
                .isInstanceContextReceiverExact(site, box, getter), "selective, CI method");
    }

    @ParameterizedTest
    @ValueSource(strings = {"trivial-getters:true", "advanced:zipper"})
    void refusedWithReadersOfTheGettersFlows(String option) {
        for (String mode : List.of(ON, ALL)) {
            assertConfigException("getter-inlining is refused with", "cs:1-obj", mode, option);
        }
    }

    /**
     * Mode {@code all} reads the field at the call site for every receiver
     * the call dispatches to the getter: the result for receiver {@code o}
     * is {@code o.f}, so the site's union over its receivers holds every
     * real result and is a subset of the merged return of the getter's
     * contexts. Every context-insensitive points-to set and call edge is
     * one of off and of {@code exact}; every getter result of the fixture
     * also reaches its callees through another call, so the reachable
     * methods stay.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:1-obj", "cs:1-call", "cs:1-scopeLike", "cs:ci",
            "cs:1-scopeLike;call-hubs:true", "cs:1-obj;call-batching:per-object"})
    void allOnlyRemovesContextInsensitiveFacts(String config) {
        Snapshot off = run(config, OFF);
        Snapshot exact = run(config, EXACT);
        Snapshot all = run(config, ALL);
        for (Snapshot larger : List.of(off, exact)) {
            assertEquals(larger.reached(), all.reached(), config + ": reachable methods");
            assertTrue(larger.edges().containsAll(all.edges()), config + ": call edges");
            assertSubsets(all.varPointsTo(), larger.varPointsTo(), config + ": variables");
            assertSubsets(all.fieldPointsTo(), larger.fieldPointsTo(),
                    config + ": instance fields");
        }
    }

    /**
     * Under 1-obj every getter receiver of the fixture that {@code exact}
     * leaves out (the mock object of {@code Refl}) is the only receiver of
     * its call, so {@code all} has the context-insensitive facts of
     * {@code exact}.
     */
    @Test
    void allHasTheFactsOfExactWhereNoGetterMergesReceivers() {
        Snapshot exact = run("cs:1-obj", EXACT);
        Snapshot all = run("cs:1-obj", ALL);
        assertEquals(exact.edges(), all.edges(), "call edges");
        assertEquals(exact.varPointsTo(), all.varPointsTo(), "variables");
        assertEquals(exact.fieldPointsTo(), all.fieldPointsTo(), "instance fields");
    }

    /**
     * 1-call merges the receivers of {@code b.get()} in {@code Use#read}
     * from both callers in the getter's call-site context: off and
     * {@code exact} pass both fields into each caller, {@code all} only the
     * field of the caller's own receiver, and the {@code run()} call on the
     * first result loses its edge to {@code GinB#run}.
     */
    @Test
    void allIsStrictlySmallerUnderCallSiteContexts() {
        Snapshot off = run("cs:1-call", OFF);
        Snapshot exact = run("cs:1-call", EXACT);
        Snapshot all = run("cs:1-call", ALL);
        assertEquals(Set.of("GinA", "GinB"), off.fromReadTypes(), "off: u1.read(b1)");
        assertEquals(Set.of("GinA", "GinB"), exact.fromReadTypes(), "exact: u1.read(b1)");
        assertEquals(Set.of("GinA"), all.fromReadTypes(), "all: u1.read(b1)");
        assertTrue(exact.edges().size() > all.edges().size(), "all: fewer call edges");
        assertEquals(List.of(0), all.contextLengths().get(BOX_GET), "all: " + BOX_GET);
    }

    /**
     * Outside the scopes of 1-scopeLike the getter runs in the empty context
     * and merges both receivers: {@code all} reads the field of the call's
     * own receiver. That field holds both values too: {@code Plain.<init>}
     * also runs in the empty context under 1-scopeLike, so {@code p1.v}
     * itself holds GinC and GinD, and the read gives both (coordinator
     * ruling s118 on cx13: the earlier expectation {GinC} was wrong).
     */
    @Test
    void allReadsTheOwnReceiverUnderTheEmptyContext() {
        Snapshot exact = run("cs:1-scopeLike", EXACT);
        Snapshot all = run("cs:1-scopeLike", ALL);
        assertEquals(Set.of("GinC", "GinD"), exact.fromPlainTypes(), "exact: p1.get()");
        assertEquals(Set.of("GinC", "GinD"), all.fromPlainTypes(), "all: p1.get()");
    }

    /**
     * A reflectively allocated receiver is a mock object whose heap context
     * is its creator's context, not one the selector gives: {@code exact}
     * keeps the getter's object context, {@code all} inlines it.
     */
    @Test
    void aMockReceiverIsInlinedOnlyWithAll() {
        Snapshot exact = run("cs:1-obj", EXACT);
        Snapshot all = run("cs:1-obj", ALL);
        assertEquals(List.of(1), exact.contextLengths().get(REFL_GET), "exact: " + REFL_GET);
        assertEquals(List.of(0), all.contextLengths().get(REFL_GET), "all: " + REFL_GET);
        assertEquals(Set.of("GinB"), exact.fromReflTypes(), "exact: refl.get()");
        assertEquals(Set.of("GinB"), all.fromReflTypes(), "all: refl.get()");
    }

    /**
     * The getter's plugin-ignored guard holds in mode {@code all} too.
     */
    @Test
    void allLeavesAGetterAPluginIgnores() {
        Snapshot all = run("cs:1-obj", ALL);
        assertEquals(List.of(1), all.contextLengths().get(GetterFixturePlugin.IGNORED),
                "all: " + GetterFixturePlugin.IGNORED);
    }

    /**
     * {@code true} is the compatibility spelling of {@code exact}.
     */
    @Test
    void trueIsExact() {
        assertEquals(run("cs:1-obj", ON), run("cs:1-obj", EXACT));
    }

    @Test
    void anUnknownModeIsRefused() {
        assertConfigException("getter-inlining must be", "cs:1-obj", "getter-inlining:some");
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
                            Map<String, Set<String>> csVarPointsTo,
                            Map<String, List<Integer>> contextLengths,
                            Set<String> dispatchedTypes, Set<String> baseValThisTypes,
                            Set<String> fromPlainTypes, Set<String> fromIgnoredTypes,
                            Set<String> fromReadTypes, Set<String> fromReflTypes) {
    }

    private static Snapshot run(String config, String option) {
        List<String> options = new ArrayList<>(Arrays.asList(config.split(";")));
        options.add(option);
        options.add(PLUGIN);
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
        Map<String, Set<String>> csVarPointsTo = Maps.newMap();
        for (CSVar csVar : pta.getCSVars()) {
            if (!GETTERS.contains(csVar.getVar().getMethod().getSignature())) {
                csVarPointsTo.put(csVar.toString(), csVar.getObjects().stream()
                        .map(CSObj::toString).collect(Collectors.toSet()));
            }
        }
        Map<String, List<Integer>> contextLengths = Maps.newMap();
        pta.getCSCallGraph().reachableMethods()
                .forEach(m -> contextLengths.computeIfAbsent(m.getMethod().toString(),
                        k -> new ArrayList<>()).add(m.getContext().getLength()));
        contextLengths.values().forEach(lengths -> lengths.sort(Integer::compare));
        JMethod main = method(MAIN_METHOD);
        return new Snapshot(edges, reached, varPointsTo, fieldPointsTo, csVarPointsTo,
                contextLengths,
                types(pta.getPointsToSet(resultOf(main, "Base", "val"))),
                types(pta.getPointsToSet(method(BASE_VAL).getIR().getThis())),
                types(pta.getPointsToSet(resultOf(main, "Plain", "get"))),
                types(pta.getPointsToSet(resultOf(main, "Ignored", "get"))),
                types(pta.getPointsToSet(resultOf(main, "Use", "read"))),
                types(pta.getPointsToSet(resultOf(main, "Refl", "get"))));
    }

    /**
     * @return the result variable of the first call in {@code method} of
     * the method named {@code name} declared by class {@code owner}
     */
    private static Var resultOf(JMethod method, String owner, String name) {
        return method.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getDeclaringClass().getName().equals(owner)
                        && i.getMethodRef().getName().equals(name))
                .map(Invoke::getResult)
                .filter(Objects::nonNull)
                .findFirst()
                .orElseThrow(() -> new AssertionError("no call of " + owner + "#" + name));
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
