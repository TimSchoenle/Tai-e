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
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.language.classes.JField;

import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code pfg-plugin-flows}: no edge and no object of the finished
 * graph is without a statement, a call edge or a kept flow ({@link FlowSearch}).
 */
class FlowSearchTest {

    static final String LOADS = "getter-inlining:all-lambda;identity-call-passthrough:lambda;"
            + "copies-per-call-site:true;call-hubs:true;perf-receiver-runs:true;"
            + "share-points-to-sets:true;pfg-transfer-union:true;pfg-cycle-collapse:true;";

    static final String GETTERS = "trivial-getters:true;call-hubs:true;"
            + "identity-call-passthrough:exact;";

    static final String RECEIVERS = "pfg-transfer-union:true;"
            + "identity-call-passthrough:lambda;identity-call-receiver:true;";

    /** Leaves the bodies of the library out. */
    static final String APP = "only-app:true;";

    /** Hands the solver to the test. */
    public static class Look implements Plugin {

        static Solver solver;

        @Override
        public void setSolver(Solver solver) {
            Look.solver = solver;
        }
    }

    static Solver solve(String main, String options) {
        Main.main("-cp", "src/test/resources/pta/pluginflows", "-m", main,
                "-a", "pta=handle-invokedynamic:true;reflection-inference:string-constant;"
                        + options + "pfg-plugin-flows:true;plugins:[" + Look.class.getName() + "];");
        return Look.solver;
    }

    @ParameterizedTest
    @ValueSource(strings = {"", LOADS, APP + "cs:1-obj;", APP + "cs:1-obj;" + LOADS,
            APP + "cs:1-obj;" + GETTERS, GETTERS, RECEIVERS, APP + "cs:1-obj;" + RECEIVERS})
    void everyEdgeAndObjectHasAReason(String options) {
        assertNothingLeft(solve("SolverFlows", options));
    }

    @Test
    void theFlowsOfPluginsHaveAReason() {
        assertNothingLeft(solve("PluginFlows", LOADS));
    }

    /**
     * The flows of statements that stand in no body, made long after the
     * plugin gave the statement, and the receivers of such calls.
     */
    @Test
    void theFlowsOfAddedStatementsNameTheirPlugin() {
        Set<String> texts = textsOf(solve("SolverFlows", ""));
        assertKept(texts, "ADDED_STATEMENT IRModel: arrayCopied/%native-arraycopy-temp\\d+ -> ArrayIndex");
        assertKept(texts, "ADDED_STATEMENT IRModel: ArrayIndex -> arrayCopied/%native-arraycopy-temp\\d+");
        assertKept(texts, "ADDED_STATEMENT DoPriviledgedModel: run/.* -> privileged/result");
        assertKept(texts, "ADDED_STATEMENT DoPriviledgedModel put run/this");
        assertKept(texts, "ADDED_STATEMENT Java9StringConcatHandler put toString/this");
        // the solver's own call of Finalizer.register
        assertKept(texts, "ADDED_STATEMENT -: main/.* -> register/finalizee");
        assertKept(texts, "INNER_ARRAY - put ArrayIndex");
    }

    @Test
    void theFlowsOfTheSolversOwnRulesNameTheRule() {
        Set<String> texts = textsOf(solve("SolverFlows", APP + "cs:1-obj;" + LOADS));
        assertKept(texts, "GETTER_LOAD -: InstanceField -> read/value");
        assertKept(texts, "PASSED_ARGUMENT -: same/value -> same/result");
        assertKept(texts, "HUB_RELAY -: dispatched/argument -> MockPointer");
        assertKept(texts, "HUB_RELAY -: MockPointer -> take/parameter");
        assertKept(texts, "HUB_RELAY -: take/.* -> MockPointer");
        assertKept(texts, "HUB_RELAY -: MockPointer -> dispatched/result");
        texts = textsOf(solve("SolverFlows", APP + "cs:1-obj;" + GETTERS));
        assertKept(texts, "GETTER_LOAD -: InstanceField -> read/value");
        assertKept(texts, "PASSED_ARGUMENT -: same/value -> same/result");
    }

    /** A receiver that a call gives back is a flow of the same rule. */
    @Test
    void aReceiverGivenBackNamesTheRule() {
        String receiver = "PASSED_ARGUMENT -: chained/receiver -> chained/result";
        Set<String> texts = textsOf(solve("SolverFlows", APP + "cs:1-obj;" + RECEIVERS));
        assertKept(texts, receiver);
        assertKept(texts, "PASSED_ARGUMENT -: same/value -> same/result");
        assertEquals(List.of(), textsOf(solve("SolverFlows", APP + "cs:1-obj;" + LOADS))
                .stream().filter(t -> t.matches(receiver)).toList());
    }

    /** The library has to be analysed: a clone that is left out is not taken. */
    @Test
    void theFlowsOfACloneNameTheRule() {
        Solver solver = solve("SolverFlows", LOADS);
        Set<String> texts = textsOf(solver);
        assertKept(texts, "CLONE -: ArrayIndex -> ArrayIndex");
        assertKept(texts, "CLONE - put cloned/.*");
        assertKept(texts, "CLONE - put copy/.*");
        assertFoundWithout(PluginFlows.Rule.CLONE, solver);
    }

    /** The returns a plugin held and releases are those of an ordinary call. */
    @Test
    void releasedReturnsAreNoFlowsOfThePlugin() {
        Main.main("-cp", "src/test/resources/pta", "-cp", "src/test/resources/pta/reflsound",
                "-m", "GetterReturns", "-a", "pta=implicit-entries:false;only-app:false;"
                        + "distinguish-string-constants:all;reflection-inference:string-constant;"
                        + "reflection-members:true;reflection-getters-model-return:true;"
                        + "pfg-plugin-flows:true;plugins:[" + Look.class.getName() + "];");
        Solver solver = Look.solver;
        assertTrue(solver.getCSManager().getCSVars().stream()
                .filter(v -> v.getVar().getMethod().getName().equals("getMethods"))
                .flatMap(v -> v.getOutEdges().stream())
                .anyMatch(e -> text(e.target()).startsWith("main/")), "nothing is released");
        assertEquals(List.of(), textsOf(solver).stream()
                .filter(t -> t.matches(".*: getMethods/.* -> main/.*")).toList());
        assertNothingLeft(solver);
    }

    /** Member objects of one kind keep their fields with one object. */
    @Test
    void sharedFieldsNameTheObjectThatKeepsThem() {
        Main.main("-cp", "src/test/resources/pta", "-cp", "src/test/resources/pta/reflsound",
                "-m", "GetterReturns", "-a", "pta=implicit-entries:false;only-app:false;"
                        + "distinguish-string-constants:all;reflection-inference:string-constant;"
                        + "reflection-members:true;reflection-members-unify:true;"
                        + "pfg-plugin-flows:true;plugins:[" + Look.class.getName() + "];");
        CSManager manager = Look.solver.getCSManager();
        JField name = Objects.requireNonNull(World.get().getClassHierarchy()
                .getField("<java.lang.reflect.Method: java.lang.String name>"));
        int shared = 0;
        for (CSObj obj : List.copyOf(manager.getObjects())) {
            CSObj keeper = manager.getInstanceFieldBase(obj);
            assertSame(keeper, manager.getInstanceField(obj, name).getBase());
            if (keeper != obj) {
                shared++;
                assertEquals(obj.getObject().getType(), keeper.getObject().getType());
            }
        }
        assertTrue(shared > 0, "no object shares its fields");
        assertNothingLeft(Look.solver);
    }

    /**
     * Without the flows of one rule the search names what is missing, so it
     * would find a rule that nobody listed.
     */
    @ParameterizedTest
    @CsvSource({"PLUGIN,cs:ci;", "ADDED_STATEMENT,cs:ci;", "INNER_ARRAY,cs:ci;",
            "GETTER_LOAD," + LOADS, "PASSED_ARGUMENT," + LOADS,
            "PASSED_ARGUMENT," + RECEIVERS,
            "HUB_RELAY," + LOADS, "GETTER_LOAD," + GETTERS, "HUB_RELAY," + GETTERS})
    void theSearchFindsARuleNobodyKept(PluginFlows.Rule rule, String options) {
        assertFoundWithout(rule, solve("SolverFlows", APP + options));
    }

    static void assertFoundWithout(PluginFlows.Rule rule, Solver solver) {
        assertFoundWithout(rule, solver, false);
    }

    /**
     * @param mayHaveAStatement whether a statement may give an edge of the
     *                          rule too, which the search then does not name
     */
    static void assertFoundWithout(PluginFlows.Rule rule, Solver solver, boolean mayHaveAStatement) {
        PluginFlows flows = Objects.requireNonNull(solver.getPluginFlows());
        assertNothingLeft(solver);
        Set<PluginFlows.Flow> left = flows.getFlows().keySet().stream()
                .filter(f -> f.origin().rule() != rule).collect(Collectors.toSet());
        FlowSearch search = new FlowSearch(solver, left.stream(), flows.getPuts().entrySet().stream());
        // each edge of the rule, but one that another origin gives as well
        Set<List<Object>> others = left.stream().map(f -> List.<Object>of(f.source(), f.target()))
                .collect(Collectors.toSet());
        long edges = flows.getFlows().keySet().stream().filter(f -> f.origin().rule() == rule)
                .map(f -> List.<Object>of(f.source(), f.target())).distinct()
                .filter(pair -> !others.contains(pair)).count();
        long found = search.edgesWithoutReason().size();
        assertTrue(edges == found || found > 0 && found < edges && mayHaveAStatement,
                () -> edges + " edges of the rule, " + found + " found");
        boolean puts = flows.getPuts().keySet().stream().anyMatch(p -> p.origin().rule() == rule);
        assertTrue(edges > 0 || puts, "the fixture does not use the rule");
        if (puts) {
            search = new FlowSearch(solver, flows.getFlows().keySet().stream(),
                    flows.getPuts().entrySet().stream()
                            .filter(e -> e.getKey().origin().rule() != rule));
            assertFalse(search.objectsWithoutReason().isEmpty(), "objects");
        }
    }

    private static void assertKept(Set<String> texts, String pattern) {
        assertTrue(texts.stream().anyMatch(t -> t.matches(pattern)), () -> pattern + " not in "
                + texts.stream().filter(t -> t.startsWith(pattern.substring(0, 6))).limit(40).toList());
    }

    private static Set<String> textsOf(Solver solver) {
        PluginFlows flows = Objects.requireNonNull(solver.getPluginFlows());
        Set<String> texts = new TreeSet<>();
        flows.getFlows().keySet().forEach(f -> texts.add(text(f.origin()) + ": "
                + text(f.source()) + " -> " + text(f.target())));
        flows.getPuts().keySet().forEach(p -> texts.add(
                text(p.origin()) + " put " + text(p.pointer())));
        return texts;
    }

    private static String text(PluginFlows.Origin origin) {
        return origin.rule() + " " + (origin.plugin() == null ? "-" : origin.plugin().getSimpleName());
    }

    private static String text(Pointer pointer) {
        return pointer instanceof CSVar v
                ? v.getVar().getMethod().getName() + "/" + v.getVar().getName()
                : pointer.getClass().getSimpleName();
    }

    static void assertNothingLeft(Solver solver) {
        PluginFlows flows = Objects.requireNonNull(solver.getPluginFlows());
        FlowSearch search = new FlowSearch(solver, flows.getFlows().keySet().stream(),
                flows.getPuts().entrySet().stream());
        assertEquals("", shown(search.edgesWithoutReason()), "edges");
        assertEquals("", shown(search.objectsWithoutReason()), "objects");
    }

    private static String shown(List<String> left) {
        return left.isEmpty() ? "" : left.size() + ": "
                + String.join("\n", left.stream().limit(400).toList());
    }
}
