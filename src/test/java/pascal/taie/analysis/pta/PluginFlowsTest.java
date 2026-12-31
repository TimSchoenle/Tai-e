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

package pascal.taie.analysis.pta;

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.solver.FlowSum;
import pascal.taie.analysis.pta.core.solver.PluginFlows;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.ClassInitializer;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JMethod;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code pfg-plugin-flows}: every flow that no statement gives is
 * kept with the plugin that added it.
 */
public class PluginFlowsTest {

    private static Solver solve(boolean keep) {
        return solve(keep, "");
    }

    private static Solver solve(boolean keep, String more) {
        Main.main("-cp", "src/test/resources/pta/pluginflows", "-m", "PluginFlows",
                "-a", "pta=handle-invokedynamic:true;reflection-inference:string-constant;"
                        + more + "pfg-plugin-flows:" + keep
                        + ";plugins:[" + Extra.class.getName() + "];");
        return assertNotNullSolver();
    }

    private static Solver assertNotNullSolver() {
        assertNotNull(Extra.solver);
        return Extra.solver;
    }

    /**
     * The flows and puts between variables and other pointers, as text.
     */
    private static Set<String> textsOf(PluginFlows flows) {
        Set<String> texts = new TreeSet<>();
        flows.getFlows().keySet().forEach(f -> texts.add(name(f.origin()) + " "
                + text(f.source()) + " -> " + text(f.target())));
        flows.getPuts().keySet().forEach(p -> texts.add(
                name(p.origin()) + " put " + text(p.pointer())));
        return texts;
    }

    private static String name(PluginFlows.Origin origin) {
        return origin.plugin() == null ? origin.rule().name() : origin.plugin().getSimpleName();
    }

    private static String text(Pointer pointer) {
        return pointer instanceof CSVar v
                ? v.getVar().getMethod().getName() + "/" + v.getVar().getName()
                : pointer.getClass().getSimpleName();
    }

    @Test
    void statementsOfAMethodAPluginMadeReachableAreNoFlowsOfIt() {
        PluginFlows flows = solve(true).getPluginFlows();
        assertNotNull(flows);
        JMethod initializer = World.get().getClassHierarchy()
                .getClass("PluginFlows$Started").getClinit();
        assertNotNull(initializer);
        PointerAnalysisResult result = World.get().getResult(PointerAnalysis.ID);
        CSVar made = result
                .getCSVars().stream().filter(v -> v.getVar().getMethod() == initializer)
                .findFirst().orElseThrow(() -> new AssertionError("the class is not started"));
        assertNotNull(made);
        assertEquals(List.of(), Stream.concat(
                        flows.getFlows().keySet().stream()
                                .filter(f -> isIn(initializer, f.source())
                                        || isIn(initializer, f.target())),
                        flows.getPuts().keySet().stream()
                                .filter(p -> isIn(initializer, p.pointer())))
                .map(Object::toString).toList());
    }

    private static boolean isIn(JMethod method, Pointer pointer) {
        return pointer instanceof CSVar v && v.getVar().getMethod() == method;
    }

    @Test
    void theFlowsAreKeptWithGroupsOfPointersAndUnitedTransfers() {
        PluginFlows flows = solve(true, "share-points-to-sets:true;pfg-transfer-union:true;"
                + "pfg-cycle-collapse:true;").getPluginFlows();
        assertNotNull(flows);
        assertFlows(textsOf(flows));
    }

    @Test
    void aPartOfACompositePluginIsNamedItself() {
        PluginFlows flows = solve(true).getPluginFlows();
        assertNotNull(flows);
        assertTrue(textsOf(flows).stream().noneMatch(t -> t.startsWith("CompositePlugin ")
                || t.startsWith("ReflectionAnalysis ")), () -> textsOf(flows).toString());
    }

    private static void assertKept(Set<String> texts, String pattern) {
        assertTrue(texts.stream().anyMatch(t -> t.matches(pattern)),
                () -> pattern + " not in " + texts.stream().filter(t -> t.matches(
                        ".*(captured|copied|reflected|same|ArrayIndex).*")).toList());
    }

    @Test
    void theFlowsWithoutAStatementAreKept() {
        PluginFlows flows = solve(true).getPluginFlows();
        assertNotNull(flows);
        assertFlows(textsOf(flows));
        // each is an edge of the finished graph, with the transfers kept
        flows.getFlows().forEach((flow, transfers) -> {
            List<PointerFlowEdge> edges = flow.source().getOutEdges().stream()
                    .filter(e -> e.target() == flow.target()).toList();
            assertFalse(edges.isEmpty(), flow::toString);
            assertFalse(transfers.isEmpty(), flow::toString);
        });
    }

    @Test
    void theSumsOfTheSolverAreThoseOfWhatIsKept() {
        for (String more : List.of("", "share-points-to-sets:true;pfg-transfer-union:true;"
                + "pfg-cycle-collapse:true;")) {
            Solver solver = solve(true, more);
            PluginFlows flows = solver.getPluginFlows();
            assertNotNull(flows);
            Map<PluginFlows.FlowGroup, FlowSum> met = new HashMap<>();
            Stream.concat(solver.getCSManager().pointers(), solver.getCSManager().mockPointers())
                    .forEach(source -> flows.forEachFlowFrom(source,
                            (origin, kind, target, transfer) -> met.computeIfAbsent(
                                            new PluginFlows.FlowGroup(origin, kind), g -> new FlowSum())
                                    .add(source.getIndex(), target)));
            assertFalse(met.isEmpty());
            assertEquals(flows.getFlowSums(), met);
            assertEquals(flows.flowCount(), met.values().stream().mapToLong(FlowSum::count).sum());
            Map<PluginFlows.Origin, FlowSum> put = new HashMap<>();
            flows.getPuts().forEach((one, objects) -> objects.forEach(obj -> put.computeIfAbsent(
                            one.origin(), o -> new FlowSum())
                    .add(one.pointer().getIndex(), obj.getIndex())));
            assertFalse(put.isEmpty());
            // an origin may have offered an empty set only
            Map<PluginFlows.Origin, FlowSum> expected = new HashMap<>(flows.getPutSums());
            expected.values().removeIf(sum -> sum.count() == 0);
            assertEquals(expected, put);
        }
    }

    private static void assertFlows(Set<String> texts) {
        assertKept(texts, "\\w+ captured/value -> lambda\\$captured\\$0/.*");
        assertKept(texts, "\\w+ ArrayIndex -> .*");
        assertKept(texts, "\\w+ .* -> same/parameter");
        assertKept(texts, "\\w+ same/parameter -> reflected/result");
        // the flow and the object of a plugin nobody listed
        assertKept(texts, "Extra captured/value -> copied/value");
        assertKept(texts, "Extra put reflected/value");
    }

    @Test
    void theAdderOfAPlainCallEdgeIsKept() {
        Solver solver = solve(true);
        PluginFlows flows = solver.getPluginFlows();
        assertNotNull(flows);
        assertEquals(Extra.class, flows.adderOf(Extra.edge()));
        // the edges of statements have a kind that says all
        assertEquals(List.of(), solver.getCallGraph().edges()
                .filter(e -> e.getKind() != CallKind.OTHER && flows.adderOf(e) != null)
                .toList());
    }

    @Test
    void thePluginsThatStartedAClassAreKept() {
        PluginFlows flows = solve(true, "initialize-default-superinterfaces:true;")
                .getPluginFlows();
        assertNotNull(flows);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        // the second plugin asked when the class had been started
        assertEquals(List.of(Extra.class, ClassInitializer.class),
                flows.startersOf(hierarchy.getClass("PluginFlows$Started")));
        // both classes start it, each asked for by another plugin
        assertEquals(List.of(Extra.class, ClassInitializer.class),
                flows.startersOf(hierarchy.getClass("PluginFlows$WithBody")));
        // the statements of its own initializer ask for it too
        assertEquals(List.of(Extra.class), flows.startersOf(hierarchy.getClass("PluginFlows$Touched")));
        assertEquals(List.of(), flows.startersOf(hierarchy.getClass("PluginFlows$Captured")));
    }

    @Test
    void onDiskTheyAreTheSame() {
        List<String> expected = inOrder(solve(true));
        assertFalse(expected.isEmpty());
        assertEquals(expected, inOrder(solve(true, "pfg-plugin-flows-on-disk:true;")));
    }

    /**
     * The edges as {@link PluginFlows#forEachFlowFrom} gives them, source by source.
     */
    private static List<String> inOrder(Solver solver) {
        PluginFlows flows = solver.getPluginFlows();
        assertNotNull(flows);
        List<String> edges = new ArrayList<>();
        Stream.concat(solver.getCSManager().pointers(), solver.getCSManager().mockPointers())
                .sorted(Comparator.comparingInt(Pointer::getIndex))
                .forEach(source -> flows.forEachFlowFrom(source, (origin, kind, target, transfer) ->
                        edges.add(name(origin) + " " + kind + " " + source.getIndex() + " " + target
                                + " " + transfer.getClass().getSimpleName())));
        return edges;
    }

    @Test
    void keepingThemChangesNoResult() {
        assertNull(solve(false).getPluginFlows());
        Set<String> expected = sets(World.get().getResult(PointerAnalysis.ID));
        solve(true);
        assertEquals(expected, sets(World.get().getResult(PointerAnalysis.ID)));
    }

    private static Set<String> sets(PointerAnalysisResult result) {
        return result.getCSVars().stream()
                .map(v -> v + " " + (v.getVar().getMethod().getDeclaringClass().getName()
                        .startsWith("PluginFlows")
                        ? v.objects().map(Object::toString).sorted().toList()
                        : v.objects().count()))
                .collect(Collectors.toSet());
    }

    /**
     * A plugin that joins two parameters and puts an object into a third.
     */
    public static class Extra implements Plugin {

        private static Solver solver;

        private boolean added;

        @Override
        public void setSolver(Solver solver) {
            Extra.solver = solver;
        }

        @Override
        public void onPhaseFinish() {
            if (added) {
                return; // each add is new work, which leads to another phase
            }
            added = true;
            solver.addPFGEdge(parameterOf("captured"), parameterOf("copied"), FlowKind.OTHER);
            solver.addPointsTo(parameterOf("reflected"), solver.getHeapModel()
                    .getConstantObj(StringLiteral.get("extra")));
            solver.addCallEdge(edge());
            solver.initializeClass(solver.getHierarchy().getClass("PluginFlows$Touched"));
            solver.initializeClass(solver.getHierarchy().getClass("PluginFlows$Started"));
        }

        /**
         * @return a new edge from the first call of the main method to
         * {@code same}.
         */
        private static Edge<CSCallSite, CSMethod> edge() {
            CSManager manager = solver.getCSManager();
            Context empty = solver.getContextSelector().getEmptyContext();
            JMethod main = World.get().getMainMethod();
            JMethod same = solver.getHierarchy().getClass("PluginFlows")
                    .getDeclaredMethod("same");
            return new Edge<>(CallKind.OTHER, manager.getCSCallSite(empty,
                    main.getIR().invokes(false).findFirst().orElseThrow()),
                    manager.getCSMethod(empty, same));
        }

        private static CSVar parameterOf(String name) {
            JMethod method = solver.getHierarchy().getClass("PluginFlows")
                    .getDeclaredMethod(name);
            return solver.getCSManager().getCSVar(
                    solver.getContextSelector().getEmptyContext(), method.getIR().getParam(0));
        }
    }
}
