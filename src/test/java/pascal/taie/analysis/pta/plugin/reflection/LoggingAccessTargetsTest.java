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
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.LoggingMXBeanAccessPlugin;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Predicate;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

class LoggingAccessTargetsTest {

    private static final String DIR = "reflsound";

    private static final String POLLUTION = "LoggingAccessPollution";

    private static final String OPTION = "reflection-logging-access:";

    @Test
    void theJdkClassHasTheShape() {
        run(LoggingMXBeanAccessPlugin.Polluted.class, false);
        LoggingAccessTargets.Shape shape = LoggingAccessTargets.read(hierarchy(), LoggingAccessTargets.ACCESS);
        assertNull(shape.mismatch(), shape.mismatch());
        assertNotNull(shape.site());
        assertNotNull(shape.intf());
        assertEquals(LoggingAccessTargets.ACCESS, shape.site().getContainer().getDeclaringClass().getName());
        assertEquals("invoke", shape.site().getContainer().getName());
        assertTrue(shape.intf().isInterface(), shape.intf().getName());
        // LoggingMXBean extends no interface: its methods are its own
        assertEquals(Set.copyOf(shape.intf().getDeclaredMethods()), shape.targets());
    }

    @Test
    void aClassOfTheSameShapeMatches() {
        Tests.testPTA(false, DIR, "LoggingAccessShape");
        LoggingAccessTargets.Shape shape = LoggingAccessTargets.read(hierarchy(), "ShapeMatch");
        assertNull(shape.mismatch(), shape.mismatch());
        assertNotNull(shape.intf());
        assertNotNull(shape.site());
        assertEquals("ShapeBean", shape.intf().getName());
        assertEquals("ShapeMatch", shape.site().getContainer().getDeclaringClass().getName());
        assertEquals(Set.copyOf(shape.intf().getDeclaredMethods()), shape.targets());
    }

    @ParameterizedTest
    @ValueSource(strings = {"ShapeTwoWriters", "ShapeNoWrapper", "ShapeTwoReaders", "ShapeNoConstant",
            "ShapeOtherMap", "ShapeRawReturn", "ShapeTwoInvokes", "ShapeWriterNotConstructor",
            "ShapeReaderElsewhere", "NoSuchClass"})
    void aClassOfAnotherShapeDoesNotMatch(String access) {
        Tests.testPTA(false, DIR, "LoggingAccessShape");
        LoggingAccessTargets.Shape shape = LoggingAccessTargets.read(hierarchy(), access);
        assertNotNull(shape.mismatch(), access);
        assertNull(shape.site());
        assertEquals(Set.of(), shape.targets());
    }

    /**
     * A writer outside of a constructor and a reader outside of invoke are
     * named as such, not caught by a later check.
     */
    @Test
    void theWriterAndTheReaderAreNamedAsTheReason() {
        Tests.testPTA(false, DIR, "LoggingAccessShape");
        assertEquals("field methods is not written by a constructor with what initMethodMap returns",
                LoggingAccessTargets.read(hierarchy(), "ShapeWriterNotConstructor").mismatch());
        assertEquals("field methods is read outside of invoke",
                LoggingAccessTargets.read(hierarchy(), "ShapeReaderElsewhere").mismatch());
    }

    /**
     * The rule holds in a context of the call only for a receiver in that
     * context: under 1-call the call has receivers of the interface in its
     * contexts, none in the empty one.
     */
    @Test
    void theRuleHoldsOnlyInAContextWithAReceiverOfTheInterface() {
        runProbe("cs:1-call");
        Solver solver = HeldTargetsProbe.solver();
        LoggingAccessTargets rule = LoggingAccessTargets.of(hierarchy());
        assertNotNull(rule);
        Set<Context> contexts = solver.getCSManager().getCSVarsOf(rule.site().getInvokeExp().getArg(0)).stream()
                .map(CSVar::getContext)
                .collect(Collectors.toSet());
        Context empty = solver.getContextSelector().getEmptyContext();
        assertFalse(contexts.contains(empty), contexts.toString());
        assertTrue(contexts.stream().anyMatch(c -> rule.holdsIn(c, solver)), contexts.toString());
        assertFalse(rule.holdsIn(empty, solver));
    }

    /**
     * A call that met no admitted target gets its held targets back even
     * where the rule holds, and from then on no target there is held.
     */
    @Test
    void aCallThatMetNoAdmittedTargetGetsItsTargetsBackForGood() {
        runProbe("cs:ci");
        Invoke site = siteOfTheRule();
        Context context = HeldTargetsProbe.solver().getContextSelector().getEmptyContext();
        HeldTargets held = new HeldTargets(List.of(new StubRule(site, m -> false, true)));
        assertTrue(held.holds(context, site, leak()));
        List<JMethod> back = new ArrayList<>();
        held.release(HeldTargetsProbe.solver(), (c, i, m) -> back.add(m));
        assertEquals(List.of(leak()), back);
        assertFalse(held.holds(context, site, hashCodeOfObject()));
        held.release(HeldTargetsProbe.solver(), (c, i, m) -> back.add(m));
        assertEquals(List.of(leak()), back);
    }

    /**
     * A call that met an admitted target keeps the others held where the
     * rule holds, and gives them back where it does not.
     */
    @ParameterizedTest
    @ValueSource(booleans = {true, false})
    void aCallThatMetAnAdmittedTargetKeepsTheOthersHeldOnlyWhereTheRuleHolds(boolean holds) {
        runProbe("cs:ci");
        Invoke site = siteOfTheRule();
        Context context = HeldTargetsProbe.solver().getContextSelector().getEmptyContext();
        JMethod admitted = hashCodeOfObject();
        HeldTargets held = new HeldTargets(List.of(new StubRule(site, admitted::equals, holds)));
        assertFalse(held.holds(context, site, admitted));
        assertTrue(held.holds(context, site, leak()));
        List<JMethod> back = new ArrayList<>();
        held.release(HeldTargetsProbe.solver(), (c, i, m) -> back.add(m));
        assertEquals(holds ? List.of() : List.of(leak()), back);
        assertEquals(holds, held.holds(context, site, leak()));
    }

    /** A rule of fixed answers at the call of the rule of the JDK class. */
    private record StubRule(Invoke site, Predicate<JMethod> admitted, boolean holds)
            implements HeldTargets.Rule {

        @Override
        public boolean admits(JMethod target) {
            return admitted.test(target);
        }

        @Override
        public boolean holdsIn(Context context, Solver solver) {
            return holds;
        }

        @Override
        public String name() {
            return "stub";
        }

        @Override
        public String option() {
            return "stub";
        }
    }

    private static void runProbe(String cs) {
        Tests.testPTA(false, DIR, POLLUTION, "only-app:false",
                "reflection-members:true",
                "reflection-inference:string-constant",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                "reflection-empty-arrays:true",
                "reflection-exact-params:true",
                "reflection-tested-constructors:true",
                OPTION + false, cs,
                "plugins:[" + HeldTargetsProbe.class.getName() + "]");
    }

    private static Invoke siteOfTheRule() {
        LoggingAccessTargets rule = LoggingAccessTargets.of(hierarchy());
        assertNotNull(rule);
        return rule.site();
    }

    private static JMethod leak() {
        return Objects.requireNonNull(hierarchy().getMethod("<" + POLLUTION + ": void leak()>"));
    }

    private static JMethod hashCodeOfObject() {
        return Objects.requireNonNull(hierarchy().getMethod("<java.lang.Object: int hashCode()>"));
    }

    /**
     * Rule on = rule off minus the edges of the one call to methods that do
     * not implement a method of the interface for a receiver there, and
     * minus the edges out of the methods only those edges reach.
     */
    @Test
    void theRuleRemovesOnlyTheEdgesOfTheCallToOtherMethods() {
        Graph off = graph(run(LoggingMXBeanAccessPlugin.Polluted.class, false));
        Graph on = graph(run(LoggingMXBeanAccessPlugin.Polluted.class, true));
        LoggingAccessTargets.Shape shape = LoggingAccessTargets.read(hierarchy(), LoggingAccessTargets.ACCESS);
        assertNotNull(shape.site());
        Invoke site = shape.site();
        Set<String> admitted = implementations(site, shape.targets()).stream()
                .map(JMethod::getSignature)
                .collect(Collectors.toCollection(TreeSet::new));
        assertFalse(admitted.isEmpty());
        assertTrue(off.edges().keySet().containsAll(on.edges().keySet()));
        Set<String> removed = new TreeSet<>(off.edges().keySet());
        removed.removeAll(on.edges().keySet());
        // the static method and Object.hashCode for the receiver
        assertTrue(removed.contains(edge(site, "<" + POLLUTION + ": void leak()>")), removed.toString());
        assertTrue(removed.contains(edge(site, "<java.lang.Object: int hashCode()>")), removed.toString());
        Set<String> removedAtSite = new TreeSet<>();
        for (String edge : removed) {
            CallEdge e = off.edges().get(edge);
            boolean atSite = edge.startsWith(site + " -> ") && !admitted.contains(e.callee());
            boolean fromLost = off.reachable().contains(e.caller()) && !on.reachable().contains(e.caller());
            assertTrue(atSite || fromLost, edge);
            if (atSite) {
                removedAtSite.add(edge);
            }
        }
        // a method lost with the rule on is reached with it off only through removed edges of the call
        Set<String> withoutSite = off.reachableWithout(removedAtSite);
        for (String method : off.reachable()) {
            if (!on.reachable().contains(method)) {
                assertFalse(withoutSite.contains(method), method);
            }
        }
        for (String implementation : admitted) {
            if (off.reachable().contains(implementation)) {
                assertTrue(on.reachable().contains(implementation), implementation);
            }
            if (off.edges().containsKey(edge(site, implementation))) {
                assertTrue(on.edges().containsKey(edge(site, implementation)), implementation);
            }
        }
        assertTrue(admitted.stream().anyMatch(m -> on.edges().containsKey(edge(site, m))), admitted.toString());
    }

    /** A call edge by the signatures of its caller and callee. */
    private record CallEdge(String caller, String callee) {
    }

    /**
     * A call graph by strings, so that it outlives the world of its run.
     */
    private record Graph(Set<String> entries, Set<String> reachable, Map<String, CallEdge> edges) {

        /**
         * The methods reachable from the entries when the given edges are left out.
         */
        Set<String> reachableWithout(Set<String> leftOut) {
            Map<String, List<String>> callees = new HashMap<>();
            edges.forEach((edge, e) -> {
                if (!leftOut.contains(edge)) {
                    callees.computeIfAbsent(e.caller(), k -> new ArrayList<>()).add(e.callee());
                }
            });
            Set<String> seen = new HashSet<>(entries);
            Deque<String> work = new ArrayDeque<>(entries);
            while (!work.isEmpty()) {
                for (String callee : callees.getOrDefault(work.pop(), List.of())) {
                    if (seen.add(callee)) {
                        work.push(callee);
                    }
                }
            }
            return seen;
        }
    }

    private static Graph graph(PointerAnalysisResult pta) {
        CallGraph<Invoke, JMethod> callGraph = pta.getCallGraph();
        Map<String, CallEdge> edges = new HashMap<>();
        callGraph.edges().forEach(e -> edges.put(edge(e),
                new CallEdge(e.getCallSite().getContainer().getSignature(), e.getCallee().getSignature())));
        return new Graph(
                callGraph.entryMethods().map(JMethod::getSignature).collect(Collectors.toSet()),
                callGraph.reachableMethods().map(JMethod::getSignature).collect(Collectors.toSet()),
                edges);
    }

    /**
     * Without a receiver of the interface, the held targets come back when
     * the work list is empty.
     */
    @Test
    void withoutAReceiverOfTheInterfaceTheRuleRemovesNothing() {
        Set<String> off = edges(run(LoggingMXBeanAccessPlugin.PollutedWithoutImplementation.class, false));
        Set<String> on = edges(run(LoggingMXBeanAccessPlugin.PollutedWithoutImplementation.class, true));
        Invoke site = LoggingAccessTargets.read(hierarchy(), LoggingAccessTargets.ACCESS).site();
        assertNotNull(site);
        assertEquals(Set.of(), pta().getPointsToSet(site.getInvokeExp().getArg(0)));
        assertTrue(on.contains(edge(site, "<" + POLLUTION + ": void leak()>")), on.toString());
        assertEquals(off, on);
    }

    @Test
    void theRuleIsRefusedWithSolar() {
        RuntimeException e = assertThrows(RuntimeException.class, () -> Tests.testPTA(false, DIR, POLLUTION,
                "only-app:false", "reflection-inference:solar", OPTION + "true",
                "plugins:[" + LoggingMXBeanAccessPlugin.Polluted.class.getName() + "]"));
        Throwable t = e;
        while (t.getCause() != null) {
            t = t.getCause();
        }
        assertTrue(String.valueOf(t.getMessage()).contains("reflection-logging-access"), String.valueOf(t));
    }

    private static PointerAnalysisResult run(Class<?> plugin, boolean rule) {
        Tests.testPTA(false, DIR, POLLUTION, "only-app:false",
                "reflection-members:true",
                "reflection-inference:string-constant",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                "reflection-empty-arrays:true",
                "reflection-exact-params:true",
                "reflection-tested-constructors:true",
                OPTION + rule,
                "plugins:[" + plugin.getName() + "]");
        return pta();
    }

    /**
     * The methods that the targets dispatch to for the receivers of the call.
     */
    private static Set<JMethod> implementations(Invoke site, Set<JMethod> targets) {
        ClassHierarchy hierarchy = hierarchy();
        Set<JClass> receivers = pta().getPointsToSet(site.getInvokeExp().getArg(0)).stream()
                .map(Obj::getType)
                .filter(ClassType.class::isInstance)
                .map(type -> ((ClassType) type).getJClass())
                .collect(Collectors.toSet());
        return receivers.stream()
                .flatMap(receiver -> targets.stream().map(t -> hierarchy.dispatch(receiver, t.getRef())))
                .filter(m -> m != null)
                .collect(Collectors.toSet());
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(LoggingAccessTargetsTest::edge)
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static String edge(Edge<Invoke, JMethod> edge) {
        return edge(edge.getCallSite(), edge.getCallee().getSignature());
    }

    private static String edge(Invoke site, String callee) {
        return site + " -> " + callee;
    }

    private static PointerAnalysisResult pta() {
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static ClassHierarchy hierarchy() {
        return World.get().getClassHierarchy();
    }
}
