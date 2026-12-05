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
import org.junit.jupiter.api.condition.EnabledIfEnvironmentVariable;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.MadeHolderPlugin;
import pascal.taie.analysis.pta.MethodUtilPlugin;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JMethod;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Function;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

class RelayTargetsTest {

    private static final String DIR = "reflsound";

    private static final String OPTION = "reflection-relay-targets:";

    private static final String LOCAL = "reflection-relay-local-stops:";

    private static final String ROOT = "src/test/resources/pta";

    private static final String TRAMPOLINE = "sun.reflect.misc.Trampoline";

    private static final String TRAMPOLINE_INVOKE = "<" + TRAMPOLINE + ": java.lang.Object invoke("
            + "java.lang.reflect.Method,java.lang.Object,java.lang.Object[])>";

    // ---- shapes

    @Test
    void theJoptStandInHasTheShape() {
        Tests.testPTA(false, DIR, "RelayJopt");
        RelayShape shape = JoptRelay.read(hierarchy());
        assertMatch(shape, JoptRelay.REFLECTION, "invoke");
        assertTrue(shape.targets().contains(method("<RelayJopt$Num: RelayJopt$Num valueOf(java.lang.String)>")));
        assertFalse(shape.targets().contains(method("<RelayJopt: void leak()>")));
        assertTrue(shape.targets().stream().allMatch(m -> m.isPublic() && m.getName().equals("valueOf")),
                shape.targets().toString());
    }

    @ParameterizedTest
    @CsvSource({"RelayJopt$ReflectionOpen,RelayJopt$ConverterOpen",
            "RelayJopt$ReflectionTwice,RelayJopt$ConverterTwice",
            "RelayJopt$ReflectionNamed,RelayJopt$ConverterNamed",
            "RelayJopt$ReflectionSerial,RelayJopt$ConverterSerial",
            "RelayJopt$ReflectionCalled,RelayJopt$ConverterCalled",
            "RelayJopt$ReflectionCalledByConverter,RelayJopt$ConverterCalledByConverter",
            "NoSuchReflection,NoSuchConverter"})
    void anotherJoptShapeDoesNotMatch(String reflection, String converter) {
        Tests.testPTA(false, DIR, "RelayJopt");
        assertMismatch(JoptRelay.read(hierarchy(), reflection, converter));
    }

    @Test
    void theJnaStandInHasTheShape() {
        Tests.testPTA(false, DIR, "RelayJna");
        RelayShape shape = JnaRelay.read(hierarchy());
        assertMatch(shape, JnaRelay.PROXY, "invokeCallback");
        assertTrue(shape.targets().contains(method("<RelayJna$Click: void click(int)>")));
        assertTrue(shape.targets().contains(method("<RelayJna$Clicker: void click(int)>")));
        assertFalse(shape.targets().contains(method("<RelayJna: void leak()>")));
        assertTrue(shape.targets().stream().noneMatch(JMethod::isStatic), shape.targets().toString());
    }

    @ParameterizedTest
    @CsvSource({"RelayJna$ReferenceAdding", "RelayJna$ReferenceAnyClass", "RelayJna$ReferencePublic",
            "NoSuchReference"})
    void anotherJnaShapeDoesNotMatch(String reference) {
        Tests.testPTA(false, DIR, "RelayJna");
        assertMismatch(JnaRelay.read(hierarchy(), reference + "$DefaultCallbackProxy", reference,
                JnaRelay.CALLBACK));
    }

    @Test
    void theGuavaStandInHasTheShape() {
        Tests.testPTA(false, DIR, "RelayGuava");
        RelayShape shape = GuavaRelay.read(hierarchy());
        assertMatch(shape, GuavaRelay.HANDLER, "invoke");
        assertTrue(shape.targets().contains(method(
                "<com.google.common.reflect.Types$TypeVariableImpl: java.lang.String getName()>")));
        assertFalse(shape.targets().contains(method("<RelayGuava: void leak()>")));
        assertEquals(Set.copyOf(pascal.taie.language.classes.Reflections.getMethods(Objects.requireNonNull(
                        hierarchy().getClass("com.google.common.reflect.Types$TypeVariableImpl"))).toList()),
                shape.targets());
    }

    @ParameterizedTest
    @CsvSource({"RelayGuava$HandlerOther", "RelayGuava$HandlerEscape", "RelayGuava$HandlerEscapeFilled",
            "RelayGuava$HandlerWritten",
            "NoSuchHandler"})
    void anotherGuavaShapeDoesNotMatch(String handler) {
        Tests.testPTA(false, DIR, "RelayGuava");
        assertMismatch(GuavaRelay.read(hierarchy(), handler, GuavaRelay.IMMUTABLE_MAP));
    }

    @Test
    void theMethodUtilStandInHasTheShape() {
        Tests.testPTA(false, DIR, "RelayMethodUtil");
        RelayShape shape = MethodUtilRelay.read(hierarchy(), "RelayMethodUtil$Util");
        assertMatch(shape, "RelayMethodUtil$Util", "invoke");
        assertEquals(Set.of(method("<RelayMethodUtil$Trampoline: java.lang.Object invoke("
                + "java.lang.reflect.Method,java.lang.Object,java.lang.Object[])>")), shape.targets());
    }

    @ParameterizedTest
    @CsvSource({"RelayMethodUtil$UtilNamed", "NoSuchUtil"})
    void anotherMethodUtilShapeDoesNotMatch(String util) {
        Tests.testPTA(false, DIR, "RelayMethodUtil");
        assertMismatch(MethodUtilRelay.read(hierarchy(), util));
    }

    @Test
    void theJdkMethodUtilHasTheShape() {
        Main.buildWorld("-cp", ROOT + "/" + DIR, "--input-classes", MethodUtilRelay.UTIL + "," + TRAMPOLINE);
        RelayShape shape = MethodUtilRelay.read(hierarchy());
        assertMatch(shape, MethodUtilRelay.UTIL, "invoke");
        assertEquals(Set.of(method(TRAMPOLINE_INVOKE)), shape.targets());
    }

    @Test
    void theRuleIsOffWhenNoRelayMatches() {
        assertEquals(List.of(),
                RelayTargets.of(List.of(RelayShape.mismatch("a", "x"), RelayShape.mismatch("b", "y"))));
    }

    // ---- the rule in the analysis

    @Test
    void joptRuleRemovesOnlyOtherTargetsOfTheRelay() {
        assertRemovesOnlyOthers("RelayJopt", false, h -> JoptRelay.read(h),
                "<RelayJopt$Num: RelayJopt$Num valueOf(java.lang.String)>", "<RelayJopt: void leak()>");
    }

    @Test
    void joptRuleWithoutAMethodOfTheRelayRemovesNothing() {
        Set<String> off = edges(run("RelayJoptBare", false, false));
        Set<String> on = edges(run("RelayJoptBare", false, true));
        Invoke site = Objects.requireNonNull(JoptRelay.read(hierarchy()).site());
        assertTrue(on.contains(edge(site, "<RelayJopt: void leak()>")), on.toString());
        assertEquals(off, on);
    }

    @Test
    void jnaRuleRemovesOnlyOtherTargetsOfTheRelay() {
        assertRemovesOnlyOthers("RelayJna", false, h -> JnaRelay.read(h),
                "<RelayJna$Clicker: void click(int)>", "<RelayJna: void leak()>");
    }

    @Test
    void guavaRuleRemovesOnlyOtherTargetsOfTheRelay() {
        assertRemovesOnlyOthers("RelayGuava", false, h -> GuavaRelay.read(h),
                "<com.google.common.reflect.Types$TypeVariableImpl: java.lang.String getName()>",
                "<RelayGuava: void leak()>");
    }

    @Test
    void methodUtilRuleRemovesOnlyOtherTargetsOfTheJdkCall() {
        assertRemovesOnlyOthers("RelayMethodUtilJdk", true, h -> MethodUtilRelay.read(h), TRAMPOLINE_INVOKE,
                "<RelayMethodUtilJdk: void leak(java.lang.reflect.Method,java.lang.Object,java.lang.Object[])>");
    }

    /**
     * An object of a holder class that the analysis sees come otherwise than
     * by a plain constructor call of its package (reflection, Unsafe) stops
     * the relay: rule on = rule off at its call.
     */
    @ParameterizedTest
    @CsvSource({"RelayJoptMade,jopt,<RelayJopt: void leak()>",
            "RelayJnaMade,jna,<RelayJna: void leak()>",
            "RelayGuavaMade,guava,<RelayGuava: void leak()>",
            "RelayJoptUnsafe,jopt,<RelayJopt: void leak()>",
            "RelayJoptSecond,jopt,<RelayJopt: void leak()>"})
    void aConstructionOtherThanByNewStopsTheRelay(String main, String relay, String leak) {
        assertStopped(main, relay, leak);
    }

    @Test
    void anObjectThatAModelMadeStopsTheRelay() {
        assertStopped("RelayJoptModelMade", "jopt", "<RelayJopt: void leak()>",
                "plugins:[" + MadeHolderPlugin.class.getName() + "]");
    }

    /**
     * A stop after a target was held gives it back, and holds nothing after.
     */
    @Test
    void aStopGivesBackWhatTheRelayHeld() {
        Tests.testPTA(false, DIR, "RelayJopt");
        RelayShape shape = JoptRelay.read(hierarchy());
        Invoke site = Objects.requireNonNull(shape.site(), shape.mismatch());
        HeldTargets rule = new HeldTargets(RelayTargets.of(List.of(shape)));
        Context context = new TrieContext.Factory<>().getEmptyContext();
        JMethod leak = method("<RelayJopt: void leak()>");
        assertTrue(rule.holds(context, site, leak));
        List<String> back = new ArrayList<>();
        rule.onAllocateInstance(Objects.requireNonNull(shape.holder()), site,
                (c, call, target) -> back.add(edge(call, target.getSignature())));
        assertEquals(List.of(edge(site, leak.getSignature())), back);
        assertFalse(rule.holds(context, site, leak));
    }

    // ---- local stops (option reflection-relay-local-stops)

    /**
     * A reflectively made converter gives back the Method it carries; the
     * target that no converter carries stays held.
     */
    @Test
    void aLocalStopGivesBackOnlyWhatAReflectivelyMadeHolderCarries() {
        Set<String> off = atSite(edges(run("RelayJoptLocal", false, false)), JoptRelay::read);
        Set<String> on = atSite(edges(run("RelayJoptLocal", false, true, LOCAL + "true")), JoptRelay::read);
        Invoke site = Objects.requireNonNull(JoptRelay.read(hierarchy()).site());
        assertTrue(off.contains(edge(site, "<RelayJopt: void leak()>")), off.toString());
        assertTrue(off.contains(edge(site, "<RelayJoptLocal: void made()>")), off.toString());
        assertTrue(on.contains(edge(site, "<RelayJoptLocal: void made()>")), on.toString());
        assertFalse(on.contains(edge(site, "<RelayJopt: void leak()>")), on.toString());
    }

    /**
     * SecondCaller's construction is not read and drops its Method
     * argument: the converter it makes carries String.valueOf, which comes
     * back, but not leak, which stays held.
     */
    @Test
    void aLocalStopReadsTheFieldOfAnUnreadConstruction() {
        Set<String> on = atSite(edges(run("RelayJoptSecond", false, true, LOCAL + "true")), JoptRelay::read);
        Invoke site = Objects.requireNonNull(JoptRelay.read(hierarchy()).site());
        assertTrue(on.contains(edge(site, "<java.lang.String: java.lang.String valueOf(java.lang.Object)>")),
                on.toString());
        assertFalse(on.contains(edge(site, "<RelayJopt: void leak()>")), on.toString());
    }

    /**
     * With local stops an object that a model made at {@code this} of the
     * holder's method does not stop the relay: its field holds no Method, so
     * leak stays held (without the rule, leak is a target).
     */
    @Test
    void anObjectThatAModelMadeDoesNotStopALocalRelay() {
        String plugin = "plugins:[" + MadeHolderPlugin.class.getName() + "]";
        Set<String> off = atSite(edges(run("RelayJoptModelMade", false, false, plugin)), JoptRelay::read);
        Set<String> on = atSite(edges(run("RelayJoptModelMade", false, true, LOCAL + "true", plugin)),
                JoptRelay::read);
        Invoke site = Objects.requireNonNull(JoptRelay.read(hierarchy()).site());
        assertTrue(off.contains(edge(site, "<RelayJopt: void leak()>")), off.toString());
        assertFalse(on.contains(edge(site, "<RelayJopt: void leak()>")), on.toString());
    }

    /**
     * With local stops, a call other than a read construction that reaches
     * the holder's constructor with only objects that read constructions
     * made at {@code this} passes no object whose field could be read: the
     * relay stops for good and gives back what it held.
     */
    @Test
    void anotherConstructorCallWithOnlyReadMadeObjectsStopsALocalRelay() {
        run("RelayJopt", false, true, LOCAL + "true", "plugins:[" + RelaySolverProbe.class.getName() + "]");
        Solver solver = RelaySolverProbe.solver();
        RelayShape shape = JoptRelay.read(hierarchy());
        Invoke site = Objects.requireNonNull(shape.site(), shape.mismatch());
        HeldTargets rule = new HeldTargets(RelayTargets.of(List.of(shape)), true);
        Context context = solver.getContextSelector().getEmptyContext();
        JMethod leak = method("<RelayJopt: void leak()>");
        assertFalse(rule.holds(context, site, method("<RelayJopt$Num: RelayJopt$Num valueOf(java.lang.String)>")));
        assertTrue(rule.holds(context, site, leak));
        List<Invoke> inValueOfConverter = shape.constructions().stream()
                .filter(c -> c.getContainer().getDeclaringClass().getName().equals("joptsimple.internal.Reflection")
                        && c.getContainer().getName().equals("valueOfConverter"))
                .toList();
        assertEquals(1, inValueOfConverter.size(), shape.constructions().toString());
        Invoke construction = inValueOfConverter.get(0);
        JMethod constructor = Objects.requireNonNull(construction.getMethodRef().resolveNullable());
        CSManager csManager = solver.getCSManager();
        List<String> back = new ArrayList<>();
        HeldTargets.TargetAdder adder = (c, call, target) -> back.add(edge(call, target.getSignature()));
        rule.onNewCallEdge(new Edge<>(CallKind.OTHER, csManager.getCSCallSite(context, construction),
                csManager.getCSMethod(context, constructor)), adder);
        rule.release(solver, adder);
        assertEquals(List.of(edge(site, leak.getSignature())), back);
        assertFalse(rule.holds(context, site, leak));
    }

    /**
     * Unsafe.allocateInstance (an object no read construction made) and every Guava event
     * still stop the relay for good with local stops.
     */
    @ParameterizedTest
    @CsvSource({"RelayJoptUnsafe,jopt,<RelayJopt: void leak()>",
            "RelayGuavaMade,guava,<RelayGuava: void leak()>"})
    void allocateInstanceAndGuavaStillStopWithLocalStops(String main, String relay, String leak) {
        Function<ClassHierarchy, RelayShape> reader = relay.equals("jopt")
                ? JoptRelay::read : GuavaRelay::read;
        Set<String> off = atSite(edges(run(main, false, false)), reader);
        Set<String> on = atSite(edges(run(main, false, true, LOCAL + "true")), reader);
        Invoke site = Objects.requireNonNull(reader.apply(hierarchy()).site());
        assertTrue(on.contains(edge(site, leak)), on.toString());
        assertEquals(off, on);
    }

    @Test
    void localStopsAreRefusedWithoutTheRelayRule() {
        RuntimeException e = assertThrows(RuntimeException.class,
                () -> run("RelayJopt", false, false, LOCAL + "true"));
        Throwable t = e;
        while (t.getCause() != null) {
            t = t.getCause();
        }
        assertTrue(String.valueOf(t.getMessage()).contains("reflection-relay-local-stops"), String.valueOf(t));
    }

    @Test
    void theRuleIsRefusedWithSolar() {
        RuntimeException e = assertThrows(RuntimeException.class, () -> Tests.testPTA(false, DIR, "RelayJopt",
                "reflection-inference:solar", OPTION + "true"));
        Throwable t = e;
        while (t.getCause() != null) {
            t = t.getCause();
        }
        assertTrue(String.valueOf(t.getMessage()).contains("reflection-relay-targets"), String.valueOf(t));
    }

    /**
     * The real libraries of the client's class path, when the environment
     * names them ({@code RELAY_JARS}: the jars of jopt-simple, JNA and
     * Guava, joined by the path separator).
     */
    @Test
    @EnabledIfEnvironmentVariable(named = "RELAY_JARS", matches = ".+")
    void theRealLibrariesHaveTheShapes() {
        Main.buildWorld("-cp", System.getenv("RELAY_JARS"), "--input-classes",
                JoptRelay.REFLECTION + "," + JnaRelay.REFERENCE + "," + GuavaRelay.HANDLER);
        for (RelayShape shape : List.of(JoptRelay.read(hierarchy()), JnaRelay.read(hierarchy()),
                GuavaRelay.read(hierarchy()))) {
            assertNull(shape.mismatch(), shape.relay() + ": " + shape.mismatch());
            System.out.println("RELAY " + shape.relay() + " " + shape.site() + " targets " + shape.targets().size());
        }
    }

    // ---- helpers

    /**
     * Rule on = rule off minus only edges of the relay's call to methods
     * that are not targets of the relay; the edge to {@code kept} stays and
     * the edge to {@code leak} goes.
     */
    private static void assertRemovesOnlyOthers(String main, boolean jdk,
                                                Function<ClassHierarchy, RelayShape> reader,
                                                String kept, String leak) {
        Set<String> off = edges(run(main, jdk, false));
        Set<String> on = edges(run(main, jdk, true));
        RelayShape shape = reader.apply(hierarchy());
        Invoke site = Objects.requireNonNull(shape.site(), shape.mismatch());
        assertTrue(off.containsAll(on));
        Set<String> removed = new TreeSet<>(off);
        removed.removeAll(on);
        assertTrue(removed.contains(edge(site, leak)), () -> "removed " + removed + ", off at the site "
                + off.stream().filter(e -> e.startsWith(site + " -> ")).toList());
        for (String edge : removed) {
            assertTrue(edge.startsWith(site + " -> "), edge);
            assertTrue(shape.targets().stream().noneMatch(m -> edge.endsWith(" -> " + m.getSignature())), edge);
        }
        assertTrue(off.contains(edge(site, kept)), off.toString());
        assertTrue(on.contains(edge(site, kept)), on.toString());
    }

    /**
     * Runs the analysis from {@code main}; with {@code jdk}, of the JDK too
     * (only what {@link MethodUtilPlugin} keeps) in a world that has
     * MethodUtil's trampoline, which {@link Tests#testPTA} cannot add.
     */
    private static void assertStopped(String main, String relay, String leak, String... extra) {
        Set<String> off = edges(run(main, false, false, extra));
        Set<String> on = edges(run(main, false, true, extra));
        RelayShape shape = switch (relay) {
            case "jopt" -> JoptRelay.read(hierarchy());
            case "jna" -> JnaRelay.read(hierarchy());
            case "guava" -> GuavaRelay.read(hierarchy());
            default -> throw new IllegalArgumentException(relay);
        };
        Invoke site = Objects.requireNonNull(shape.site(), shape.mismatch());
        String prefix = site + " -> ";
        Set<String> offAtSite = off.stream().filter(e -> e.startsWith(prefix))
                .collect(Collectors.toCollection(TreeSet::new));
        Set<String> onAtSite = on.stream().filter(e -> e.startsWith(prefix))
                .collect(Collectors.toCollection(TreeSet::new));
        assertTrue(onAtSite.contains(edge(site, leak)), onAtSite.toString());
        assertEquals(offAtSite, onAtSite);
    }

    private static PointerAnalysisResult run(String main, boolean jdk, boolean rule, String... extra) {
        if (jdk) {
            String pta = String.join(";", "implicit-entries:false", "only-app:false",
                    "distinguish-string-constants:all",
                    "reflection-inference:string-constant",
                    "reflection-members:true",
                    "reflection-members-unify:true",
                    "reflection-box-arguments:true",
                    OPTION + rule,
                    "plugins:[" + MethodUtilPlugin.class.getName() + "]");
            Main.main(new String[]{"-cp", ROOT, "-cp", ROOT + "/" + DIR, "-m", main,
                    "--input-classes", MethodUtilRelay.UTIL + "," + TRAMPOLINE,
                    "-a", PointerAnalysis.ID + "=" + pta});
        } else {
            List<String> opts = new ArrayList<>(List.of(
                    "reflection-inference:string-constant",
                    "reflection-members:true",
                    "reflection-members-unify:true",
                    "reflection-box-arguments:true",
                    OPTION + rule));
            opts.addAll(List.of(extra));
            Tests.testPTA(false, DIR, main, opts.toArray(String[]::new));
        }
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return the {@code edges} of the call of the relay that {@code reader}
     * reads in the current world
     */
    private static Set<String> atSite(Set<String> edges, Function<ClassHierarchy, RelayShape> reader) {
        RelayShape shape = reader.apply(hierarchy());
        String prefix = Objects.requireNonNull(shape.site(), shape.mismatch()) + " -> ";
        return edges.stream().filter(e -> e.startsWith(prefix))
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static void assertMatch(RelayShape shape, String className, String methodName) {
        assertNull(shape.mismatch(), shape.mismatch());
        Invoke site = shape.site();
        assertNotNull(site);
        assertEquals(className, site.getContainer().getDeclaringClass().getName());
        assertEquals(methodName, site.getContainer().getName());
        assertFalse(shape.targets().isEmpty());
    }

    private static void assertMismatch(RelayShape shape) {
        assertNotNull(shape.mismatch());
        assertNull(shape.site());
        assertEquals(Set.of(), shape.targets());
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(RelayTargetsTest::edge)
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static String edge(Edge<Invoke, JMethod> edge) {
        return edge(edge.getCallSite(), edge.getCallee().getSignature());
    }

    private static String edge(Invoke site, String callee) {
        return site + " -> " + callee;
    }

    private static JMethod method(String signature) {
        return Objects.requireNonNull(hierarchy().getMethod(signature), signature);
    }

    private static ClassHierarchy hierarchy() {
        return World.get().getClassHierarchy();
    }
}
