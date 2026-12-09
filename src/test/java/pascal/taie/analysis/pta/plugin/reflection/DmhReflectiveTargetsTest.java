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

import org.apache.logging.log4j.Level;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.core.Appender;
import org.apache.logging.log4j.core.LogEvent;
import org.apache.logging.log4j.core.LoggerContext;
import org.apache.logging.log4j.core.appender.AbstractAppender;
import org.apache.logging.log4j.core.config.Property;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.DmhTestPlugin;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-dmh-no-reflective} (premise S118-P6) and its
 * companion stops ({@link ConstructorHandleStops}); fixtures in
 * {@code reflsound} ({@code DmhReflective}, {@code DmhStandDown*},
 * {@code RelayJopt*}), mock objects by {@link DmhTestPlugin}.
 */
class DmhReflectiveTargetsTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = "reflsound";

    private static final String OPTION = "reflection-dmh-no-reflective:";

    private static final String RELAY = "reflection-relay-targets:";

    private static final String PLUGIN = "plugins:[" + DmhTestPlugin.class.getName() + "]";

    private static final String DMH = "java.lang.invoke.DirectMethodHandle";

    private static final String HOLDER = DMH + "$Holder";

    private static final String READ_RESOLVE = "<java.lang.invoke.SerializedLambda: java.lang.Object readResolve()>";

    private static final String OWN_CONSTRUCTOR = "<DmhReflective: void <init>()>";

    private static final String LEAK = "<RelayJopt: void leak()>";

    private static final String SPECIAL_CHECK = "<" + DMH + "$Special: java.lang.Object"
            + " checkReceiver(java.lang.Object)>";

    private static final String DMH_MEMBER_NAME = "<" + DMH + ": java.lang.invoke.MemberName internalMemberName()>";

    private static final String MADE_CLINIT = "<DmhMade: void <clinit>()>";

    private static final String MADE_HIT = "<DmhMadeInit: void hit()>";

    // ---- the rule

    @Test
    void offKeepsTheTargetsOfDirectMethodHandleAndItsHolder() {
        Set<String> off = callees(runDmh("DmhReflective", false));
        assertTrue(off.stream().anyMatch(c -> declaredBy(c, DMH) && c.contains(" allocateInstance(")), off.toString());
        assertTrue(off.stream().anyMatch(c -> declaredBy(c, DMH) && c.contains(" <init>(")), off.toString());
        assertTrue(off.stream().anyMatch(c -> declaredBy(c, HOLDER)), off.toString());
        assertTrue(off.contains(READ_RESOLVE), off.toString());
        assertTrue(off.contains(OWN_CONSTRUCTOR), off.toString());
    }

    /**
     * On = off minus the edges of Method.invoke and Constructor.newInstance
     * into the two classes, and the edges of the methods of the two classes
     * that only those edges reached; every removed edge starts or ends in
     * one of the two classes, and a private target of another class of
     * java.lang.invoke stays.
     */
    @Test
    void onDropsOnlyTheTargetsOfDirectMethodHandleAndItsHolder() {
        Set<String> off = edges(runDmh("DmhReflective", false));
        Set<String> on = edges(runDmh("DmhReflective", true));
        assertTrue(off.containsAll(on), on.toString());
        Set<String> removed = Sets.newOrderedSet();
        removed.addAll(off);
        removed.removeAll(on);
        assertFalse(removed.isEmpty(), off.toString());
        Set<String> expected = off.stream()
                .filter(e -> ofDmhOrHolder(callee(e)))
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        assertTrue(removed.containsAll(expected), removed.toString());
        assertTrue(removed.stream().allMatch(e -> ofDmhOrHolder(caller(e)) || ofDmhOrHolder(callee(e))),
                removed.toString());
        Set<String> removedCallees = removed.stream().map(DmhReflectiveTargetsTest::callee)
                .collect(Collectors.toSet());
        assertTrue(removedCallees.stream().anyMatch(c -> declaredBy(c, DMH) && c.contains(" allocateInstance(")),
                removed.toString());
        assertTrue(removedCallees.stream().anyMatch(c -> declaredBy(c, DMH) && c.contains(" <init>(")),
                removed.toString());
        assertTrue(removedCallees.stream().anyMatch(c -> declaredBy(c, HOLDER)), removed.toString());
        Set<String> calleesOn = on.stream().map(DmhReflectiveTargetsTest::callee).collect(Collectors.toSet());
        assertTrue(calleesOn.contains(READ_RESOLVE), on.toString());
        assertTrue(calleesOn.contains(OWN_CONSTRUCTOR), on.toString());
    }

    /**
     * A class outside the JDK names DirectMethodHandle (binary name with a
     * nested class, internal name): the rule stands down, on = off.
     */
    @ParameterizedTest
    @ValueSource(strings = {"DmhStandDown", "DmhStandDownInternal"})
    void aReferenceOutsideTheJdkStandsTheRuleDown(String main) {
        Set<String> off = edges(runDmh(main, false));
        Set<String> on = edges(runDmh(main, true));
        assertTrue(on.stream().anyMatch(e -> declaredBy(callee(e), DMH)), on.toString());
        assertTrue(on.stream().anyMatch(e -> declaredBy(callee(e), HOLDER)), on.toString());
        assertEquals(off, on);
    }

    /**
     * The check reads the constants of the classes outside the JDK (the JDK's
     * own DirectMethodHandle names itself), and a class whose class file the
     * frontend released (its IR is built) stands the rule down.
     */
    @Test
    void theStandDownCheckReadsTheClassFilesOutsideTheJdk() {
        Main.buildWorld("-cp", ROOT, "-cp", ROOT + "/" + DIR,
                "--input-classes", "DmhReflective,DmhStandDown," + DMH);
        ClassHierarchy hierarchy = hierarchy();
        JClass own = Objects.requireNonNull(hierarchy.getClass("DmhReflective"));
        JClass standDown = Objects.requireNonNull(hierarchy.getClass("DmhStandDown"));
        JClass dmh = Objects.requireNonNull(hierarchy.getJREClass(DMH));
        assertNull(DmhReflectiveTargets.findReference(Stream.of(own, dmh), DMH));
        String named = DmhReflectiveTargets.findReference(Stream.of(own, standDown), DMH);
        assertTrue(named != null && named.contains("DmhStandDown") && named.contains(HOLDER), String.valueOf(named));
        String other = DmhReflectiveTargets.findReference(Stream.of(own), "java.lang.invoke.SerializedLambda");
        assertTrue(other != null && other.contains("java/lang/invoke/SerializedLambda"), String.valueOf(other));
        Objects.requireNonNull(own.getDeclaredMethod("main")).getIR();
        String released = DmhReflectiveTargets.findReference(Stream.of(own), DMH);
        assertTrue(released != null && released.contains("cannot be read"), String.valueOf(released));
    }

    /**
     * The rule acts on the dispatched target: an override in
     * DirectMethodHandle$Special keeps its edge, also from the Method object
     * of the overridden DirectMethodHandle method; a method Special inherits
     * from DirectMethodHandle loses it.
     */
    @Test
    void onlyTheDispatchedTargetOfDirectMethodHandleIsDropped() {
        String overridden = "<DmhNested: void callOverridden(java.lang.reflect.Method,java.lang.Object,"
                + "java.lang.Object[])>";
        String inherited = "<DmhNested: void callInherited(java.lang.reflect.Method,java.lang.Object,"
                + "java.lang.Object[])>";
        String override = "<DmhNested: void callOverride(java.lang.reflect.Method,java.lang.Object,"
                + "java.lang.Object[])>";
        Set<String> offNested = inMethods(runDmh("DmhNested", false), overridden, inherited, override);
        Set<String> onNested = inMethods(runDmh("DmhNested", true), overridden, inherited, override);
        assertEquals(Set.of(overridden + " -> " + SPECIAL_CHECK, inherited + " -> " + DMH_MEMBER_NAME,
                override + " -> " + SPECIAL_CHECK), offNested);
        assertEquals(Set.of(overridden + " -> " + SPECIAL_CHECK, override + " -> " + SPECIAL_CHECK), onNested);
    }

    /**
     * A class of the world (an application class) in a JDK package name is
     * read like any other.
     */
    @Test
    void aWorldClassInAJdkPackageIsRead() {
        Main.buildWorld("-cp", ROOT, "-cp", ROOT + "/" + DIR, "--input-classes", "sun.dmhfix.DmhSunNamed");
        JClass named = Objects.requireNonNull(hierarchy().getClass("sun.dmhfix.DmhSunNamed"));
        assertTrue(named.isApplication(), named.toString());
        String reference = DmhReflectiveTargets.findReference(Stream.of(named), DMH);
        assertTrue(reference != null && reference.startsWith("sun.dmhfix.DmhSunNamed has the constant"),
                String.valueOf(reference));
    }

    /**
     * The stand-down and the acting rule each log one line.
     */
    @Test
    void theStandDownIsLogged() {
        Main.buildWorld("-cp", ROOT, "-cp", ROOT + "/" + DIR, "--input-classes", "DmhStandDown");
        List<String> down = logOf(() -> assertNull(DmhReflectiveTargets.of(hierarchy())));
        List<String> downLines = down.stream().filter(m -> m.startsWith("reflection-dmh-no-reflective")).toList();
        assertEquals(1, downLines.size(), down.toString());
        String line = downLines.get(0);
        assertTrue(line.startsWith("reflection-dmh-no-reflective stands down: DmhStandDown has the constant")
                && line.contains(HOLDER), line);
        Main.buildWorld("-cp", ROOT, "-cp", ROOT + "/" + DIR, "--input-classes", "DmhReflective");
        List<String> acts = logOf(() -> assertNotNull(DmhReflectiveTargets.of(hierarchy())));
        assertEquals(List.of("reflection-dmh-no-reflective: no class outside the JDK refers to " + DMH),
                acts.stream().filter(m -> m.startsWith("reflection-dmh-no-reflective")).toList());
    }

    @Test
    void theRuleIsRefusedWithSolar() {
        RuntimeException e = assertThrows(RuntimeException.class, () -> Tests.testPTA(false, DIR, "RelayJopt",
                "reflection-inference:solar", OPTION + "true"));
        Throwable t = e;
        while (t.getCause() != null) {
            t = t.getCause();
        }
        assertTrue(String.valueOf(t.getMessage()).contains("reflection-dmh-no-reflective"), String.valueOf(t));
    }

    // ---- the companion stops

    /**
     * A constructor handle of jopt's holder (or a subclass, or of a class the
     * analysis cannot name, or a findConstructor call the analysis does not
     * see) stops the relay with the option: rule on = rule off at its call.
     * Without the option, the relay still holds leak (no change).
     */
    @ParameterizedTest
    @ValueSource(strings = {"RelayJoptHandle", "RelayJoptHandleSub", "RelayJoptHandleUnknown",
            "RelayJoptUnreflect", "RelayJoptSerial", "RelayJoptFindReflective", "RelayJoptLambdaNew",
            "RelayJoptUnreflectUnknown"})
    void aConstructorHandleOfTheHolderStopsTheRelay(String main) {
        Set<String> relayOff = atRelaySite(edges(runRelay(main, false, false)));
        Set<String> optionOff = atRelaySite(edges(runRelay(main, true, false)));
        Set<String> optionOn = atRelaySite(edges(runRelay(main, true, true)));
        assertTrue(relayOff.stream().anyMatch(e -> e.endsWith(" -> " + LEAK)), relayOff.toString());
        assertFalse(optionOff.stream().anyMatch(e -> e.endsWith(" -> " + LEAK)), optionOff.toString());
        assertEquals(relayOff, optionOn);
    }

    /**
     * With the option, relay rules or not, a constructor handle initializes
     * its class, and a maker call on a class the analysis cannot name is
     * reported as an unresolved reflective call (as the
     * Unsafe.allocateInstance of the cut DirectMethodHandle path did);
     * without it, neither.
     */
    @Test
    void aConstructorHandleInitializesItsClassAndReportsAnUnknownOne() {
        PointerAnalysisResult off = runMakers(false);
        Set<String> offReached = reached(off);
        Set<String> offReported = reportedFindConstructors(off);
        PointerAnalysisResult on = runMakers(true);
        Set<String> onReached = reached(on);
        Set<String> onReported = reportedFindConstructors(on);
        assertFalse(offReached.contains(MADE_CLINIT) || offReached.contains(MADE_HIT), offReached.toString());
        assertEquals(Set.of(), offReported);
        assertTrue(onReached.contains(MADE_CLINIT) && onReached.contains(MADE_HIT), onReached.toString());
        assertEquals(Set.of("unknown"), onReported);
    }

    /**
     * Only a REF_newInvokeSpecial constant counts.
     */
    @Test
    void onlyConstructorHandleConstantsAreRead() {
        Main.buildWorld("-cp", ROOT + "/" + DIR, "--input-classes", "joptsimple.internal.ConverterHandles");
        JClass handles = Objects.requireNonNull(hierarchy().getClass("joptsimple.internal.ConverterHandles"));
        JMethod make = Objects.requireNonNull(handles.getDeclaredMethod("make"));
        JMethod other = Objects.requireNonNull(handles.getDeclaredMethod("other"));
        assertEquals(List.of("joptsimple.internal.MethodInvokingValueConverter"),
                names(ConstructorHandleStops.constructorHandleClasses(make.getIR())));
        assertEquals(List.of(), names(ConstructorHandleStops.constructorHandleClasses(other.getIR())));
    }

    // ---- helpers

    private static PointerAnalysisResult runDmh(String main, boolean on) {
        String pta = String.join(";", "implicit-entries:false", "only-app:true",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true",
                OPTION + on,
                PLUGIN);
        Main.main(new String[]{"-cp", ROOT, "-cp", ROOT + "/" + DIR, "-m", main,
                "--input-classes", DMH + "," + HOLDER + "," + DMH + "$Special",
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static PointerAnalysisResult runRelay(String main, boolean relay, boolean on) {
        Tests.testPTA(false, DIR, main,
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                RELAY + relay,
                OPTION + on,
                PLUGIN);
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static PointerAnalysisResult runMakers(boolean on) {
        Tests.testPTA(false, DIR, "DmhMakers",
                "reflection-inference:string-constant",
                OPTION + on);
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static Set<String> reached(PointerAnalysisResult pta) {
        return pta.getCallGraph().reachableMethods()
                .map(JMethod::getSignature)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    /**
     * @return the names of the methods whose findConstructor calls are
     * reported as calls on unknown classes
     */
    private static Set<String> reportedFindConstructors(PointerAnalysisResult pta) {
        Set<Invoke> calls = pta.getResult(UnresolvedReflection.KEY);
        return calls.stream()
                .filter(call -> !call.isDynamic() && call.getMethodRef().getName().equals("findConstructor"))
                .map(call -> call.getContainer().getName())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    /**
     * @return the edges of the call sites in the given methods into
     * DirectMethodHandle, DirectMethodHandle$Special or the fixture
     * DmhNested (the reflective edges; the plain calls of Method.invoke
     * are left out), as "caller -> callee" by signatures
     */
    private static Set<String> inMethods(PointerAnalysisResult pta, String... methods) {
        Set<String> callers = Set.of(methods);
        Set<String> targets = Set.of(DMH, DMH + "$Special", "DmhNested");
        return pta.getCallGraph().edges()
                .filter(e -> callers.contains(e.getCallSite().getContainer().getSignature()))
                .filter(e -> targets.contains(e.getCallee().getDeclaringClass().getName()))
                .map(e -> e.getCallSite().getContainer().getSignature() + " -> " + e.getCallee().getSignature())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    /**
     * @return the messages logged while {@code action} runs
     */
    private static List<String> logOf(Runnable action) {
        List<String> messages = new ArrayList<>();
        Appender appender = new AbstractAppender("DmhStandDownLog", null, null, true,
                Property.EMPTY_ARRAY) {
            @Override
            public void append(LogEvent event) {
                messages.add(event.getMessage().getFormattedMessage());
            }
        };
        appender.start();
        LoggerContext context = (LoggerContext) LogManager.getContext(false);
        context.getConfiguration().getRootLogger().addAppender(appender, Level.INFO, null);
        context.updateLoggers();
        try {
            action.run();
        } finally {
            context.getConfiguration().getRootLogger().removeAppender("DmhStandDownLog");
            context.updateLoggers();
            appender.stop();
        }
        return messages;
    }

    private static Set<String> atRelaySite(Set<String> edges) {
        RelayShape shape = JoptRelay.read(hierarchy());
        Invoke site = Objects.requireNonNull(shape.site(), shape.mismatch());
        String prefix = site + " -> ";
        return edges.stream().filter(e -> e.startsWith(prefix))
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(DmhReflectiveTargetsTest::edge)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static Set<String> callees(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(e -> e.getCallee().getSignature())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static String edge(Edge<Invoke, JMethod> edge) {
        return edge.getCallSite() + " -> " + edge.getCallee().getSignature();
    }

    private static String callee(String edge) {
        return edge.substring(edge.indexOf(" -> ") + 4);
    }

    /**
     * @return the signature of the method that contains the call site of
     * an edge made by {@link #edge(Edge)}
     */
    private static String caller(String edge) {
        return edge.substring(0, edge.indexOf(">[") + 1);
    }

    private static boolean ofDmhOrHolder(String signature) {
        return declaredBy(signature, DMH) || declaredBy(signature, HOLDER);
    }

    private static boolean declaredBy(String signature, String className) {
        return signature.startsWith("<" + className + ": ");
    }

    private static List<String> names(List<JClass> classes) {
        List<String> names = new ArrayList<>();
        classes.forEach(c -> names.add(c.getName()));
        return names;
    }

    private static ClassHierarchy hierarchy() {
        return World.get().getClassHierarchy();
    }
}
