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

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Test;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.pta.DispatchInterfacePlugin;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.net.URI;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * Option {@code reflection-rmi-dispatch-interface-methods} (fixture
 * {@code reflsound/DispatchInterfaceGuarded}, plugin
 * {@link DispatchInterfacePlugin}): the Method.invoke of
 * UnicastServerRef#dispatch gets only public methods declared by an
 * interface, that of LoggingMXBeanAccess#invoke only those of LoggingMXBean;
 * without the option both meet every Method object put into a HashMap, and
 * the static AccessibleObject.setAccessible(AccessibleObject[], boolean) from
 * there opens every member.
 */
class DispatchInterfaceMethodsTest {

    private static final String DIR = "reflsound";

    private static final String MAIN = "DispatchInterfaceGuarded";

    private static final String SWAP = "<java.util.Collections: void swap(java.lang.Object[],int,int)>";

    private static final Set<String> DROPPED = Set.of(
            "<java.lang.reflect.AccessibleObject: void setAccessible(java.lang.reflect.AccessibleObject[],boolean)>",
            "<java.lang.Object: int hashCode()>",
            "<" + MAIN + ": void leak()>");

    private static final String IMPL_RUN = "<" + MAIN + "$Impl: void run()>";

    private static final String SECRET = "<" + MAIN + "$Hidden: void secret()>";

    @Test
    void offBothSitesMeetEveryMapValueAndOpenEveryMember() {
        PointerAnalysisResult off = run("string-constant", false);
        Set<String> rmi = calleesAt(off, DispatchInterfaceMethods.RMI);
        Set<String> logging = calleesAt(off, DispatchInterfaceMethods.LOGGING);
        assertTrue(rmi.containsAll(DROPPED), rmi::toString);
        assertTrue(rmi.contains(SECRET), rmi::toString);
        assertTrue(rmi.contains(IMPL_RUN), rmi::toString);
        assertTrue(logging.containsAll(DROPPED), logging::toString);
        assertTrue(hasLoggerNames(logging), logging::toString);
        assertTrue(mainCalls(off, SWAP), "off: setAccessible from a JDK caller opens every member");
    }

    @Test
    void onBothSitesGetOnlyPublicMethodsOfTheirInterfaces() {
        PointerAnalysisResult offResult = run("string-constant", false);
        Set<String> offRmi = calleesAt(offResult, DispatchInterfaceMethods.RMI);
        Set<String> offLogging = calleesAt(offResult, DispatchInterfaceMethods.LOGGING);
        PointerAnalysisResult result = run("string-constant", true);
        assumeRulesAreOn();
        Set<String> rmi = calleesAt(result, DispatchInterfaceMethods.RMI);
        Set<String> logging = calleesAt(result, DispatchInterfaceMethods.LOGGING);
        // the public methods of the interfaces Impl implements, Object's hashCode
        // and toString (an interface may redeclare them); Object.equals dispatches
        // to Impl.equals
        assertEquals(Set.of(IMPL_RUN, "<" + MAIN + "$Service: void make()>", "<" + MAIN + "$Service: void ping()>",
                "<" + MAIN + "$Impl: void base()>", "<" + MAIN + "$Impl: boolean equals(java.lang.Object)>",
                "<java.lang.Object: int hashCode()>", "<java.lang.Object: java.lang.String toString()>"), rmi);
        assertTrue(offRmi.containsAll(rmi), offRmi::toString);
        // the implementations of the methods of LoggingMXBean, no other off callee
        Set<String> intf = Objects.requireNonNull(
                World.get().getClassHierarchy().getClass("java.util.logging.LoggingMXBean"))
                .getDeclaredMethods().stream()
                .map(m -> m.getSubsignature().toString())
                .collect(Collectors.toSet());
        assertEquals(offLogging.stream()
                .filter(c -> !c.startsWith("<" + ClassNames.OBJECT + ":")
                        && intf.contains(c.substring(c.indexOf(": ") + 2, c.length() - 1)))
                .collect(Collectors.toSet()), logging);
        assertTrue(hasLoggerNames(logging), logging::toString);
        assertFalse(mainCalls(result, SWAP), "on: nothing opens swap, and main may not call it");
    }

    @Test
    void eachSiteDropsByItsOwnInterfaces() {
        run("string-constant", false);
        assumeRulesAreOn();
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        DispatchInterfaceMethods rule = DispatchInterfaceMethods.of(hierarchy, true,
                List.of(DispatchInterfaceMethods.RMI, DispatchInterfaceMethods.LOGGING),
                DispatchInterfaceMethodsTest::currentJreDigest);
        assertNotNull(rule);
        assertEquals(2, rule.guarded().size());
        Invoke rmiSite = rule.guarded().get(0).site();
        Invoke loggingSite = rule.guarded().get(1).site();
        JMethod run = method("<java.lang.Runnable: void run()>");
        JMethod loggerNames = method("<java.util.logging.LoggingMXBean: java.util.List getLoggerNames()>");
        JMethod hashCode = method("<java.lang.Object: int hashCode()>");
        assertFalse(rule.drops(rmiSite, run));
        assertFalse(rule.drops(rmiSite, loggerNames));
        assertFalse(rule.drops(rmiSite, hashCode), "an interface may redeclare hashCode");
        assertTrue(rule.drops(rmiSite, method("<java.lang.Object: java.lang.Class getClass()>")), "final");
        assertFalse(rule.drops(rmiSite, method("<" + MAIN + "$Service: void make()>")), "static");
        assertFalse(rule.drops(rmiSite, method("<" + MAIN + "$Service: void ping()>")), "default");
        assertFalse(rule.drops(rmiSite, method("<" + MAIN + "$Base: void base()>")), "a superinterface");
        assertTrue(rule.drops(rmiSite, method(SECRET)), "a private method of an interface");
        assertTrue(rule.drops(loggingSite, run));
        assertFalse(rule.drops(loggingSite, loggerNames));
        assertTrue(rule.drops(loggingSite, hashCode));
        Invoke other = mainMethodInvoke();
        assertFalse(rule.drops(other, hashCode), "main's own Method.invoke is no guarded site");
    }

    @Test
    void theOptionNeedsStringConstantInference() {
        assertThrows(ConfigException.class, () -> run("solar", true));
    }

    @Test
    void eachStandDownHasItsReason() {
        run("string-constant", false);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        DispatchInterfaceMethods.Spec rmi = DispatchInterfaceMethods.RMI;
        DispatchInterfaceMethods.Digest pinned = (module, name) -> Objects.requireNonNull(
                DispatchInterfaceMethods.RMI.builds().get(0).getOrDefault(name,
                        DispatchInterfaceMethods.LOGGING.builds().get(0).get(name)), name);
        assertEquals("the world does not read the JDK the analysis runs on",
                DispatchInterfaceMethods.standDownReason(hierarchy, false, rmi, pinned, new ArrayList<>()));
        assertNull(DispatchInterfaceMethods.of(hierarchy, false, List.of(rmi), pinned));
        assertEquals("the class file of sun.rmi.server.UnicastServerRef differs from every pin: 0",
                DispatchInterfaceMethods.standDownReason(hierarchy, true, rmi, (m, n) -> "0", new ArrayList<>()));
        assertEquals("the class file of sun.rmi.server.WeakClassHashMap$ValueCell differs from every pin: 0",
                DispatchInterfaceMethods.standDownReason(hierarchy, true, rmi,
                        (m, n) -> n.endsWith("$ValueCell") ? "0" : pinned.of(m, n), new ArrayList<>()));
        assertTrue(Objects.requireNonNull(DispatchInterfaceMethods.standDownReason(hierarchy, true, rmi,
                (m, n) -> n.endsWith("$ValueCell") ? rmi.builds().get(1).get(n) : pinned.of(m, n),
                new ArrayList<>())).startsWith("the class files are not all of one pinned JDK build: "),
                "a class file of another pinned build");
        assertTrue(Objects.requireNonNull(DispatchInterfaceMethods.standDownReason(hierarchy, true, rmi,
                (m, n) -> {
                    throw new IOException("unreadable");
                }, new ArrayList<>())).endsWith("cannot be read from jrt:/: unreadable"));
        DispatchInterfaceMethods.Spec notInterface = new DispatchInterfaceMethods.Spec(
                rmi.module(), rmi.owner(), rmi.method(), rmi.field(), ClassNames.OBJECT, rmi.builds());
        assertEquals("java.lang.Object is no interface of the world",
                DispatchInterfaceMethods.standDownReason(hierarchy, true, notInterface, pinned, new ArrayList<>()));
        List<DispatchInterfaceMethods.Guarded> on = new ArrayList<>();
        assertNull(DispatchInterfaceMethods.standDownReason(hierarchy, true, rmi, pinned, on),
                "the IR of the tests' JDK has the shape");
        assertNull(DispatchInterfaceMethods.standDownReason(hierarchy, true,
                DispatchInterfaceMethods.LOGGING, pinned, on), "the IR of the tests' JDK has the shape");
        assertEquals(2, on.size(), on::toString);
        assertEquals("dispatch", on.get(0).site().getContainer().getName());
        assertEquals(rmi.owner(), on.get(0).site().getContainer().getDeclaringClass().getName());
        assertNull(on.get(0).declarers());
        assertEquals(DispatchInterfaceMethods.LOGGING.owner(),
                on.get(1).site().getContainer().getDeclaringClass().getName());
        assertEquals(Set.of("java.util.logging.LoggingMXBean"), names(on.get(1).declarers()));
        for (DispatchInterfaceMethods.Guarded g : on) {
            assertTrue(RelayIr.isCallOf(g.site(), ClassNames.METHOD, "invoke"), g.site()::toString);
        }
        DispatchInterfaceMethods one = DispatchInterfaceMethods.of(hierarchy, true,
                List.of(rmi, notInterface), pinned);
        assertNotNull(one, "a site that stands down leaves the other on");
        assertEquals(1, one.guarded().size());
    }

    @Test
    void theShapeIsReadFromTheIr() {
        Tests.testPTA(false, DIR, "DispatchInterfaceShapes");
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        List<DispatchInterfaceMethods.Guarded> on = new ArrayList<>();
        assertNull(DispatchInterfaceMethods.standDownReason(hierarchy, true, shape("ShapeMatch", null),
                (m, n) -> "", on));
        assertEquals(1, on.size());
        assertNull(DispatchInterfaceMethods.standDownReason(hierarchy, true,
                shape("ShapeMatch", "java.lang.Runnable"), (m, n) -> "", on));
        assertEquals(Set.of("java.lang.Runnable"), names(on.get(1).declarers()));
        assertNull(DispatchInterfaceMethods.standDownReason(hierarchy, true,
                shape("ShapeMatch", "java.util.List"), (m, n) -> "", on));
        assertTrue(names(on.get(2).declarers()).containsAll(
                Set.of("java.util.List", "java.util.Collection", "java.lang.Iterable")), on.get(2)::toString);
        DispatchInterfaceMethods bounded = DispatchInterfaceMethods.of(hierarchy, true,
                List.of(shape("ShapeMatch", "java.util.List")), (m, n) -> "");
        assertNotNull(bounded);
        Invoke boundedSite = bounded.guarded().get(0).site();
        assertFalse(bounded.drops(boundedSite, method("<java.util.Collection: int size()>")), "a superinterface");
        assertFalse(bounded.drops(boundedSite, method("<java.lang.Object: boolean equals(java.lang.Object)>")),
                "List redeclares equals");
        assertTrue(bounded.drops(boundedSite, method("<java.lang.Runnable: void run()>")));
        assertTrue(bounded.drops(boundedSite, method("<java.lang.Object: java.lang.String toString()>")),
                "List does not redeclare toString");
        assertEquals("field methods is written outside of ShapeForeign:"
                        + " <ShapeForeignWriter: void write(ShapeForeign)>",
                DispatchInterfaceMethods.standDownReason(hierarchy, true, shape("ShapeForeign", null),
                        (m, n) -> "", new ArrayList<>()));
        assertEquals("no instance field methods of type java.util.Map that is neither public nor protected",
                DispatchInterfaceMethods.standDownReason(hierarchy, true, shape("ShapePublicField", null),
                        (m, n) -> "", new ArrayList<>()));
        for (String owner : List.of("ShapeTwoInvokes", "ShapeLocalMap")) {
            assertEquals(owner + "#java.lang.Object call(java.lang.String) has no single Method.invoke"
                            + " on what Map.get of field methods of this returns",
                    DispatchInterfaceMethods.standDownReason(hierarchy, true, shape(owner, null),
                            (m, n) -> "", new ArrayList<>()), owner);
        }
        assertEquals("NoSuchClass is not in the world",
                DispatchInterfaceMethods.standDownReason(hierarchy, true, shape("NoSuchClass", null),
                        (m, n) -> "", new ArrayList<>()));
        assertNull(DispatchInterfaceMethods.of(hierarchy, true, List.of(shape("NoSuchClass", null)), (m, n) -> ""),
                "a site without its class gives no rule");
        assertNotNull(DispatchInterfaceMethods.of(hierarchy, true,
                List.of(shape("NoSuchClass", null), shape("ShapeMatch", null)), (m, n) -> ""));
    }

    @Test
    void theTestsJdkHasPinnedClassFiles() {
        run("string-constant", false);
        assumeTrue(isPinnedJdk(), "pins only for JDK 25.0.5 and 17.0.21: " + Runtime.version());
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        for (DispatchInterfaceMethods.Spec spec
                : List.of(DispatchInterfaceMethods.RMI, DispatchInterfaceMethods.LOGGING)) {
            assertNull(DispatchInterfaceMethods.standDownReason(hierarchy, true, spec,
                    DispatchInterfaceMethodsTest::currentJreDigest, new ArrayList<>()),
                    "this JRE: " + Runtime.version());
        }
    }

    private static DispatchInterfaceMethods.Spec shape(String owner, @Nullable String bound) {
        return new DispatchInterfaceMethods.Spec("none", owner, "java.lang.Object call(java.lang.String)",
                "methods", bound, List.of(Map.of()));
    }

    private static Set<String> names(@Nullable Set<JClass> classes) {
        return Objects.requireNonNull(classes).stream().map(JClass::getName).collect(Collectors.toSet());
    }

    /**
     * Skips a test of the rule's effect on a JDK whose class files differ
     * from the pins (the sites stand down there); call after a run.
     */
    private static void assumeRulesAreOn() {
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        for (DispatchInterfaceMethods.Spec spec
                : List.of(DispatchInterfaceMethods.RMI, DispatchInterfaceMethods.LOGGING)) {
            String reason = DispatchInterfaceMethods.standDownReason(hierarchy, true, spec,
                    DispatchInterfaceMethodsTest::currentJreDigest, new ArrayList<>());
            assumeTrue(reason == null, "the rule stands down: " + reason);
        }
    }

    private static boolean isPinnedJdk() {
        Runtime.Version v = Runtime.version();
        return (v.feature() == 17 && v.update() == 21) || (v.feature() == 25 && v.update() == 5);
    }

    private static String currentJreDigest(String module, String className) throws IOException {
        String file = "/modules/" + module + "/" + className.replace('.', '/') + ".class";
        return RelayHoldersOwnNew.sha256(Files.readAllBytes(
                FileSystems.getFileSystem(URI.create("jrt:/")).getPath(file)));
    }

    private static PointerAnalysisResult run(String inference, boolean on) {
        Tests.testPTA(false, DIR, MAIN, "only-app:false",
                "reflection-members:true",
                "reflection-inference:" + inference,
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                "reflection-encapsulated-methods:jdk-rules",
                "reflection-encapsulated-fields-jdk-rules:true",
                DispatchInterfaceMethods.OPTION + ":" + on,
                "plugins:[" + DispatchInterfacePlugin.class.getName() + "]");
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static boolean hasLoggerNames(Set<String> callees) {
        return callees.stream().anyMatch(c -> c.endsWith(": java.util.List getLoggerNames()>"));
    }

    /**
     * @return the callees of the reflective edges of the Method.invoke in the
     * method of {@code spec} (not the call edge to Method.invoke itself)
     */
    private static Set<String> calleesAt(PointerAnalysisResult pta, DispatchInterfaceMethods.Spec spec) {
        return pta.getCallGraph().edges()
                .filter(e -> spec.owner().equals(e.getCallSite().getContainer().getDeclaringClass().getName())
                        && spec.method().equals(e.getCallSite().getContainer().getSubsignature().toString())
                        && RelayIr.isCallOf(e.getCallSite(), ClassNames.METHOD, "invoke")
                        && e.getKind() == CallKind.OTHER)
                .map(e -> e.getCallee().getSignature())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    /**
     * @return whether a Method.invoke of main has a call edge to {@code callee}
     */
    private static boolean mainCalls(PointerAnalysisResult pta, String callee) {
        return pta.getCallGraph().edges()
                .anyMatch(e -> MAIN.equals(e.getCallSite().getContainer().getDeclaringClass().getName())
                        && RelayIr.isCallOf(e.getCallSite(), ClassNames.METHOD, "invoke")
                        && e.getCallee().getSignature().equals(callee));
    }

    private static Invoke mainMethodInvoke() {
        JMethod main = method("<" + MAIN + ": void main(java.lang.String[])>");
        return RelayIr.calls(main.getIR(), ClassNames.METHOD, "invoke").get(0);
    }

    private static JMethod method(String signature) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getMethod(signature), signature);
    }
}
