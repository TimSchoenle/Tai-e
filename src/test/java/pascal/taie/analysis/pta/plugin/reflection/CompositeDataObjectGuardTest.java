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
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.net.URI;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;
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
 * Option {@code reflection-composite-data-object-guard} (fixture
 * {@code reflsound/CompositeDataGuarded}): the Method.invoke of
 * CompositeDataInvocationHandler#invoke gets only Methods declared by
 * java.lang.Object; without the option the static
 * AccessibleObject.setAccessible(AccessibleObject[], boolean) reaches it and
 * opens every member.
 */
class CompositeDataObjectGuardTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String MAIN = "CompositeDataGuarded";

    private static final String SHAPES = "CompositeDataShapes";

    private static final String CHECKS_ON = "reflection-encapsulated-methods:jdk-rules;"
            + "reflection-encapsulated-fields-jdk-rules:true";

    private static final String SWAP = "<java.util.Collections: void swap(java.lang.Object[],int,int)>";

    private static final String GET_COMPOSITE_DATA = "<" + CompositeDataObjectGuard.HANDLER
            + ": javax.management.openmbean.CompositeData getCompositeData()>";

    private static final Set<String> DROPPED = Set.of(
            "<java.lang.reflect.AccessibleObject: void setAccessible(java.lang.reflect.AccessibleObject[],boolean)>",
            GET_COMPOSITE_DATA);

    private static final Set<String> KEPT = Set.of(
            "<java.lang.Object: int hashCode()>",
            "<java.lang.Object: java.lang.Class getClass()>");

    @Test
    void offTheHandlerCallsEveryMethodAndOpensEveryMember() {
        PointerAnalysisResult off = run("string-constant", false);
        Set<String> callees = calleesOfHandler(off);
        assertTrue(callees.containsAll(DROPPED), callees::toString);
        assertTrue(callees.containsAll(KEPT), callees::toString);
        assertTrue(reaches(off, SWAP), "off: setAccessible from the JDK handler opens every member");
    }

    @Test
    void onTheHandlerCallsOnlyObjectMethods() {
        Set<String> off = calleesOfHandler(run("string-constant", false));
        PointerAnalysisResult result = run("string-constant", true);
        assumeRuleIsOn();
        Set<String> on = calleesOfHandler(result);
        assertTrue(on.containsAll(KEPT), on::toString);
        assertTrue(on.stream().noneMatch(DROPPED::contains), on::toString);
        Set<String> expected = off.stream()
                .filter(callee -> !DROPPED.contains(callee))
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        assertEquals(expected, on);
        assertFalse(reaches(result, SWAP), "on: nothing opens swap, and main may not call it");
        assertTrue(mainCalls(result, GET_COMPOSITE_DATA), "on: main's own Method.invoke is no guarded site");
    }

    @Test
    void theOptionNeedsStringConstantInference() {
        assertThrows(ConfigException.class, () -> run("solar", true));
    }

    @Test
    void eachStandDownHasItsReason() {
        run("string-constant", false);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        List<String> pins = CompositeDataObjectGuard.PINS;
        CompositeDataObjectGuard.Digest pinned = name -> pins.get(0);
        assertEquals("the world does not read the JDK the analysis runs on",
                CompositeDataObjectGuard.standDownReason(hierarchy, false, pins, pinned, new ArrayList<>()));
        assertNull(CompositeDataObjectGuard.of(hierarchy, false, pins, pinned));
        assertEquals("the class file differs from every pin: 0",
                CompositeDataObjectGuard.standDownReason(hierarchy, true, pins, name -> "0", new ArrayList<>()));
        assertNull(CompositeDataObjectGuard.of(hierarchy, true, pins, name -> "0"));
        assertTrue(Objects.requireNonNull(CompositeDataObjectGuard.standDownReason(hierarchy, true, pins,
                name -> {
                    throw new IOException("unreadable");
                }, new ArrayList<>())).endsWith("cannot be read from jrt:/: unreadable"));
        assumeTrue(isPinnedDigest(), "the class file of this JRE has no pin: " + Runtime.version());
        List<Invoke> sites = new ArrayList<>();
        assertNull(CompositeDataObjectGuard.standDownReason(hierarchy, true, pins, pinned, sites),
                "the IR of the tests' JDK has the shape");
        assertEquals(1, sites.size(), sites::toString);
        Invoke site = sites.get(0);
        assertEquals(CompositeDataObjectGuard.HANDLER, site.getContainer().getDeclaringClass().getName());
        assertTrue(RelayIr.isCallOf(site, ClassNames.METHOD, "invoke"), site::toString);
        assertNotNull(CompositeDataObjectGuard.of(hierarchy, true, pins, pinned));
    }

    @Test
    void theTestsJdkHasAPinnedClassFile() {
        run("string-constant", false);
        assumeTrue(isPinnedJdk(),
                "pins only for Eclipse Adoptium 17.0.21 and 25.0.5: " + Runtime.version());
        assertNull(CompositeDataObjectGuard.standDownReason(World.get().getClassHierarchy(), true,
                CompositeDataObjectGuard.PINS, CompositeDataObjectGuardTest::currentJreDigest, new ArrayList<>()),
                "this JRE: " + Runtime.version());
    }

    @Test
    void theShapeCheckRefusesEachBrokenPart() {
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN, "--input-classes", SHAPES,
                "-a", PointerAnalysis.ID + "=implicit-entries:false;only-app:false"});
        JClass shapes = Objects.requireNonNull(World.get().getClassHierarchy().getClass(SHAPES), SHAPES);
        String params = "(java.lang.Object,java.lang.reflect.Method,java.lang.Object[])";
        Invoke guarded = CompositeDataObjectGuard.siteOf(shape(shapes, "guarded" + params));
        assertNotNull(guarded, "the shape");
        assertTrue(RelayIr.isCallOf(guarded, ClassNames.METHOD, "invoke"), guarded::toString);
        for (String broken : List.of("reassigned", "checkAfter", "twoChecks", "twoInvokes", "otherReceiver",
                "noCheck")) {
            assertNull(CompositeDataObjectGuard.siteOf(shape(shapes, broken + params)), broken);
        }
        assertNull(CompositeDataObjectGuard.siteOf(
                shape(shapes, "twoParams(java.lang.reflect.Method,java.lang.Object[])")), "twoParams");
    }

    private static JMethod shape(JClass shapes, String nameAndParams) {
        return Objects.requireNonNull(shapes.getDeclaredMethod(
                Subsignature.get("java.lang.Object " + nameAndParams)), nameAndParams);
    }

    /**
     * @return whether the class file of the JRE the tests run on has a pin
     */
    private static boolean isPinnedDigest() {
        try {
            return CompositeDataObjectGuard.PINS.contains(currentJreDigest(CompositeDataObjectGuard.HANDLER));
        } catch (IOException e) {
            // an unreadable class file has no pin: the caller skips its test
            return false;
        }
    }

    /**
     * Skips a test of the rule's effect on a JDK whose class file differs from
     * the pins (the rule stands down there); call after a run.
     */
    private static void assumeRuleIsOn() {
        String reason = CompositeDataObjectGuard.standDownReason(World.get().getClassHierarchy(), true,
                CompositeDataObjectGuard.PINS, CompositeDataObjectGuardTest::currentJreDigest, new ArrayList<>());
        assumeTrue(reason == null, "the rule stands down: " + reason);
    }

    /**
     * @return whether the tests run on a JDK build whose class file was pinned
     * (Eclipse Adoptium 17.0.21 or 25.0.5)
     */
    private static boolean isPinnedJdk() {
        Runtime.Version v = Runtime.version();
        return "Eclipse Adoptium".equals(System.getProperty("java.vendor"))
                && ((v.feature() == 17 && v.update() == 21) || (v.feature() == 25 && v.update() == 5));
    }

    private static String currentJreDigest(String className) throws IOException {
        String file = "/modules/java.management/" + className.replace('.', '/') + ".class";
        return RelayHoldersOwnNew.sha256(Files.readAllBytes(
                FileSystems.getFileSystem(URI.create("jrt:/")).getPath(file)));
    }

    private static PointerAnalysisResult run(String inference, boolean on) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:" + inference,
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                CHECKS_ON,
                CompositeDataObjectGuard.OPTION + ":" + on);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return the callees of the handler's Method.invoke
     */
    private static Set<String> calleesOfHandler(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .filter(e -> CompositeDataObjectGuard.HANDLER.equals(
                        e.getCallSite().getContainer().getDeclaringClass().getName())
                        && RelayIr.isCallOf(e.getCallSite(), ClassNames.METHOD, "invoke"))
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

    private static boolean reaches(PointerAnalysisResult pta, String callee) {
        return pta.getCallGraph().reachableMethods()
                .anyMatch(m -> m.getSignature().equals(callee));
    }
}
