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
import pascal.taie.util.collection.Sets;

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
 * Option {@code reflection-trampoline-invocable} (fixture
 * {@code reflsound/TrampolineDeclared}): the trampoline's Method.invoke
 * gets no target from a Method declared by java.lang.reflect.Method,
 * AccessController or a java.lang.invoke class; a Method declared elsewhere
 * keeps its edges, also to an override in those classes.
 */
class TrampolineInvocableTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String MAIN = "TrampolineDeclared";

    private static final Set<String> DROPPED = Set.of(
            "<java.lang.reflect.Method: java.lang.String getName()>",
            "<java.security.AccessController: java.security.AccessControlContext getContext()>",
            "<java.lang.invoke.MethodHandles: java.lang.invoke.MethodHandles$Lookup lookup()>",
            "<java.lang.invoke.MethodType: java.lang.invoke.MethodType methodType(java.lang.Class)>");

    private static final String METHOD_TYPE_OVERLOAD =
            "<java.lang.invoke.MethodType: java.lang.invoke.MethodType methodType(";

    private static final Set<String> KEPT = Set.of(
            "<java.lang.reflect.AccessibleObject: boolean isAccessible()>",
            "<java.lang.reflect.Method: java.lang.String toString()>",
            "<java.lang.invoke.SerializedLambda: java.lang.String toString()>",
            "<" + MAIN + ": void work()>");

    @Test
    void offTheTrampolineCallsTheRefusedMethods() {
        Set<String> off = calleesOfTrampoline(run("string-constant", false));
        assertTrue(off.containsAll(DROPPED), off::toString);
        assertTrue(off.containsAll(KEPT), off::toString);
    }

    @Test
    void onTheTrampolineCallsOnlyTheMethodsItLetsThrough() {
        Set<String> off = calleesOfTrampoline(run("string-constant", false));
        assumeRuleIsOn();
        Set<String> on = calleesOfTrampoline(run("string-constant", true));
        assertTrue(on.containsAll(KEPT), on::toString);
        assertTrue(on.stream().noneMatch(DROPPED::contains), on::toString);
        // the lookup of methodType by name gives every overload
        Set<String> expected = off.stream()
                .filter(callee -> !DROPPED.contains(callee) && !callee.startsWith(METHOD_TYPE_OVERLOAD))
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        assertEquals(expected, on);
    }

    @Test
    void onKeepsEveryOtherEdge() {
        Set<String> off = edges(run("string-constant", false));
        assumeRuleIsOn();
        Set<String> on = edges(run("string-constant", true));
        assertTrue(off.containsAll(on));
        assertFalse(off.equals(on));
    }

    @Test
    void theOptionNeedsStringConstantInference() {
        assertThrows(ConfigException.class, () -> run("solar", true));
    }

    @Test
    void eachStandDownHasItsReason() {
        run("string-constant", false);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        List<Map<String, String>> pins = TrampolineUnnamed.PINS;
        assertEquals("the world does not read the JDK the analysis runs on",
                TrampolineInvocable.standDownReason(hierarchy, false, pins, new ArrayList<>()));
        assertNull(TrampolineInvocable.of(hierarchy, false, pins));
        List<Map<String, String>> other = List.of(Map.of(
                TrampolineUnnamed.TRAMPOLINE, "0", MethodUtilRelay.UTIL, "0"));
        assertTrue(Objects.requireNonNull(TrampolineInvocable.standDownReason(hierarchy, true, other,
                new ArrayList<>())).startsWith("the class files differ from every pin"));
        assertNull(TrampolineInvocable.of(hierarchy, true, other));
        List<Invoke> sites = new ArrayList<>();
        String reason = TrampolineInvocable.standDownReason(hierarchy, true, pins, sites);
        assumeTrue(reason == null, "not a pinned JDK: " + reason);
        assertEquals(1, sites.size(), sites::toString);
        assertEquals(TrampolineUnnamed.TRAMPOLINE, sites.get(0).getContainer().getDeclaringClass().getName());
        assertNotNull(TrampolineInvocable.of(hierarchy, true, pins));
    }

    /**
     * Skips a test of the rule's effect on a JDK whose class files differ from
     * the pins (the rule stands down there); call after a run.
     */
    private static void assumeRuleIsOn() {
        String reason = TrampolineInvocable.standDownReason(World.get().getClassHierarchy(), true,
                TrampolineUnnamed.PINS, new ArrayList<>());
        assumeTrue(reason == null, "the rule stands down: " + reason);
    }

    private static PointerAnalysisResult run(String inference, boolean on) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:" + inference,
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                TrampolineInvocable.OPTION + ":" + on);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "--input-classes", MethodUtilRelay.UTIL,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return the callees of the trampoline's Method.invoke
     */
    private static Set<String> calleesOfTrampoline(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .filter(e -> TrampolineUnnamed.TRAMPOLINE.equals(
                        e.getCallSite().getContainer().getDeclaringClass().getName())
                        && RelayIr.isCallOf(e.getCallSite(), ClassNames.METHOD, "invoke"))
                .map(e -> e.getCallee().getSignature())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(e -> e.getCallSite() + " -> " + e.getCallee().getSignature())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }
}
