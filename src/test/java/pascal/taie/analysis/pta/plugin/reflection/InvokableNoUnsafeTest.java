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
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.util.collection.Sets;

import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code premise-invokable-no-unsafe} (fixture
 * {@code invokable/InvokableUnsafe}, with a stand-in of Guava's Invokable):
 * the Method.invoke of Invokable$MethodInvokable#invokeInternal gets no
 * target declared by the Unsafe classes or AtomicReferenceFieldUpdater (or a
 * subclass); its other targets and every other Method.invoke keep their edges.
 */
class InvokableNoUnsafeTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/invokable";

    private static final String MAIN = "InvokableUnsafe";

    private static final String OTHER_SHAPE = MAIN + "$OtherShape";

    private static final Set<String> DROPPED = Set.of(
            "<sun.misc.Unsafe: sun.misc.Unsafe getUnsafe()>",
            "<jdk.internal.misc.Unsafe: jdk.internal.misc.Unsafe getUnsafe()>",
            "<java.util.concurrent.atomic.AtomicReferenceFieldUpdater$AtomicReferenceFieldUpdaterImpl:"
                    + " java.lang.Object get(java.lang.Object)>");

    private static final Set<String> KEPT = Set.of(
            "<java.lang.Object: java.lang.String toString()>",
            "<" + MAIN + ": void work()>");

    @Test
    void offInvokeInternalCallsTheUnsafeAndUpdaterMethods() {
        Set<String> off = calleesOf(run("string-constant", false), InvokableNoUnsafe.METHOD_INVOKABLE);
        assertTrue(off.containsAll(DROPPED), off::toString);
        assertTrue(off.containsAll(KEPT), off::toString);
    }

    @Test
    void onInvokeInternalCallsNoneOfThem() {
        Set<String> off = calleesOf(run("string-constant", false), InvokableNoUnsafe.METHOD_INVOKABLE);
        Set<String> expected = off.stream()
                .filter(callee -> !isExcluded(callee))
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        Set<String> on = calleesOf(run("string-constant", true), InvokableNoUnsafe.METHOD_INVOKABLE);
        assertTrue(on.stream().noneMatch(InvokableNoUnsafeTest::isExcluded), on::toString);
        assertTrue(on.containsAll(KEPT), on::toString);
        assertEquals(expected, on);
    }

    @Test
    void onAnotherMethodInvokeKeepsTheUnsafeAndUpdaterMethods() {
        Set<String> on = calleesOf(run("string-constant", true), MAIN);
        assertTrue(on.containsAll(DROPPED), on::toString);
        assertTrue(on.containsAll(KEPT), on::toString);
    }

    @Test
    void anotherMethodInvokeHasTheSameCalleesOnAndOff() {
        Set<String> off = calleesOf(run("string-constant", false), MAIN);
        Set<String> on = calleesOf(run("string-constant", true), MAIN);
        assertTrue(on.stream().anyMatch(InvokableNoUnsafeTest::isExcluded), on::toString);
        assertEquals(off, on);
    }

    @Test
    void onKeepsEveryOtherEdge() {
        Set<String> off = edges(run("string-constant", false));
        Set<String> on = edges(run("string-constant", true));
        assertTrue(off.containsAll(on));
        assertFalse(off.equals(on));
    }

    @Test
    void theOptionNeedsStringConstantInference() {
        assertThrows(ConfigException.class, () -> run("solar", true));
    }

    @Test
    void anotherShapeOrNoClassStandsDown() {
        run("string-constant", false);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        assertNull(InvokableNoUnsafe.of(hierarchy, "com.google.common.reflect.NoSuchInvokable"));
        assertNull(InvokableNoUnsafe.of(hierarchy, OTHER_SHAPE));
        assertNotNull(InvokableNoUnsafe.of(hierarchy, InvokableNoUnsafe.METHOD_INVOKABLE));
    }

    private static boolean isExcluded(String callee) {
        return callee.startsWith("<sun.misc.Unsafe:")
                || callee.startsWith("<jdk.internal.misc.Unsafe:")
                || callee.startsWith("<java.util.concurrent.atomic.AtomicReferenceFieldUpdater");
    }

    private static PointerAnalysisResult run(String inference, boolean premise) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:" + inference,
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                InvokableNoUnsafe.OPTION + ":" + premise);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "--input-classes", OTHER_SHAPE,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return the callees of the Method.invoke call sites in class {@code container}
     */
    private static Set<String> calleesOf(PointerAnalysisResult pta, String container) {
        return pta.getCallGraph().edges()
                .filter(e -> container.equals(e.getCallSite().getContainer().getDeclaringClass().getName())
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
