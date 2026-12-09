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
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Sets;

import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code premise-trampoline-no-unsafe} (fixture
 * {@code reflsound/TrampolineUnsafe}): the Method.invoke of MethodUtil's
 * bounce and of the trampoline get no target declared by the Unsafe classes
 * or AtomicReferenceFieldUpdater (or a subclass), with the trampoline bounce
 * and relay options on or off; their other targets keep their edges.
 */
class TrampolineNoUnsafeTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String MAIN = "TrampolineUnsafe";

    private static final String TRAMPOLINE = "sun.reflect.misc.Trampoline";

    private static final Set<String> CONTAINERS = Set.of(TRAMPOLINE, MethodUtilRelay.UTIL);

    private static final Set<String> DROPPED = Set.of(
            "<sun.misc.Unsafe: sun.misc.Unsafe getUnsafe()>",
            "<jdk.internal.misc.Unsafe: jdk.internal.misc.Unsafe getUnsafe()>",
            "<java.util.concurrent.atomic.AtomicReferenceFieldUpdater$AtomicReferenceFieldUpdaterImpl:"
                    + " java.lang.Object get(java.lang.Object)>");

    private static final Set<String> KEPT = Set.of(
            "<java.lang.Object: java.lang.String toString()>",
            "<" + MAIN + ": void work()>");

    @Test
    void offTheTrampolineCallsTheUnsafeAndUpdaterMethods() {
        Set<String> off = calleesOfSites(run("string-constant", false, false, false));
        assertTrue(off.containsAll(DROPPED), off::toString);
        assertTrue(off.containsAll(KEPT), off::toString);
    }

    @Test
    void onTheTrampolineCallsNoneOfThemInEveryMode() {
        Set<String> off = calleesOfSites(run("string-constant", false, false, false));
        Set<String> expected = off.stream()
                .filter(callee -> !isExcluded(callee))
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        for (boolean bounce : new boolean[]{false, true}) {
            for (boolean relay : new boolean[]{false, true}) {
                PointerAnalysisResult pta = run("string-constant", true, bounce, relay);
                Set<String> on = calleesOfSites(pta);
                String mode = "bounce " + bounce + " relay " + relay + ": " + on;
                assertTrue(on.stream().noneMatch(TrampolineNoUnsafeTest::isExcluded), mode);
                assertTrue(on.containsAll(KEPT), mode);
                if (!bounce && !relay) {
                    assertEquals(expected, on, mode);
                }
            }
        }
    }

    @Test
    void onKeepsEveryOtherEdge() {
        Set<String> off = edges(run("string-constant", false, false, false));
        Set<String> on = edges(run("string-constant", true, false, false));
        assertTrue(off.containsAll(on));
        assertFalse(off.equals(on));
    }

    @Test
    void theOptionNeedsStringConstantInference() {
        assertThrows(ConfigException.class, () -> run("solar", true, false, false));
    }

    @Test
    void anotherShapeStandsDown() {
        run("string-constant", false, false, false);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        assertNull(TrampolineNoUnsafe.of(hierarchy, RelayShape.mismatch(MethodUtilRelay.RELAY, "test")));
        RelayShape shape = MethodUtilRelay.read(hierarchy);
        Invoke bounce = Objects.requireNonNull(shape.site());
        JMethod work = Objects.requireNonNull(hierarchy.getMethod("<" + MAIN + ": void work()>"));
        // a trampoline target without one Method.invoke on its parameter 0
        assertNull(TrampolineNoUnsafe.of(hierarchy, RelayShape.match(MethodUtilRelay.RELAY, bounce, Set.of(work))));
        assertTrue(TrampolineNoUnsafe.of(hierarchy, shape) != null);
    }

    private static boolean isExcluded(String callee) {
        return callee.startsWith("<sun.misc.Unsafe:")
                || callee.startsWith("<jdk.internal.misc.Unsafe:")
                || callee.startsWith("<java.util.concurrent.atomic.AtomicReferenceFieldUpdater");
    }

    private static PointerAnalysisResult run(String inference, boolean premise, boolean bounce, boolean relay) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:" + inference,
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                "reflection-trampoline-bounce:" + bounce,
                "reflection-relay-targets:" + relay,
                TrampolineNoUnsafe.OPTION + ":" + premise);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "--input-classes", MethodUtilRelay.UTIL,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return the callees of the Method.invoke call sites in MethodUtil and the trampoline
     */
    private static Set<String> calleesOfSites(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .filter(e -> CONTAINERS.contains(e.getCallSite().getContainer().getDeclaringClass().getName())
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
