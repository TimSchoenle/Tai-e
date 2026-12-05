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

import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-trampoline-bounce} (fixture
 * {@code reflsound/RelayTrampolineDirect}): only MethodUtil's bounce enters
 * the trampoline's {@code invoke}, so a Method that only another reflective
 * call passes to it is not called.
 */
class TrampolineBounceTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String MAIN = "RelayTrampolineDirect";

    private static final String TRAMPOLINE_INVOKE = "<sun.reflect.misc.Trampoline: java.lang.Object invoke("
            + "java.lang.reflect.Method,java.lang.Object,java.lang.Object[])>";

    private static final String WORK = "<" + MAIN + ": void work()>";

    private static final String SNEAK = "<" + MAIN + ": void sneak()>";

    @Test
    void onlyTheBounceEntersTheTrampoline() {
        Set<String> off = edges(run("string-constant", false));
        Set<String> on = edges(run("string-constant", true));
        Invoke bounce = Objects.requireNonNull(MethodUtilRelay.read(World.get().getClassHierarchy()).site());
        Set<String> intoTrampolineOff = callSitesOf(off, TRAMPOLINE_INVOKE);
        Set<String> intoTrampolineOn = callSitesOf(on, TRAMPOLINE_INVOKE);
        assertEquals(2, intoTrampolineOff.size(), intoTrampolineOff::toString);
        assertEquals(Set.of(bounce.toString()), intoTrampolineOn);
        assertTrue(off.containsAll(on));
    }

    @Test
    void whatOnlyAnotherCallPassesToTheTrampolineIsNotCalled() {
        Set<String> off = callees(run("string-constant", false));
        Set<String> on = callees(run("string-constant", true));
        assertTrue(off.contains(SNEAK), off::toString);
        assertTrue(off.contains(WORK), off::toString);
        assertFalse(on.contains(SNEAK), on::toString);
        assertTrue(on.contains(WORK), on::toString);
    }

    @Test
    void theOptionNeedsStringConstantInference() {
        assertThrows(ConfigException.class, () -> run("solar", true));
    }

    @Test
    void anotherShapeIsOff() {
        RelayShape mismatch = RelayShape.mismatch(MethodUtilRelay.RELAY, "test");
        assertEquals(null, TrampolineBounce.of(mismatch));
    }

    private static PointerAnalysisResult run(String inference, boolean bounce) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:" + inference,
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                "reflection-trampoline-bounce:" + bounce);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "--input-classes", MethodUtilRelay.UTIL,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(e -> e.getCallSite() + " -> " + e.getCallee().getSignature())
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static Set<String> callSitesOf(Set<String> edges, String callee) {
        String suffix = " -> " + callee;
        return edges.stream()
                .filter(e -> e.endsWith(suffix))
                .map(e -> e.substring(0, e.length() - suffix.length()))
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static Set<String> callees(PointerAnalysisResult pta) {
        return pta.getCallGraph().reachableMethods()
                .map(m -> m.getSignature())
                .collect(Collectors.toCollection(TreeSet::new));
    }
}
