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

package pascal.taie.analysis.pta.core.solver;

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code copies-per-call-site}: a clone of an array is a new array per
 * call site holding its receiver's elements, a clone of another object is
 * its own receiver at that call site, and Arrays.copyOf of a functional
 * array is a new array too. Fixture {@code pta/copies/CopiesPerSite}, under
 * {@code cs:ci} with the JDK.
 */
class CopiesPerCallSiteTest {

    private static final String MAIN = "CopiesPerSite";

    private static final String[] SINKS = {"useA", "useB", "useCa", "useCb", "useDa", "useCx", "useCy"};

    @Test
    void offEveryCloneHoldsEveryClonedObjectAndCopiesWriteIntoTheirSources() {
        Map<String, Set<String>> off = sinks(run(false));
        // ca = every cloned array: the store of C reaches b as well
        assertTrue(off.get("useB").contains("CopiesPerSite$C"), off::toString);
        // the copyOf model returns a itself: the store of D reaches a
        assertTrue(off.get("useA").contains("CopiesPerSite$D"), off::toString);
        assertTrue(off.get("useCx").contains("CopiesPerSite$F"), off::toString);
    }

    @Test
    void onEachCopyHoldsItsOwnSourceAndTheSourcesKeepTheirElements() {
        Map<String, Set<String>> on = sinks(run(true));
        assertEquals(Set.of("CopiesPerSite$A"), on.get("useA"), on::toString);
        assertEquals(Set.of("CopiesPerSite$B"), on.get("useB"), on::toString);
        assertEquals(Set.of("CopiesPerSite$A", "CopiesPerSite$C"), on.get("useCa"), on::toString);
        assertEquals(Set.of("CopiesPerSite$B"), on.get("useCb"), on::toString);
        assertEquals(Set.of("CopiesPerSite$A", "CopiesPerSite$D"), on.get("useDa"), on::toString);
        assertEquals(Set.of("CopiesPerSite$E"), on.get("useCx"), on::toString);
        assertEquals(Set.of("CopiesPerSite$F"), on.get("useCy"), on::toString);
    }

    @Test
    void onTheArrayClonesAreNewArraysPerCallSite() {
        PointerAnalysisResult pta = run(true);
        JMethod main = Objects.requireNonNull(World.get().getMainMethod());
        Set<Obj> copies = pta.getObjects().stream()
                .filter(o -> o.toString().contains("ArrayCloneCopy")
                        && o.getContainerMethod().orElse(null) == main)
                .collect(Collectors.toSet());
        // the two clone calls on arrays; none for the clone calls on x and y
        assertEquals(2, copies.size(), copies::toString);
        assertTrue(copies.stream().allMatch(o -> o.getType().getName().equals("java.lang.Object[]")),
                copies::toString);
        assertFalse(run(false).getObjects().stream().anyMatch(o -> o.toString().contains("ArrayCloneCopy")));
    }

    @Test
    void onKeepsTheCallEdgesOfMain() {
        Set<String> off = mainEdges(run(false));
        Set<String> on = mainEdges(run(true));
        assertTrue(off.stream().anyMatch(e -> e.endsWith("<java.lang.Object: java.lang.Object clone()>")),
                off::toString);
        assertEquals(off, on);
    }

    private static PointerAnalysisResult run(boolean on) {
        Main.main("-cp", "src/test/resources/pta/copies", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:false;"
                        + DefaultSolver.COPIES_PER_CALL_SITE + ":" + on + ";");
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return per sink method of the fixture, the classes of the objects its
     * parameter points to
     */
    private static Map<String, Set<String>> sinks(PointerAnalysisResult pta) {
        Map<String, Set<String>> sinks = Maps.newOrderedMap();
        for (String name : SINKS) {
            JMethod m = Objects.requireNonNull(World.get().getClassHierarchy()
                    .getMethod("<" + MAIN + ": void " + name + "(java.lang.Object)>"));
            sinks.put(name, pta.getPointsToSet(m.getIR().getParam(0)).stream()
                    .map(o -> o.getType().getName())
                    .collect(Collectors.toCollection(Sets::newOrderedSet)));
        }
        return sinks;
    }

    /**
     * @return the call edges out of the fixture's main method
     */
    private static Set<String> mainEdges(PointerAnalysisResult pta) {
        JMethod main = Objects.requireNonNull(World.get().getMainMethod());
        return pta.getCallGraph().edges()
                .filter(e -> e.getCallSite().getContainer().equals(main))
                .map(e -> e.getCallSite() + " -> " + e.getCallee().getSignature())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }
}
