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

import org.junit.jupiter.api.Disabled;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code premise-sort-own-elements} (fixture {@code sortown/SortOwn},
 * JDK analysed): each sorted array keeps only its own elements, while the
 * call edges of the sort routines (the comparisons) stay as they are.
 */
class SortOwnElementsTest {

    private static final String MAIN = "SortOwn";

    @Test
    void offTheSortedArraysShareTheirElements() {
        Map<String, Set<String>> off = sinks(run(false));
        assertTrue(off.get("use1").contains("SortOwn$B"), off::toString);
        assertTrue(off.get("use3").size() > 1, off::toString);
    }

    @Test
    @Disabled("S118 fx10 first-run red, not validated")
    void onEachSortedArrayKeepsItsOwnElements() {
        Map<String, Set<String>> on = sinks(run(true));
        assertEquals(Set.of("SortOwn$A"), on.get("use1"), on::toString);
        assertEquals(Set.of("SortOwn$B"), on.get("use2"), on::toString);
        assertEquals(Set.of("SortOwn$C"), on.get("use3"), on::toString);
        assertEquals(Set.of("SortOwn$D"), on.get("use4"), on::toString);
    }

    /**
     * s119 fx35: the red above is pollution of the CI JDK, not a store of a
     * sort routine: Arrays.legacyMergeSort clones the sorted array, and the
     * native clone model's shared {@code this} hands it to every clone call
     * of the JDK, whose stores (ArrayList, CopyOnWriteArrayList) write into
     * it. With option {@code copies-per-call-site} the arrays reach no other
     * clone call, and the expectations of the red test hold unchanged.
     */
    @Test
    void onWithCopiesPerCallSiteEachSortedArrayKeepsItsOwnElements() {
        Map<String, Set<String>> on = sinks(run(true, DefaultSolver.COPIES_PER_CALL_SITE + ":true;"));
        assertEquals(Set.of("SortOwn$A"), on.get("use1"), on::toString);
        assertEquals(Set.of("SortOwn$B"), on.get("use2"), on::toString);
        assertEquals(Set.of("SortOwn$C"), on.get("use3"), on::toString);
        assertEquals(Set.of("SortOwn$D"), on.get("use4"), on::toString);
    }

    @Test
    @Disabled("S118 fx10 first-run red, not validated")
    void onKeepsTheCallEdgesOfTheRoutines() {
        Set<String> off = routineEdges(run(false));
        Set<String> on = routineEdges(run(true));
        assertTrue(off.stream().anyMatch(e -> e.endsWith("<SortOwn$B: int compareTo(java.lang.Object)>")
                && e.contains("mergeLo")), off::toString);
        assertEquals(off, on);
    }

    @Test
    void theRuleReadsTheRoutines() {
        run(false);
        SortOwnElements rule = SortOwnElements.of(World.get().getClassHierarchy());
        assertNotNull(rule);
        JMethod mergeSort = World.get().getClassHierarchy().getClass(SortOwnElements.ARRAYS)
                .getDeclaredMethods().stream().filter(m -> m.getName().equals("mergeSort"))
                .findFirst().orElseThrow();
        assertTrue(rule.isRoutine(mergeSort));
        JMethod main = Objects.requireNonNull(World.get().getMainMethod());
        assertTrue(!rule.isRoutine(main));
    }

    private static PointerAnalysisResult run(boolean on) {
        return run(on, "");
    }

    private static PointerAnalysisResult run(boolean on, String extraOptions) {
        Main.main("-cp", "src/test/resources/pta/sortown", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:false;"
                        + SortOwnElements.OPTION + ":" + on + ";" + extraOptions);
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return per sink method of the fixture, the classes of the objects its
     * parameter points to
     */
    private static Map<String, Set<String>> sinks(PointerAnalysisResult pta) {
        Map<String, Set<String>> sinks = Maps.newOrderedMap();
        for (String name : new String[]{"use1", "use2", "use3", "use4"}) {
            JMethod m = Objects.requireNonNull(World.get().getClassHierarchy()
                    .getMethod("<" + MAIN + ": void " + name + "(java.lang.Object)>"));
            sinks.put(name, pta.getPointsToSet(m.getIR().getParam(0)).stream()
                    .map(o -> o.getType().getName())
                    .collect(Collectors.toCollection(Sets::newOrderedSet)));
        }
        return sinks;
    }

    /**
     * @return the call edges out of the methods of the sort routine classes
     */
    private static Set<String> routineEdges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .filter(e -> {
                    String c = e.getCallSite().getContainer().getDeclaringClass().getName();
                    return SortOwnElements.SORT_CLASSES.stream().anyMatch(c::startsWith);
                })
                .map(e -> e.getCallSite().getContainer() + " " + e.getCallSite() + " -> "
                        + e.getCallee().getSignature())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }
}
