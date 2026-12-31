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
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code premise-sort-own-elements} (fixture {@code sortown/SortOwn},
 * JDK analysed): each sorted array keeps only its own elements, while the
 * call edges of the sort routines (the comparisons) stay as they are.
 */
class SortOwnElementsTest {

    private static final String MAIN = "SortOwn";

    /**
     * Not a sort routine, but a sort of the JDK compares through it when it
     * is given no comparator ({@code Arrays.parallelSort}).
     */
    private static final String NATURAL_ORDER = SortOwnElements.ARRAYS + "$NaturalOrder";

    @Test
    void offTheSortedArraysShareTheirElements() {
        Map<String, Set<String>> off = sinks(run(false));
        assertTrue(off.get("use1").contains("SortOwn$B"), off::toString);
        assertTrue(off.get("use3").size() > 1, off::toString);
    }

    /**
     * Needs option {@code copies-per-call-site}: {@code Arrays.legacyMergeSort}
     * clones the sorted array, and without that option the native clone
     * model's shared {@code this} hands it to every clone call of the JDK,
     * whose stores (ArrayList, CopyOnWriteArrayList) write into it.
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
    void onLosesOnlyCallsThatNoSortMakes() {
        checkRoutineEdges("");
    }

    @Test
    void onWithCopiesPerCallSiteLosesOnlyCallsThatNoSortMakes() {
        checkRoutineEdges(DefaultSolver.COPIES_PER_CALL_SITE + ":true;");
    }

    /**
     * A call edge out of a sort routine into the fixture may vanish only when
     * no real sort makes such a call, and each one that a real sort makes is
     * there with the option.
     */
    private static void checkRoutineEdges(String extraOptions) {
        Set<String> real = realCalls();
        assertTrue(real.contains(NATURAL_ORDER + " -> D"), real::toString);
        Set<String> off = routineEdges(run(false, extraOptions));
        Set<String> on = routineEdges(run(true, extraOptions));
        assertTrue(off.containsAll(on), on::toString);
        Set<String> lost = Sets.newSet(off);
        lost.removeAll(on);
        assertFalse(lost.isEmpty());
        for (String edge : lost) {
            String call = fixtureCall(edge);
            assertTrue(call != null && !real.contains(call), () -> edge + ", real: " + real);
        }
        Set<String> kept = on.stream().map(SortOwnElementsTest::fixtureCall)
                .filter(Objects::nonNull).collect(Collectors.toSet());
        assertTrue(kept.containsAll(real), () -> kept + ", real: " + real);
        // the option splits only the routines, which make no call beyond the real ones
        kept.removeAll(real);
        assertTrue(kept.stream().allMatch(call -> call.startsWith(NATURAL_ORDER)),
                kept::toString);
    }

    /**
     * @return "routine class -> fixture class" of a call edge into a method
     * of a fixture class, else null
     */
    private static String fixtureCall(String edge) {
        String callee = edge.substring(edge.lastIndexOf("-> <") + 4);
        return callee.startsWith(MAIN + "$")
                ? edge.substring(1, edge.indexOf(':')) + " -> "
                        + callee.substring(MAIN.length() + 1, callee.indexOf(':'))
                : null;
    }

    /**
     * Sorts arrays of several sizes and orders as the fixture sorts its own.
     *
     * @return the calls that the classes that compare make themselves, in the
     * form of {@link #fixtureCall}
     */
    private static Set<String> realCalls() {
        Set<String> calls = ConcurrentHashMap.newKeySet();
        for (int size : new int[]{2, 40, 1000, 20000}) {
            for (long factor : new long[]{1, -1, 2654435761L}) {
                Object[] a1 = new Object[size];
                Object[] a2 = new Object[size];
                Object[] a3 = new Object[size];
                Element[] a4 = new Element[size];
                for (int i = 0; i < size; i++) {
                    long key = Math.floorMod(i * factor, (long) size);
                    a1[i] = new Element("A", key, calls);
                    a2[i] = new Element("B", key, calls);
                    a3[i] = key;
                    a4[i] = new Element("D", key, calls);
                }
                Arrays.sort(a1);
                Arrays.sort(a2);
                Arrays.sort(a3, (x, y) -> {
                    record("Cmp", calls);
                    return Long.compare((Long) x, (Long) y);
                });
                Arrays.parallelSort(a4);
            }
        }
        return calls;
    }

    private record Element(String name, long key, Set<String> calls) implements Comparable<Object> {

        @Override
        public int compareTo(Object other) {
            record(name, calls);
            return Long.compare(key, ((Element) other).key);
        }
    }

    /**
     * Records the caller of the comparison, if it belongs to the sort.
     */
    private static void record(String name, Set<String> calls) {
        String caller = StackWalker.getInstance().walk(frames -> frames
                .map(StackWalker.StackFrame::getClassName)
                .filter(c -> !c.startsWith(SortOwnElementsTest.class.getName()))
                .findFirst().orElseThrow());
        if (compares(caller)) {
            calls.add(caller + " -> " + name);
        }
    }

    /**
     * @return whether the class makes the comparisons of a sort
     */
    private static boolean compares(String className) {
        return className.equals(NATURAL_ORDER)
                || SortOwnElements.SORT_CLASSES.stream().anyMatch(className::startsWith);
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

    /**
     * Each store that loses arrays is one of a sort routine, and tells them;
     * without the option there is no row.
     */
    @Test
    void eachStoreTellsTheArraysTheOptionKeepsFromIt() {
        List<LeftOut.Row> on = leftOut(run(true));
        assertFalse(on.isEmpty());
        SortOwnElements rule = Objects.requireNonNull(SortOwnElements.of(World.get().getClassHierarchy()));
        for (LeftOut.Row row : on) {
            assertTrue(rule.isRoutine(row.method()), row::toString);
            assertInstanceOf(StoreArray.class, row.stmt());
            assertTrue(row.number() > 0, row::toString);
        }
        assertTrue(on.stream().anyMatch(row -> row.names().stream()
                .anyMatch(array -> array.contains("<" + MAIN + ": "))), on::toString);
        assertEquals(List.of(), leftOut(run(false)));
    }

    private static List<LeftOut.Row> leftOut(PointerAnalysisResult pta) {
        LeftOut leftOut = pta.getResult(LeftOut.KEY);
        return leftOut.rows().stream().filter(row -> row.rule().equals(SortOwnElements.OPTION)).toList();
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
     * @return the call edges out of the methods of the classes that compare
     */
    private static Set<String> routineEdges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .filter(e -> compares(
                        e.getCallSite().getContainer().getDeclaringClass().getName()))
                .map(e -> e.getCallSite().getContainer() + " " + e.getCallSite() + " -> "
                        + e.getCallee().getSignature())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }
}
