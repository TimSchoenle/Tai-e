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
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * New edges from one pointer guarded by one type share the filter's result
 * on the pointer's points-to set while that set does not change, and only
 * then: arrays that reach one array variable in separate deltas share it
 * for a stored variable, and the arrays that arrive after the stored
 * variable grew get its new objects.
 */
class FilteredSetCacheTest {

    /**
     * The cache hits and misses, the applications of the filter of the
     * guard type {@code A} of the array store edges, and per array of type
     * {@code A[]} the types of the objects stored into it, of the last
     * analysis.
     */
    private static long hits;

    private static long misses;

    private static long storeFilterApplications;

    private static final List<String> STORED = new ArrayList<>();

    /**
     * The solver of the last analysis, for the tests on caches of their own.
     */
    private static Solver lastSolver;

    /**
     * Records the counts at the end of the analysis. Public with a
     * no-argument constructor: the analysis loads it by name.
     */
    public static class Record implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            lastSolver = solver;
            FilteredSetCache cache = ((DefaultSolver) solver).getFilteredSetCacheForCounters();
            hits = cache.hits();
            misses = cache.misses();
            storeFilterApplications = 0;
            STORED.clear();
            solver.getCSManager().pointers().forEach((Pointer p) ->
                    p.getOutEdges().forEach(edge -> {
                        if (edge.kind() == FlowKind.ARRAY_STORE
                                && ((ArrayIndex) edge.target()).getType().getName().equals("A")) {
                            edge.forEachTransfer(t -> {
                                if (t instanceof TypeFilter filter) {
                                    storeFilterApplications = filter.applications();
                                }
                            });
                        }
                    }));
            solver.getCSManager().getArrayIndexes().forEach(index -> {
                if (!index.getArray().getObject().getType().getName().equals("A[]")) {
                    return;
                }
                List<String> stored = new ArrayList<>();
                for (CSObj o : solver.getPointsToSetOf(index)) {
                    stored.add(o.getObject().getType().getName());
                }
                STORED.add(stored.stream().sorted().collect(Collectors.joining(" ")));
            });
        }
    }

    private static void analyzeArrayStoreDeltas() {
        Main.main("-cp", "src/test/resources/pta/arraystoredeltas", "-m", "ArrayStoreDeltas",
                "-a", "pta=only-app:true;implicit-entries:false;plugins:["
                        + Record.class.getName() + "]");
    }

    @Test
    void arraysOfSeparateDeltasShareTheResultWhileTheStoredSetIsUnchanged() {
        analyzeArrayStoreDeltas();
        String counts = "hits=" + hits + " misses=" + misses
                + " applications=" + storeFilterApplications;
        // six arrays in separate deltas, x has two sizes when they arrive:
        // one result per size, the other arrays reuse it
        assertTrue(hits >= 4, counts);
        assertTrue(storeFilterApplications <= 3, counts);
    }

    @Test
    void arraysAfterTheStoredSetGrewGetItsNewObjects() {
        analyzeArrayStoreDeltas();
        assertEquals(List.of("B C", "B C", "B C", "B C", "B C", "B C"),
                STORED.stream().sorted().toList());
    }

    /**
     * @return the objects of the last analysis, by descending index
     */
    private static List<CSObj> objectsByDescendingIndex() {
        Set<CSObj> objects = new LinkedHashSet<>();
        lastSolver.getCSManager().pointers()
                .forEach(p -> objects.addAll(lastSolver.getPointsToSetOf(p).getObjects()));
        List<CSObj> sorted = new ArrayList<>(objects);
        sorted.sort(Comparator.comparingInt(CSObj::getIndex).reversed());
        return sorted;
    }

    private static boolean isOfType(CSObj o, String type) {
        return o.getObject().getType().getName().equals(type);
    }

    private static CSObj objectOfType(String type) {
        return objectsByDescendingIndex().stream()
                .filter(o -> isOfType(o, type)).findFirst().orElseThrow();
    }

    private static CSObj objectNotOfTypeA() {
        return objectsByDescendingIndex().stream()
                .filter(o -> !isOfType(o, "B") && !isOfType(o, "C"))
                .findFirst().orElseThrow();
    }

    private static TypeFilter filterOfA() {
        return new TypeFilter(Objects.requireNonNull(
                lastSolver.getHierarchy().getClass("A")).getType(), lastSolver);
    }

    private static Pointer somePointer() {
        return lastSolver.getCSManager().pointers().findFirst().orElseThrow();
    }

    private static List<CSObj> objectsOf(PointsToSet pts) {
        return new ArrayList<>(pts.getObjects());
    }

    @Test
    void aRedundantAddThatUpgradesAFullSmallSetInvalidatesTheKeptResult() {
        analyzeArrayStoreDeltas();
        // a full small set (8 objects, the threshold) in descending index
        // order, with the two objects of type A, so the filtered result
        // follows the insertion order
        CSObj b = objectOfType("B");
        CSObj c = objectOfType("C");
        List<CSObj> members = new ArrayList<>(objectsByDescendingIndex().stream()
                .filter(o -> o != b && o != c).limit(6).toList());
        assertEquals(6, members.size());
        members.add(b);
        members.add(c);
        members.sort(Comparator.comparingInt(CSObj::getIndex).reversed());
        PointsToSet input = lastSolver.makePointsToSet();
        members.forEach(input::addObject);
        assertEquals(1, TypeFilter.representation(input));
        Pointer source = somePointer();
        PointerFlowEdge edge = new PointerFlowEdge(FlowKind.LOCAL_ASSIGN, source, source);
        TypeFilter filter = filterOfA();
        FilteredSetCache cache = new FilteredSetCache();
        List<CSObj> before = objectsOf(cache.apply(source, filter, input, edge));
        // the redundant delta: the set upgrades to its large form, which
        // iterates by index, and adds nothing
        assertFalse(input.addObject(members.get(0)));
        assertEquals(8, input.size());
        assertEquals(2, TypeFilter.representation(input));
        List<CSObj> expected = objectsOf(filter.apply(edge, input));
        assertNotEquals(before, expected, "the upgrade changes the order");
        assertEquals(expected, objectsOf(cache.apply(source, filter, input, edge)));
        assertEquals(0, cache.hits());
    }

    @Test
    void aClearDropsTheResultOfASetChangedInPlace() {
        analyzeArrayStoreDeltas();
        CSObj b = objectOfType("B");
        CSObj c = objectOfType("C");
        PointsToSet input = lastSolver.makePointsToSet();
        input.addObject(b);
        input.addObject(c);
        Pointer source = somePointer();
        PointerFlowEdge edge = new PointerFlowEdge(FlowKind.LOCAL_ASSIGN, source, source);
        TypeFilter filter = filterOfA();
        FilteredSetCache cache = new FilteredSetCache();
        assertEquals(List.of(b, c), objectsOf(cache.apply(source, filter, input, edge)));
        assertEquals(List.of(b, c), objectsOf(cache.apply(source, filter, input, edge)));
        assertEquals(1, cache.hits());
        // removal then regrowth to the same size: same set object, same size
        input.removeIf(o -> o == b);
        input.addObject(objectNotOfTypeA());
        assertEquals(2, input.size());
        cache.clear();
        assertEquals(0, cache.keptObjects());
        assertEquals(List.of(c), objectsOf(cache.apply(source, filter, input, edge)));
        assertEquals(1, cache.hits());
    }

    @Test
    void unsharingAPointsToSetDropsTheSolversKeptResults() {
        analyzeArrayStoreDeltas();
        CSObj b = objectOfType("B");
        CSObj c = objectOfType("C");
        // a pointer that holds exactly B and C (the stored variable x)
        Pointer x = lastSolver.getCSManager().pointers()
                .filter(p -> {
                    List<CSObj> objs = objectsOf(lastSolver.getPointsToSetOf(p));
                    return objs.size() == 2 && objs.contains(b) && objs.contains(c);
                })
                .findFirst().orElseThrow();
        PointerFlowEdge edge = new PointerFlowEdge(FlowKind.LOCAL_ASSIGN, x, x);
        TypeFilter filter = filterOfA();
        FilteredSetCache cache = ((DefaultSolver) lastSolver).getFilteredSetCacheForCounters();
        cache.apply(x, filter, lastSolver.getPointsToSetOf(x), edge);
        long hitsBefore = cache.hits();
        // what the taint analysis' interactive mode does
        PointsToSet pts = lastSolver.unsharePointsToSetOf(x);
        pts.removeIf(o -> o == b);
        pts.addObject(objectNotOfTypeA());
        assertEquals(2, pts.size());
        assertEquals(List.of(c),
                objectsOf(cache.apply(x, filter, lastSolver.getPointsToSetOf(x), edge)));
        assertEquals(hitsBefore, cache.hits());
    }

    @Test
    void entriesOverTheBoundAreNotKeptAndKeptInputsCount() {
        analyzeArrayStoreDeltas();
        CSObj b = objectOfType("B");
        CSObj c = objectOfType("C");
        PointsToSet input = lastSolver.makePointsToSet();
        input.addObject(b);
        input.addObject(c);
        input.addObject(objectNotOfTypeA());
        Pointer source = somePointer();
        PointerFlowEdge edge = new PointerFlowEdge(FlowKind.LOCAL_ASSIGN, source, source);
        TypeFilter filter = filterOfA();
        int sourceSlot = FilteredSetCache.slot(source, filter);
        Pointer second = lastSolver.getCSManager().pointers()
                .filter(p -> FilteredSetCache.slot(p, filter) != sourceSlot)
                .findFirst().orElseThrow();
        // the input (3) and the result that is not the input (2) count 5
        FilteredSetCache tight = new FilteredSetCache(4);
        assertEquals(List.of(b, c), objectsOf(tight.apply(source, filter, input, edge)));
        assertEquals(List.of(b, c), objectsOf(tight.apply(source, filter, input, edge)));
        assertEquals(0, tight.hits());
        assertEquals(2, tight.misses());
        assertEquals(0, tight.keptObjects());
        FilteredSetCache fits = new FilteredSetCache(5);
        fits.apply(source, filter, input, edge);
        fits.apply(source, filter, input, edge);
        assertEquals(1, fits.hits());
        assertEquals(5, fits.keptObjects());
        // a second entry would pass the bound: not kept, the first stays
        fits.apply(second, filter, input, edge);
        assertEquals(5, fits.keptObjects());
        fits.apply(source, filter, input, edge);
        assertEquals(2, fits.hits());
    }

    @Test
    void sharedPointsToSetsKeepTheStoredObjectsUnderVerifyMode() {
        System.setProperty(FilteredSetCache.VERIFY_PROPERTY, "true");
        try {
            Main.main("-cp", "src/test/resources/pta/arraystoredeltas", "-m", "ArrayStoreDeltas",
                    "-a", "pta=only-app:true;implicit-entries:false;share-points-to-sets:true;"
                            + "plugins:[" + Record.class.getName() + "]");
        } finally {
            System.clearProperty(FilteredSetCache.VERIFY_PROPERTY);
        }
        assertEquals(List.of("B C", "B C", "B C", "B C", "B C", "B C"),
                STORED.stream().sorted().toList());
    }

    @Test
    void reflectiveCalleesShareTheFilteredArgsUnderVerifyMode() {
        System.setProperty(FilteredSetCache.VERIFY_PROPERTY, "true");
        try {
            Tests.testPTA("reflection", "ReflectiveArgsMerge",
                    "plugins:[" + Record.class.getName() + "]");
            assertTrue(hits > 0, "hits=" + hits + " misses=" + misses);
            Tests.testPTA("reflection", "ReflectiveArgsMergeCS", "cs:1-call",
                    "plugins:[" + Record.class.getName() + "]");
            assertTrue(hits > 0, "hits=" + hits + " misses=" + misses);
            Tests.testPTA("reflection", "GetMember",
                    "plugins:[" + Record.class.getName() + "]");
        } finally {
            System.clearProperty(FilteredSetCache.VERIFY_PROPERTY);
        }
    }
}
