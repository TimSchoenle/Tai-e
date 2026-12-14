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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code array-store-incremental-filter}: a kept type filter result
 * of a pointer's points-to set is brought up to date by the filtered deltas
 * of the pointer's propagations, so that a new edge after the set grew
 * gets the filter's result on the whole set without filtering it again;
 * the result equals the filter's in its objects, their order and its
 * representation, and the runs keep their facts.
 */
class IncrementalFilteredSetTest {

    private static final String OPTION = "array-store-incremental-filter";

    /**
     * The cache counters of the last analysis, and its solver.
     */
    private static long hits;

    private static long misses;

    private static Solver lastSolver;

    @AfterEach
    void reset() {
        System.clearProperty(FilteredSetCache.VERIFY_PROPERTY);
    }

    // ---- the cache on its own -------------------------------------------

    @Test
    void aSmallSetGrownByAnAdvancedDeltaHitsWithTheFilteredResult() {
        analyzeGrowth("ci", false, false);
        CSObj b = objectsOfType("B").get(0);
        CSObj c = objectsOfType("C").get(0);
        List<CSObj> others = objectsOfType("D");
        PointsToSet input = set(others.get(0), b);
        FilteredSetCache cache = incremental(FilteredSetCache.MAX_KEPT_OBJECTS);
        Pointer source = somePointer();
        PointerFlowEdge edge = edgeOf(source);
        TypeFilter filter = filterOf("A");
        assertEquals(List.of(b), objectsOf(cache.apply(source, filter, input, edge)));
        PointsToSet diff = grow(cache, source, filter, edge, input, set(c, others.get(1)));
        assertEquals(2, diff.size());
        PointsToSet result = cache.apply(source, filter, input, edge);
        assertEquals(List.of(b, c), objectsOf(result));
        assertSameAsFilter(filter, edge, input, result);
        assertEquals(1, cache.hits());
        assertEquals(1, cache.misses());
    }

    @Test
    void aSetThatTurnsLargeGivesASmallResultInIndexOrder() {
        analyzeGrowth("ci", false, false);
        // b has a higher index than c: appended after b, c would come
        // second, but the large input iterates by index
        List<CSObj> as = objectsOfType("A");
        CSObj b = as.get(0);
        CSObj c = as.get(as.size() - 1);
        assertTrue(b.getIndex() > c.getIndex());
        List<CSObj> others = objectsOfType("D");
        PointsToSet input = set(others.get(0), others.get(1), others.get(2), b);
        FilteredSetCache cache = incremental(FilteredSetCache.MAX_KEPT_OBJECTS);
        Pointer source = somePointer();
        PointerFlowEdge edge = edgeOf(source);
        TypeFilter filter = filterOf("A");
        cache.apply(source, filter, input, edge);
        grow(cache, source, filter, edge, input, set(others.get(3), others.get(4),
                others.get(5), others.get(6), others.get(7), c));
        assertEquals(2, TypeFilter.representation(input));
        PointsToSet result = cache.apply(source, filter, input, edge);
        assertNotEquals(List.of(b, c), objectsOf(result));
        assertEquals(List.of(c, b), objectsOf(result));
        assertSameAsFilter(filter, edge, input, result);
        assertEquals(1, cache.hits());
    }

    @Test
    void aLargeResultGrowsAndStaysLarge() {
        analyzeGrowth("ci", false, false);
        List<CSObj> as = objectsOfType("A");
        assertTrue(as.size() > 12, "objects of A: " + as.size());
        List<CSObj> others = objectsOfType("D");
        PointsToSet input = set(as.subList(0, 9).toArray(new CSObj[0]));
        input.addObject(others.get(0));
        FilteredSetCache cache = incremental(FilteredSetCache.MAX_KEPT_OBJECTS);
        Pointer source = somePointer();
        PointerFlowEdge edge = edgeOf(source);
        TypeFilter filter = filterOf("A");
        assertEquals(2, TypeFilter.representation(cache.apply(source, filter, input, edge)));
        grow(cache, source, filter, edge, input, set(as.get(9), others.get(1), as.get(10)));
        grow(cache, source, filter, edge, input, set(as.get(11), others.get(2)));
        PointsToSet result = cache.apply(source, filter, input, edge);
        assertEquals(12, result.size());
        assertSameAsFilter(filter, edge, input, result);
        assertEquals(1, cache.hits());
    }

    @Test
    void aSmallResultOfEveryObjectBecomesTheLargeInputItself() {
        analyzeGrowth("ci", false, false);
        List<CSObj> as = objectsOfType("A");
        // every object passes, but a small input gives a new small set
        PointsToSet input = set(as.get(0), as.get(1), as.get(2));
        FilteredSetCache cache = incremental(FilteredSetCache.MAX_KEPT_OBJECTS);
        Pointer source = somePointer();
        PointerFlowEdge edge = edgeOf(source);
        TypeFilter filter = filterOf("A");
        assertNotSame(input, cache.apply(source, filter, input, edge));
        grow(cache, source, filter, edge, input, set(as.subList(3, 12).toArray(new CSObj[0])));
        assertEquals(2, TypeFilter.representation(input));
        assertSame(input, cache.apply(source, filter, input, edge));
        assertEquals(1, cache.hits());
    }

    @Test
    void anInputItselfResultIsDroppedWhenANewObjectFails() {
        analyzeGrowth("ci", false, false);
        List<CSObj> as = objectsOfType("A");
        List<CSObj> others = objectsOfType("D");
        PointsToSet input = set(as.subList(0, 10).toArray(new CSObj[0]));
        FilteredSetCache cache = incremental(FilteredSetCache.MAX_KEPT_OBJECTS);
        Pointer source = somePointer();
        PointerFlowEdge edge = edgeOf(source);
        TypeFilter filter = filterOf("A");
        assertSame(input, cache.apply(source, filter, input, edge));
        grow(cache, source, filter, edge, input, set(as.get(10), others.get(0)));
        PointsToSet result = cache.apply(source, filter, input, edge);
        assertEquals(11, result.size());
        assertSameAsFilter(filter, edge, input, result);
        assertEquals(0, cache.hits());
    }

    @Test
    void aFilterThatPassesEverythingKeepsTheInputItself() {
        analyzeGrowth("ci", false, false);
        List<CSObj> all = new ArrayList<>(objectsOfType("A"));
        all.addAll(objectsOfType("D"));
        PointsToSet input = set(all.subList(0, 12).toArray(new CSObj[0]));
        FilteredSetCache cache = incremental(FilteredSetCache.MAX_KEPT_OBJECTS);
        Pointer source = somePointer();
        PointerFlowEdge edge = edgeOf(source);
        TypeFilter filter = filterOf(ClassNames.OBJECT);
        assertSame(input, cache.apply(source, filter, input, edge));
        grow(cache, source, filter, edge, input, set(all.get(12), all.get(13)));
        assertSame(input, cache.apply(source, filter, input, edge));
        assertEquals(1, cache.hits());
    }

    @Test
    void aGrowthWithoutAnAdvanceIsNotTakenForTheKeptState() {
        analyzeGrowth("ci", false, false);
        List<CSObj> as = objectsOfType("A");
        List<CSObj> others = objectsOfType("D");
        PointsToSet input = set(others.get(0), as.get(0));
        FilteredSetCache cache = incremental(FilteredSetCache.MAX_KEPT_OBJECTS);
        Pointer source = somePointer();
        PointerFlowEdge edge = edgeOf(source);
        TypeFilter filter = filterOf("A");
        cache.apply(source, filter, input, edge);
        // a growth the cache does not see, then one it sees
        assertTrue(input.addObject(as.get(1)));
        grow(cache, source, filter, edge, input, set(as.get(2)));
        PointsToSet result = cache.apply(source, filter, input, edge);
        assertEquals(3, result.size());
        assertSameAsFilter(filter, edge, input, result);
        assertEquals(0, cache.hits());
        assertEquals(2, cache.misses());
    }

    @Test
    void theAdvancedObjectsCountAgainstTheBound() {
        analyzeGrowth("ci", false, false);
        List<CSObj> as = objectsOfType("A");
        List<CSObj> others = objectsOfType("D");
        PointsToSet input = set(others.get(0), as.get(0));
        Pointer source = somePointer();
        PointerFlowEdge edge = edgeOf(source);
        TypeFilter filter = filterOf("A");
        // input 2 + result 1 fit 4; then input 4 + result 1 + advanced 1
        // pass it: the entry is dropped
        FilteredSetCache cache = incremental(4);
        cache.apply(source, filter, input, edge);
        assertEquals(3, cache.keptObjects());
        grow(cache, source, filter, edge, input, set(as.get(1), others.get(1)));
        assertEquals(0, cache.keptObjects());
        PointsToSet result = cache.apply(source, filter, input, edge);
        assertSameAsFilter(filter, edge, input, result);
        assertEquals(0, cache.hits());
    }

    @Test
    void aPlainCacheIgnoresAdvances() {
        analyzeGrowth("ci", false, false);
        List<CSObj> as = objectsOfType("A");
        PointsToSet input = set(as.get(0));
        Pointer source = somePointer();
        PointerFlowEdge edge = edgeOf(source);
        TypeFilter filter = filterOf("A");
        FilteredSetCache cache = new FilteredSetCache();
        cache.apply(source, filter, input, edge);
        grow(cache, source, filter, edge, input, set(as.get(1)));
        assertEquals(2, cache.apply(source, filter, input, edge).size());
        assertEquals(0, cache.hits());
    }

    // ---- the solver with the option --------------------------------------

    @Test
    void storesAfterTheStoredSetGrewHitWithTheOption() {
        analyzeGrowth("ci", false, false);
        long offHits = hits;
        long offMisses = misses;
        System.setProperty(FilteredSetCache.VERIFY_PROPERTY, "true");
        analyzeGrowth("ci", true, false);
        String counts = "off hits=" + offHits + " misses=" + offMisses
                + ", on hits=" + hits + " misses=" + misses;
        assertTrue(hits > offHits, counts);
        assertTrue(misses < offMisses, counts);
        analyzeGrowth("ci", true, true);
        assertTrue(hits > offHits, counts + ", shared on hits=" + hits);
    }

    @ParameterizedTest
    @CsvSource({
            "arraystoregrowth,ArrayStoreGrowth,ci", "arraystoregrowth,ArrayStoreGrowth,1-obj",
            "arraystoregrowth,ArrayStoreGrowth,1-call", "arraystoregrowth,ArrayStoreGrowth,1-mixed",
            "arraystoredeltas,ArrayStoreDeltas,ci", "arraystoredeltas,ArrayStoreDeltas,1-mixed",
            "basic,Array,ci", "basic,Array,1-obj", "basic,Array,1-call", "basic,Array,1-mixed",
            "basic,MultiArray,ci", "basic,MultiArray,1-mixed",
            "reflection,ReflectiveArgsMerge,ci", "reflection,ReflectiveArgsMerge,1-obj",
            "reflection,ReflectiveArgsMerge,1-call", "reflection,ReflectiveArgsMerge,1-mixed"})
    void theOptionKeepsTheFacts(String dir, String main, String cs) {
        for (boolean shared : new boolean[]{false, true}) {
            List<String> off = facts(dir, main, cs, false, shared);
            assertFalse(off.isEmpty(), "no facts");
            List<String> on = facts(dir, main, cs, true, shared);
            assertEquals(String.join("\n", off), String.join("\n", on), "on, shared=" + shared);
            System.setProperty(FilteredSetCache.VERIFY_PROPERTY, "true");
            try {
                List<String> verified = facts(dir, main, cs, true, shared);
                assertEquals(String.join("\n", off), String.join("\n", verified),
                        "verified, shared=" + shared);
            } finally {
                System.clearProperty(FilteredSetCache.VERIFY_PROPERTY);
            }
        }
    }

    // ---- helpers ----------------------------------------------------------

    private static void analyzeGrowth(String cs, boolean on, boolean shared) {
        facts("arraystoregrowth", "ArrayStoreGrowth", cs, on, shared);
    }

    /**
     * @return the call graph events, sorted, then the final points-to sets
     * of the variables, each sorted
     */
    private static List<String> facts(String dir, String main, String cs,
                                      boolean on, boolean shared) {
        Probe.EVENTS.clear();
        Main.main("-cp", "src/test/resources/pta/" + dir, "-m", main,
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:true;"
                        + "distinguish-string-constants:all;"
                        + "share-points-to-sets:" + shared + ";"
                        + OPTION + ":" + on + ";"
                        + "plugins:[" + Probe.class.getName() + "];");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        List<String> pointsTo = new ArrayList<>();
        for (CSVar v : pta.getCSVars()) {
            PointsToSet pts = v.getPointsToSet();
            pointsTo.add(v + " -> " + (pts == null ? List.of() : pts.objects()
                    .map(Object::toString).sorted().toList()));
        }
        pointsTo.sort(null);
        return Stream.concat(Probe.EVENTS.stream().sorted(), pointsTo.stream()).toList();
    }

    private static FilteredSetCache incremental(long maxKeptObjects) {
        return new FilteredSetCache(maxKeptObjects, lastSolver::makePointsToSet,
                lastSolver.getCSManager().getObjectIndexer());
    }

    /**
     * Adds {@code delta} to {@code input} as a propagation does, and
     * advances the cache by the filtered difference.
     *
     * @return the difference
     */
    private static PointsToSet grow(FilteredSetCache cache, Pointer source, TypeFilter filter,
                                    PointerFlowEdge edge, PointsToSet input, PointsToSet delta) {
        PointsToSet diff = input.addAllDiff(delta);
        cache.advance(source, filter, diff, filter.apply(edge, diff), input);
        return diff;
    }

    private static void assertSameAsFilter(TypeFilter filter, PointerFlowEdge edge,
                                           PointsToSet input, PointsToSet result) {
        PointsToSet expected = filter.apply(edge, input);
        assertEquals(objectsOf(expected), objectsOf(result));
        assertEquals(TypeFilter.representation(expected), TypeFilter.representation(result));
        assertEquals(expected.getClass(), result.getClass());
    }

    private static PointsToSet set(CSObj... objects) {
        PointsToSet pts = lastSolver.makePointsToSet();
        for (CSObj o : objects) {
            pts.addObject(o);
        }
        return pts;
    }

    /**
     * @return the objects of the last analysis that pass the filter of
     * {@code type}, by descending index
     */
    private static List<CSObj> objectsOfType(String type) {
        Set<CSObj> objects = Sets.newLinkedSet();
        lastSolver.getCSManager().pointers()
                .forEach(p -> objects.addAll(lastSolver.getPointsToSetOf(p).getObjects()));
        TypeFilter filter = filterOf(type);
        PointerFlowEdge edge = edgeOf(somePointer());
        List<CSObj> sorted = new ArrayList<>();
        for (CSObj o : objects) {
            PointsToSet one = lastSolver.makePointsToSet();
            one.addObject(o);
            if (!filter.apply(edge, one).isEmpty()
                    && !o.getObject().getType().getName().endsWith("[]")
                    && !o.getObject().getType().getName().startsWith("G")) {
                sorted.add(o);
            }
        }
        sorted.sort(Comparator.comparingInt(CSObj::getIndex).reversed());
        return sorted;
    }

    private static TypeFilter filterOf(String type) {
        return new TypeFilter(Objects.requireNonNull(
                lastSolver.getHierarchy().getClass(type)).getType(), lastSolver);
    }

    private static Pointer somePointer() {
        return lastSolver.getCSManager().pointers().findFirst().orElseThrow();
    }

    private static PointerFlowEdge edgeOf(Pointer source) {
        return new PointerFlowEdge(FlowKind.LOCAL_ASSIGN, source, source);
    }

    private static List<CSObj> objectsOf(PointsToSet pts) {
        return new ArrayList<>(pts.getObjects());
    }

    /**
     * Records the new methods and call edges of a run, and at its end the
     * cache counters and the solver. Public with a no-argument constructor:
     * the analysis loads it by name.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            EVENTS.add("method " + csMethod);
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EVENTS.add("edge " + edge);
        }

        @Override
        public void onFinish() {
            lastSolver = solver;
            FilteredSetCache cache = ((DefaultSolver) solver).getFilteredSetCacheForCounters();
            hits = cache.hits();
            misses = cache.misses();
        }
    }
}
