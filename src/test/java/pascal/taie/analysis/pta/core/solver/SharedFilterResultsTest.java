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
import org.junit.jupiter.api.BeforeEach;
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
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.analysis.pta.pts.PointsToSetInterner;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code share-filtered-sets}: pointers that hold one shared set
 * share the result of a type filter on it, the result is never the one of an
 * earlier state of the set, and the facts of a run stay the same.
 */
class SharedFilterResultsTest {

    private static final String OPTION = "share-filtered-sets";

    private static Solver lastSolver;

    private TypeFilter filter;

    private PointsToSetInterner interner;

    private Pointer first;

    private Pointer second;

    private PointerFlowEdge edge;

    /**
     * Objects that pass the filter and others, by ascending index.
     */
    private List<CSObj> passing;

    private List<CSObj> others;

    @BeforeEach
    void analyze() {
        facts("arraystoregrowth", "ArrayStoreGrowth", "ci", false);
        filter = new TypeFilter(Objects.requireNonNull(
                lastSolver.getHierarchy().getClass("A")).getType(), lastSolver);
        interner = new PointsToSetInterner(
                new PointsToSetFactory(lastSolver.getCSManager().getObjectIndexer()));
        List<Pointer> pointers = lastSolver.getCSManager().pointers().limit(2).toList();
        first = pointers.get(0);
        second = pointers.get(1);
        edge = new PointerFlowEdge(FlowKind.LOCAL_ASSIGN, first, second);
        Set<CSObj> all = new LinkedHashSet<>();
        lastSolver.getCSManager().pointers()
                .forEach(p -> all.addAll(lastSolver.getPointsToSetOf(p).getObjects()));
        passing = new ArrayList<>();
        others = new ArrayList<>();
        all.stream().sorted(Comparator.comparingInt(CSObj::getIndex)).forEach(o ->
                (filter.apply(edge, set(o)).isEmpty() ? others : passing).add(o));
        assertTrue(passing.size() >= 12 && others.size() >= 12,
                passing.size() + " and " + others.size());
        first.setPointsToSet(null);
        second.setPointsToSet(null);
    }

    @AfterEach
    void reset() {
        System.clearProperty(FilteredSetCache.VERIFY_PROPERTY);
    }

    @Test
    void anotherPointerWithTheSameSetTakesTheResult() {
        interner.addAllDiff(first, mixed(2, 10));
        interner.addAllDiff(second, mixed(2, 10));
        PointsToSet input = held(first);
        assertSame(input, held(second), "equal sets are one object");
        SharedFilterResults shared = new SharedFilterResults();
        FilteredSetCache cache = new FilteredSetCache(FilteredSetCache.MAX_KEPT_OBJECTS, shared);
        PointsToSet one = cache.apply(first, filter, input, edge);
        long applications = filter.applications();
        PointsToSet two = cache.apply(second, filter, input, edge);
        assertEquals(applications, filter.applications(), "the filter ran again");
        assertSame(one, two);
        assertEquals(passing.subList(0, 2), objectsOf(two));
        assertEquals(1, shared.hits());
        assertEquals(input.size(), shared.savedObjects());
    }

    @Test
    void aSetThatGrewInPlaceGivesItsNewObjects() {
        interner.addAllDiff(first, mixed(2, 10));
        PointsToSet input = held(first);
        // one slot: the grown set meets the entry of its earlier state
        SharedFilterResults shared =
                new SharedFilterResults(SharedFilterResults.MAX_KEPT_OBJECTS, 1);
        FilteredSetCache cache = new FilteredSetCache(FilteredSetCache.MAX_KEPT_OBJECTS, shared);
        cache.apply(first, filter, input, edge);
        // the only holder's set takes the object in place
        interner.addAllDiff(first, set(passing.get(5)));
        assertSame(input, held(first), "the set changed in place");
        assertEquals(List.of(passing.get(0), passing.get(1), passing.get(5)),
                objectsOf(cache.apply(second, filter, held(first), edge)));
        assertEquals(0, shared.hits());
    }

    @Test
    void verifyModeCountsAnotherOrder() {
        FilteredSetCache cache = verifiedWith(set(passing.get(1), passing.get(0)));
        cache.apply(first, filter, held(first), edge);
        assertEquals("own=0 own_other_order=0 shared=1 shared_other_order=1", cache.verifyLine());
    }

    @Test
    void verifyModeRefusesAMissingAndAnotherObject() {
        FilteredSetCache missing = verifiedWith(set(passing.get(0)));
        assertThrows(AssertionError.class,
                () -> missing.apply(first, filter, held(first), edge));
        FilteredSetCache other = verifiedWith(set(passing.get(0), others.get(0)));
        assertThrows(AssertionError.class,
                () -> other.apply(first, filter, held(first), edge));
    }

    /**
     * @return a cache in verify mode that has {@code result} for the set of
     * the first pointer, from which two objects pass
     */
    private FilteredSetCache verifiedWith(PointsToSet result) {
        System.setProperty(FilteredSetCache.VERIFY_PROPERTY, "true");
        interner.addAllDiff(first, mixed(2, 10));
        SharedFilterResults shared = new SharedFilterResults();
        shared.put(filter, held(first), result);
        return new FilteredSetCache(FilteredSetCache.MAX_KEPT_OBJECTS, shared);
    }

    @Test
    void anInputThatPassesWholeIsItsOwnResult() {
        interner.addAllDiff(first, set(passing.toArray(new CSObj[0])));
        PointsToSet input = held(first);
        SharedFilterResults shared = new SharedFilterResults();
        shared.put(filter, input, filter.apply(edge, input));
        assertSame(input, shared.get(filter, input));
        assertEquals(0, shared.keptObjects(), "the input is not held by the table");
    }

    @Test
    void anotherFilterAndSetsThatAreNotSharedOrSmallHaveNoAnswer() {
        interner.addAllDiff(first, mixed(2, 10));
        PointsToSet input = held(first);
        // one slot: the other filter meets the entry of the first
        SharedFilterResults shared =
                new SharedFilterResults(SharedFilterResults.MAX_KEPT_OBJECTS, 1);
        shared.put(filter, input, filter.apply(edge, input));
        TypeFilter ofObject = new TypeFilter(Objects.requireNonNull(
                lastSolver.getHierarchy().getClass("java.lang.Object")).getType(), lastSolver);
        assertNull(shared.get(ofObject, input));
        PointsToSet own = mixed(2, 10);
        shared.put(filter, own, filter.apply(edge, own));
        assertNull(shared.get(filter, own), "a set that may change");
        interner.addAllDiff(second, mixed(1, 2));
        shared.put(filter, held(second), filter.apply(edge, held(second)));
        assertNull(shared.get(filter, held(second)), "a small set");
        assertNotNull(shared.get(filter, input));
        shared.clear();
        assertNull(shared.get(filter, input));
        assertEquals(0, shared.keptObjects());
    }

    @Test
    void resultsOverTheBoundAreNotKept() {
        interner.addAllDiff(first, mixed(3, 10));
        SharedFilterResults tight = new SharedFilterResults(2, 1);
        tight.put(filter, held(first), filter.apply(edge, held(first)));
        assertNull(tight.get(filter, held(first)));
        assertEquals(0, tight.keptObjects());
    }

    @Test
    void aSetNoPointerHoldsIsGivenUpWithItsResult() throws InterruptedException {
        SharedFilterResults shared = new SharedFilterResults();
        interner.addAllDiff(first, mixed(3, 10));
        shared.put(filter, held(first), filter.apply(edge, held(first)));
        assertEquals(3, shared.keptObjects());
        // the pointer moves on to another set
        interner.addAllDiff(second, mixed(4, 11));
        interner.follow(first, second);
        for (int i = 0; i < 200 && shared.keptObjects() != 0; ++i) {
            System.gc();
            Thread.sleep(10);
            shared.get(filter, held(second));
        }
        assertEquals(0, shared.keptObjects());
    }

    @Test
    void theOptionNeedsSharedSets() {
        assertThrows(RuntimeException.class, () -> Main.main(
                "-cp", "src/test/resources/pta/arraystoregrowth", "-m", "ArrayStoreGrowth",
                "-a", "pta=implicit-entries:false;only-app:true;" + OPTION + ":true"));
    }

    @ParameterizedTest
    @CsvSource({"arraystoregrowth, ArrayStoreGrowth, ci",
            "arraystoregrowth, ArrayStoreGrowth, 1-obj",
            "arraystoredeltas, ArrayStoreDeltas, 1-call",
            "sharedstores, SharedStores, ci",
            "sharedstores, SharedStores, 1-call"})
    void theOptionKeepsTheFacts(String dir, String main, String cs) {
        List<String> off = facts(dir, main, cs, false);
        assertFalse(off.isEmpty(), "no facts");
        assertEquals(String.join("\n", off), String.join("\n", facts(dir, main, cs, true)));
        System.setProperty(FilteredSetCache.VERIFY_PROPERTY, "true");
        assertEquals(String.join("\n", off), String.join("\n", facts(dir, main, cs, true)));
    }

    @Test
    void variablesOfAProgramShareTheResults() {
        facts("sharedstores", "SharedStores", "ci", true);
        String runs = ((DefaultSolver) lastSolver).getFilteredSetCacheForCounters().runsLine();
        assertFalse(runs.contains(" shared_hits=0 "), runs);
    }

    // ---- helpers ----------------------------------------------------------

    private static PointsToSet held(Pointer pointer) {
        return Objects.requireNonNull(pointer.getPointsToSet());
    }

    private PointsToSet mixed(int pass, int fail) {
        return set(Stream.concat(passing.stream().limit(pass), others.stream().limit(fail))
                .toArray(CSObj[]::new));
    }

    private static PointsToSet set(CSObj... objects) {
        PointsToSet pts = lastSolver.makePointsToSet();
        for (CSObj o : objects) {
            pts.addObject(o);
        }
        return pts;
    }

    private static List<CSObj> objectsOf(PointsToSet pts) {
        return new ArrayList<>(pts.getObjects());
    }

    /**
     * @return the new methods, call edges and phase ends of a run in their
     * order, then the final points-to sets of the variables, sorted
     */
    private static List<String> facts(String dir, String main, String cs, boolean on) {
        Probe.EVENTS.clear();
        Main.main("-cp", "src/test/resources/pta/" + dir, "-m", main,
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:true;"
                        + "distinguish-string-constants:all;share-points-to-sets:true;"
                        + "array-store-incremental-filter:true;"
                        + OPTION + ":" + on + ";"
                        + "plugins:[" + Probe.class.getName() + "];");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        List<String> pointsTo = new ArrayList<>();
        for (CSVar v : pta.getCSVars()) {
            pointsTo.add(v + " -> " + objectsOf(lastSolver.getPointsToSetOf(v)));
        }
        pointsTo.sort(null);
        return Stream.concat(Probe.EVENTS.stream(), pointsTo.stream()).toList();
    }

    /**
     * Records what a run finds, in its order. Public with a no-argument
     * constructor: the analysis loads it by name.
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
        public void onPhaseFinish() {
            EVENTS.add("phase end");
        }

        @Override
        public void onFinish() {
            lastSolver = solver;
        }
    }
}
