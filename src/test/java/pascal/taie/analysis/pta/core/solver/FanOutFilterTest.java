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

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;

import java.util.ArrayList;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The solver applies each type filter once per propagated delta, not once
 * per out-edge that carries it, and once for all edges from a source added
 * while its set does not change; a type filter returns a large input whose
 * objects all pass as the result itself.
 */
class FanOutFilterTest {

    /**
     * Per type filter on the pointer flow graph: edges carrying it, its
     * applications.
     */
    private static final List<long[]> EDGES_AND_APPLICATIONS = new ArrayList<>();

    /**
     * Objects of type A and B in solver order, the filter results for guard
     * types A and B, and the size of the input after filtering.
     */
    private static final List<CSObj> INPUT = new ArrayList<>();

    private static final List<CSObj> B_OBJECTS = new ArrayList<>();

    private static PointsToSet input;

    private static PointsToSet passAll;

    private static PointsToSet passSome;

    private static int inputSizeAfter;

    /**
     * Records the counts and filters a large set at the end of the
     * analysis. Public with a no-argument constructor: the analysis loads
     * it by name.
     */
    public static class Record implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            Map<TypeFilter, long[]> edges = new IdentityHashMap<>();
            solver.getCSManager().pointers().forEach((Pointer p) ->
                    p.getOutEdges().forEach(edge -> edge.forEachTransfer(t -> {
                        if (t instanceof TypeFilter filter) {
                            edges.computeIfAbsent(filter, f -> new long[1])[0]++;
                        }
                    })));
            edges.forEach((filter, count) -> EDGES_AND_APPLICATIONS.add(
                    new long[]{count[0], filter.applications()}));

            input = solver.makePointsToSet();
            for (CSObj o : solver.getCSManager().getObjects()) {
                String name = o.getObject().getType().getName();
                if (name.equals("A") || name.equals("B")) {
                    input.addObject(o);
                }
            }
            input.forEach(o -> {
                INPUT.add(o);
                if (o.getObject().getType().getName().equals("B")) {
                    B_OBJECTS.add(o);
                }
            });
            var types = solver.getTypeSystem();
            passAll = new TypeFilter(types.getClassType("A"), solver).apply(null, input);
            passSome = new TypeFilter(types.getClassType("B"), solver).apply(null, input);
            inputSizeAfter = input.size();
        }
    }

    /**
     * Per delta of the cast source of the second fixture, in solver order:
     * the applications of each type filter on its out-edges right after
     * that delta was propagated.
     */
    private static final List<long[]> APPLICATIONS_AFTER_DELTA = new ArrayList<>();

    /**
     * Records the applications of the type filters on the out-edges of a
     * pointer after each of its deltas. Public with a no-argument
     * constructor: the analysis loads it by name.
     */
    public static class RecordDeltas implements Plugin {

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            List<TypeFilter> filters = new ArrayList<>();
            csVar.getOutEdges().forEach(edge -> edge.forEachTransfer(t -> {
                if (t instanceof TypeFilter filter && !filters.contains(filter)) {
                    filters.add(filter);
                }
            }));
            if (!filters.isEmpty()) {
                APPLICATIONS_AFTER_DELTA.add(filters.stream()
                        .mapToLong(TypeFilter::applications).toArray());
            }
        }
    }

    @BeforeAll
    static void analyze() {
        Main.main("-cp", "src/test/resources/pta/fan", "-m", "FanOut",
                "-a", "pta=only-app:true;implicit-entries:false;plugins:["
                        + Record.class.getName() + "]");
        Main.main("-cp", "src/test/resources/pta/fandeltas", "-m", "FanOutDeltas",
                "-a", "pta=only-app:true;implicit-entries:false;plugins:["
                        + RecordDeltas.class.getName() + "]");
    }

    /**
     * The cast edges from one source are added while the source holds the
     * same (empty) set, so they share one application of each filter
     * through the filtered set cache; the single delta of the source adds
     * one more, whatever the number of edges carrying the filter.
     */
    @Test
    void eachFilterIsAppliedOncePerDelta() {
        assertEquals(2, EDGES_AND_APPLICATIONS.size(), "filters for A and B");
        for (long[] counts : EDGES_AND_APPLICATIONS) {
            long edges = counts[0];
            long applications = counts[1];
            assertTrue(edges >= 4, "the fixture needs at least 4 edges per filter, has " + edges);
            // one application shared by the edges added on the unchanged
            // source, one for the single delta of the source pointer
            assertEquals(2, applications,
                    applications + " applications for " + edges + " edges and one delta");
        }
    }

    /**
     * A second delta of the source, which arrives only after the first one
     * was propagated, adds exactly one application of each filter.
     */
    @Test
    void secondDeltaAddsOneApplicationPerFilter() {
        assertEquals(2, APPLICATIONS_AFTER_DELTA.size(), "deltas of the cast source");
        for (int delta = 0; delta < 2; delta++) {
            long[] applications = APPLICATIONS_AFTER_DELTA.get(delta);
            assertEquals(2, applications.length, "filters for C and D");
            for (long n : applications) {
                // one shared application when the edges were added, one per delta so far
                assertEquals(2 + delta, n, "applications after delta " + (delta + 1));
            }
        }
    }

    @Test
    void largeInputWhoseObjectsAllPassIsTheResult() {
        assertTrue(TypeFilter.representation(input) == 2,
                "the input must be held in a bit set, has " + INPUT.size() + " objects");
        assertSame(input, passAll);
    }

    @Test
    void largeInputWithFailingObjectsIsCopiedAndKept() {
        assertNotSame(input, passSome);
        assertEquals(INPUT.size(), inputSizeAfter);
        assertEquals(B_OBJECTS, new ArrayList<>(passSome.getObjects()));
        assertTrue(B_OBJECTS.size() < INPUT.size());
    }
}
