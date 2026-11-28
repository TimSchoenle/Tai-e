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

import java.util.ArrayList;
import java.util.List;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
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
