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

package pascal.taie.analysis.pta;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.analysis.pta.CallBatchingEquivalenceTest.Snapshot;
import pascal.taie.analysis.pta.core.cs.element.MapBasedCSManager;

import java.util.ArrayList;
import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;

/**
 * The options {@code pfg-shared-array-edges} and {@code pfg-other-edge-tags}
 * change no result and no order: a solve with them gives the same solver
 * events in the same order, call edges, reachable methods and points-to sets
 * as one without them.
 */
class SharedArrayEdgesTest {

    private static final List<String> OPTIONS =
            List.of("pfg-shared-array-edges:true", "pfg-other-edge-tags:true");

    @ParameterizedTest
    @CsvSource(delimiter = '|', value = {
            "arraymerge | ArrayMerge | ci", "arraymerge | ArrayMergeOrder | ci",
            "arraystore | ArrayStore | 2-obj", "arraystoredeltas | ArrayStoreDeltas | ci",
            "arraystoregrowth | ArrayStoreGrowth | ci", "arraywriters | ArrayWriters | 1-call",
            "basic | Array | ci", "basic | MultiArray | 2-obj", "basic | RedBlackBST | 1-obj"})
    void sharingChangesNoResultAndNoOrder(String dir, String main, String cs) {
        for (List<String> base : List.of(List.<String>of(), List.of("pfg-transfer-union:true"),
                List.of("pfg-transfer-union:true", "share-points-to-sets:true",
                        "pfg-cycle-collapse:true"))) {
            Snapshot off = CallBatchingEquivalenceTest.run(dir, main, cs, "batched", base,
                    SolverOrderRecorder.class);
            assertFalse(off.events().isEmpty(), "the solve records events");
            assertNull(MapBasedCSManager.sharedEdgeCounters());
            List<String> with = new ArrayList<>(base);
            with.addAll(OPTIONS);
            Snapshot on = CallBatchingEquivalenceTest.run(dir, main, cs, "batched", with,
                    SolverOrderRecorder.class);
            String counters = MapBasedCSManager.sharedEdgeCounters();
            assertNotNull(counters);
            assertFalse(counters.startsWith("edges=0 "), "some edges are shared");
            assertEquals(off.events(), on.events(), base + ": solver events in order");
            assertEquals(off.edges(), on.edges(), base + ": call edges");
            assertEquals(off.reached(), on.reached(), base + ": reachable methods");
            assertEquals(off.pointsTo(), on.pointsTo(), base + ": points-to sets");
        }
    }
}
