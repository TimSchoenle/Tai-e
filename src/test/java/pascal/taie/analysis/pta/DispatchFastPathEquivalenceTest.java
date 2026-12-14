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
import pascal.taie.World;
import pascal.taie.analysis.pta.CallBatchingEquivalenceTest.Snapshot;
import pascal.taie.language.classes.ClassHierarchyImpl;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code perf-dispatch-fastpath} (s120 pf2) changes no result and no order: with call batching
 * {@code per-object}, {@code batched} and {@code verify}, a solve with the option on gives the same solver
 * events in the same order, the same call edges, reachable methods and points-to sets of every variable as the
 * solve with it off.
 */
class DispatchFastPathEquivalenceTest {

    /**
     * Records, besides the solver events, whether the world hierarchy had the cache on when the solve started.
     */
    public static class FastPathRecorder extends SolverOrderRecorder {

        static boolean onAtStart;

        @Override
        public void onStart() {
            super.onStart();
            onAtStart = ((ClassHierarchyImpl) World.get().getClassHierarchy()).isDispatchFastPathOn();
        }
    }

    /**
     * @param more further options separated by {@code ;}, or empty
     */
    @ParameterizedTest
    @CsvSource(delimiter = '|', value = {
            "blocks | Blocks | ci |", "blocks | Blocks | 1-call |",
            "blocks | Blocks | 2-obj |", "blocks | Blocks | 2-type |",
            // several receiver objects per callee at one call site
            "blocks | SharedCallee | 1-obj |", "blocks | SharedCallee | ci |",
            "lambda | LambdaMix | 2-obj |", "lambda | LambdaSharedReceiver | 1-call |",
            "lambda | LambdaConstructor | ci |",
            "basic | Interface | ci |", "basic | Dispatch | 1-call |",
            "basic | Dispatch | 2-obj |",
            "getters | Getters | ci | trivial-getters:true",
            "blocks | Blocks | 1-call | share-points-to-sets:true;pack-cold-sets:4;"
                    + "pack-cold-deltas:4",
            "misc | Zipper | 2-obj | advanced:zipper",
            "reflection | ReflectiveAction | 1-call | reflection-inference:null;"
                    + "reflection-log:src/test/resources/pta/reflection/ReflectiveAction.log"})
    void fastPathChangesNoResultAndNoOrder(String dir, String main, String cs, String more) {
        List<String> extra = more == null ? List.of() : Arrays.asList(more.split(";"));
        List<String> withFastPath = new ArrayList<>(extra);
        withFastPath.add("perf-dispatch-fastpath:true");
        for (String mode : List.of("per-object", "batched", "verify")) {
            Snapshot off = CallBatchingEquivalenceTest.run(dir, main, cs, mode, extra,
                    FastPathRecorder.class);
            assertTrue(off.events().size() > 0, "the solve records events");
            assertFalse(FastPathRecorder.onAtStart, mode + ": off, the solver leaves the cache off");
            Snapshot on = CallBatchingEquivalenceTest.run(dir, main, cs, mode, withFastPath,
                    FastPathRecorder.class);
            assertTrue(FastPathRecorder.onAtStart, mode + ": the solver turns the cache on for its solve");
            assertFalse(((ClassHierarchyImpl) World.get().getClassHierarchy()).isDispatchFastPathOn(),
                    mode + ": and off at its end");
            assertEquals(off.events(), on.events(), mode + ": solver events in order");
            assertEquals(off.edges(), on.edges(), mode + ": call edges");
            assertEquals(off.reached(), on.reached(), mode + ": reachable methods");
            assertEquals(off.pointsTo(), on.pointsTo(), mode + ": points-to sets");
        }
    }
}
