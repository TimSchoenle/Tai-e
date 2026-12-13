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

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.analysis.pta.CallBatchingEquivalenceTest.Snapshot;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code perf-receiver-runs} (s120 pf6) changes no result and no
 * order: with every call batching mode a solve with the option on gives the
 * same solver events in the same order, the same call edges, reachable
 * methods and points-to sets of every variable as the solve with it off.
 */
class ReceiverRunsEquivalenceTest {

    /**
     * Sets an object guard that takes each object at its first add, its
     * allocation, and refuses every third object at each later one.
     */
    public static class GuardingRecorder extends SolverOrderRecorder {

        static final List<String> ASKED = new ArrayList<>();

        static int refused;

        private final Set<CSObj> seen = Sets.newSet();

        @Override
        public void setSolver(Solver solver) {
            super.setSolver(solver);
            ASKED.clear();
            refused = 0;
            solver.setObjectGuard(obj -> {
                ASKED.add(obj.toString());
                boolean takes = seen.add(obj) || obj.getIndex() % 3 != 0;
                refused += takes ? 0 : 1;
                return takes;
            });
        }
    }

    /**
     * The object guard is asked for the same objects in the same order, and
     * a receiver it refuses reaches no {@code this} variable.
     */
    @Test
    void theObjectGuardDecidesOnEachReceiver() {
        for (String getters : List.of("getter-inlining:false", "getter-inlining:all")) {
            Snapshot off = CallBatchingEquivalenceTest.run("blocks", "ManyReceivers", "ci",
                    "batched", List.of(getters), GuardingRecorder.class);
            List<String> askedOff = List.copyOf(GuardingRecorder.ASKED);
            assertTrue(GuardingRecorder.refused > 10, "refused " + GuardingRecorder.refused);
            Snapshot on = CallBatchingEquivalenceTest.run("blocks", "ManyReceivers", "ci",
                    "batched", List.of(getters, "perf-receiver-runs:true"), GuardingRecorder.class);
            assertEquals(askedOff, GuardingRecorder.ASKED, getters + ": guard calls in order");
            assertEquals(off, on, getters);
        }
    }

    /**
     * @param more further options separated by {@code ;}, or empty
     */
    @ParameterizedTest
    @CsvSource(delimiter = '|', value = {
            "blocks | Blocks | ci |", "blocks | Blocks | 1-call |",
            "blocks | Blocks | 2-obj |", "blocks | Blocks | 2-type |",
            "blocks | Blocks | ci | call-hubs:true",
            // several receiver objects per callee at one call site
            "blocks | SharedCallee | 1-obj |", "blocks | SharedCallee | ci |",
            "blocks | ManyReceivers | ci |", "blocks | ManyReceivers | 1-obj |",
            "blocks | ManyReceivers | 1-call |",
            "blocks | ManyReceivers | ci | getter-inlining:all;copies-per-call-site:true",
            // with the object guard of the lambda creation contexts
            "blocks | ManyReceivers | ci | getter-inlining:all-lambda;"
                    + "lambda-creation-contexts:all-static",
            "lambda | LambdaMix | ci | lambda-creation-contexts:all-static",
            "blocks | ManyReceivers | ci | share-points-to-sets:true;pfg-transfer-union:true;"
                    + "pfg-cycle-collapse:true;pack-pending-deltas:true;"
                    + "pending-merge-memo:true;word-merges:true;pack-cold-deltas:4",
            "lambda | LambdaMix | 2-obj |", "lambda | LambdaMix | ci |",
            "lambda | LambdaSharedReceiver | 1-call |",
            "lambda | LambdaConstructor | ci |",
            "basic | Interface | ci |", "basic | Dispatch | 1-call |",
            "basic | Dispatch | 2-obj |",
            "getters | Getters | ci | trivial-getters:true",
            "getters | Getters | ci | getter-inlining:all",
            "getters | Getters | 1-obj | getter-inlining:true",
            "getters | Getters | 1-call | getter-inlining:true",
            "blocks | Blocks | 1-call | share-points-to-sets:true;pack-cold-sets:4;"
                    + "pack-cold-deltas:4;pack-pending-deltas:true",
            "blocks | SharedCallee | ci | share-points-to-sets:true;pfg-transfer-union:true;"
                    + "pfg-cycle-collapse:true;pack-pending-deltas:true;pending-merge-memo:true;word-merges:true",
            "misc | Zipper | 2-obj | advanced:zipper",
            "reflection | ReflectiveAction | 1-call | reflection-inference:null;"
                    + "reflection-log:src/test/resources/pta/reflection/ReflectiveAction.log"})
    void runsChangeNoResultAndNoOrder(String dir, String main, String cs, String more) {
        List<String> extra = more == null ? List.of() : Arrays.asList(more.split(";"));
        List<String> withRuns = new ArrayList<>(extra);
        withRuns.add("perf-receiver-runs:true");
        for (String mode : List.of("per-object", "batched", "verify")) {
            if (mode.equals("per-object") && extra.contains("call-hubs:true")) {
                continue;
            }
            Snapshot off = CallBatchingEquivalenceTest.run(dir, main, cs, mode, extra);
            assertTrue(off.events().size() > 0, "the solve records events");
            Snapshot on = CallBatchingEquivalenceTest.run(dir, main, cs, mode, withRuns);
            assertEquals(off.events(), on.events(), mode + ": solver events in order");
            assertEquals(off.edges(), on.edges(), mode + ": call edges");
            assertEquals(off.reached(), on.reached(), mode + ": reachable methods");
            assertEquals(off.pointsTo(), on.pointsTo(), mode + ": points-to sets");
        }
    }
}
