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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.World;
import pascal.taie.analysis.pta.CallBatchingEquivalenceTest.Snapshot;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.language.classes.ClassHierarchyImpl;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;

/**
 * Option {@code perf-receiver-splits} changes no result, and no order of the solver's events but where
 * the receiver decides the callee's context: there the receivers of one callee pass one after the other.
 */
class ReceiverSplitsEquivalenceTest {

    private static final String VERIFY = "spd.receiversplits.verify";

    public static class Recorder extends SolverOrderRecorder {

        private static DefaultSolver solver;

        @Override
        public void setSolver(Solver solver) {
            Recorder.solver = (DefaultSolver) solver;
        }
    }

    /**
     * Drops the hierarchy's answers at every new method, as a class added in the middle of a solve does.
     */
    public static class ChangingHierarchy extends Recorder {

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            super.onNewCSMethod(csMethod);
            ClassHierarchyImpl hierarchy = (ClassHierarchyImpl) World.get().getClassHierarchy();
            hierarchy.setDefaultClassLoader(hierarchy.getDefaultClassLoader());
        }
    }

    @AfterEach
    void verifyOff() {
        System.clearProperty(VERIFY);
    }

    /**
     * @param more further options separated by {@code ;}, or empty
     */
    @ParameterizedTest
    @CsvSource(delimiter = '|', value = {
            "basic | ManyReceivers | ci |", "basic | ManyReceivers | 1-call |",
            "basic | ManyReceivers | 2-obj |", "basic | ManyReceivers | 1-type |",
            "basic | ManyReceivers | ci | trivial-getters:true",
            "basic | ManyReceivers | 1-call | getter-inlining:all-lambda;call-hubs:true;perf-dispatch-fastpath:true",
            "basic | ManyReceivers | ci | pfg-plugin-flows:true;share-points-to-sets:true;pack-cold-deltas:4",
            "blocks | Blocks | 1-call |", "lambda | LambdaMix | 2-obj |"})
    void splitsChangeNoResultAndNoOrder(String dir, String main, String cs, String more) {
        List<String> off = new ArrayList<>(more == null ? List.of() : Arrays.asList(more.split(";")));
        off.add("perf-receiver-runs:true");
        List<String> on = new ArrayList<>(off);
        on.add("perf-receiver-splits:true");
        for (Class<? extends SolverOrderRecorder> plugin
                : List.of(Recorder.class, ChangingHierarchy.class)) {
            Snapshot expected = CallBatchingEquivalenceTest.run(dir, main, cs, "batched", off, plugin);
            assertFalse(expected.events().isEmpty(), "the solve records events");
            assertEquals("off", Recorder.solver.receiverSplitsLine());
            for (boolean verify : new boolean[] {false, true}) {
                System.setProperty(VERIFY, Boolean.toString(verify));
                Snapshot found = CallBatchingEquivalenceTest.run(dir, main, cs,
                        verify ? "verify" : "batched", on, plugin);
                assertEquals(expected.edges(), found.edges(), "call edges");
                assertEquals(expected.reached(), found.reached(), "reachable methods");
                assertEquals(expected.pointsTo(), found.pointsTo(), "points-to sets");
                if (!cs.endsWith("-obj") || !main.equals("ManyReceivers")) {
                    assertEquals(expected.events(), found.events(), "solver events in order");
                }
                assertEquals(main.equals("ManyReceivers"),
                        !Recorder.solver.receiverSplitsLine().startsWith("repeats=0 "),
                        Recorder.solver::receiverSplitsLine);
            }
        }
    }
}
