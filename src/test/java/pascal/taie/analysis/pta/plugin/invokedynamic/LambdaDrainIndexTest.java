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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.Type;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The receiver type indexes of a drain change nothing but the number of
 * dispatches: the solver events, in order, and the known slots of every
 * target equal those of a run that visits every type of the variable for a
 * new target. The reference run has the option
 * {@code lambda-receiver-type-indexes} off; the verify mode of the other
 * runs also compares each grouping with the one over every type.
 */
class LambdaDrainIndexTest {

    private static final String VERIFY = "spd.lambda.verify";

    private enum Mode {
        /** The reference: the option off, so every type is visited. */
        SCAN,
        /** The indexes as they are. */
        DEFAULT,
        /** Indexes from the first scan on, of any size. */
        EAGER,
        /** Indexes of which only the newest is kept. */
        EVICTED,
        /** Like EAGER, but the first answer by an index with calls still queued throws. */
        THROWS
    }

    @AfterEach
    void reset() {
        System.clearProperty(VERIFY);
    }

    @ParameterizedTest
    @CsvSource({"LambdaReceiverTypes,ci,false", "LambdaReceiverTypes,1-obj,false",
            "LambdaReceiverTypes,1-call,false", "LambdaReceiverTypes,ci,true",
            "LambdaReceiver,ci,false", "LambdaReceiver,ci,true"})
    void indexesKeepOrderAndKnownSlots(String main, String cs, boolean sharedGroups)
            throws ReflectiveOperationException {
        System.clearProperty(VERIFY);
        Run scan = run(main, cs, sharedGroups, Mode.SCAN);
        assertFalse(scan.knownSlots().isEmpty(), "no known slots");
        for (boolean verify : new boolean[]{false, true}) {
            if (verify) {
                System.setProperty(VERIFY, "true");
            }
            for (Mode mode : new Mode[]{Mode.DEFAULT, Mode.EAGER, Mode.EVICTED}) {
                Run run = run(main, cs, sharedGroups, mode);
                String what = mode + " verify=" + verify;
                assertEquals(String.join("\n", scan.events()),
                        String.join("\n", run.events()), what);
                assertEquals(scan.knownSlots(), run.knownSlots(), what);
                assertEquals(scan.pointsTo(), run.pointsTo(), what);
                assertEquals(scan.enterFullScan(), run.enterFullScan(), what);
                assertEquals(0, run.heldOutsideDrains(), what);
            }
        }
    }

    /**
     * The fixture has enough types and targets on one variable in one drain
     * for the default index, so the equalities above compare runs that
     * differ.
     */
    @Test
    void indexesSaveDispatches() throws ReflectiveOperationException {
        Run scan = run("LambdaReceiverTypes", "ci", false, Mode.SCAN);
        Run indexed = run("LambdaReceiverTypes", "ci", false, Mode.DEFAULT);
        Run eager = run("LambdaReceiverTypes", "ci", false, Mode.EAGER);
        String counts = scan.enterCalls() + ", " + indexed.enterCalls() + ", "
                + eager.enterCalls();
        assertTrue(indexed.enterCalls() < scan.enterCalls(), counts);
        assertTrue(eager.enterCalls() < indexed.enterCalls(), counts);
        assertTrue(eager.enterCalls() > 0, counts);
        // of the dispatches saved, some are the drain's
        assertTrue(indexed.counters().drainSkipped() > 0, counts);
        assertTrue(eager.counters().drainSkipped() > indexed.counters().drainSkipped(), counts);
        assertEquals(0, scan.counters().drainIndexed() + scan.counters().drainScans(), counts);
    }

    /**
     * The new targets of two receiver variables interleave in one drain:
     * with room for one index, each index drops the other's, which is built
     * again for the next target.
     */
    @Test
    void indexesAreDroppedAndBuiltAgainInOneDrain() throws ReflectiveOperationException {
        LambdaCounters c = run("LambdaReceiverTypes", "ci", false, Mode.EVICTED).counters();
        String line = c.line(List.of());
        assertTrue(c.drainIndexesDropped() > 0, line);
        assertTrue(c.drainIndexesRebuilt() > 0, line);
        LambdaCounters eager = run("LambdaReceiverTypes", "ci", false, Mode.EAGER).counters();
        line = eager.line(List.of());
        assertEquals(0, eager.drainIndexesDropped(), line);
        assertTrue(eager.drainIndexed() > 0, line);
        assertEquals(0, eager.drainScans(), line);
    }

    /**
     * A call that throws inside a drain leaves no index, no entry in a
     * grouping, no queued call and no running drain.
     */
    @Test
    void nothingIsLeftWhenADrainThrows() throws ReflectiveOperationException {
        Throwable thrown = assertThrows(Throwable.class,
                () -> run("LambdaReceiverTypes", "ci", false, Mode.THROWS));
        boolean fault = false;
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            fault |= Probe.FAULT.equals(t.getMessage());
        }
        assertTrue(fault, () -> "another failure: " + thrown);
        assertTrue(Probe.drainingAtFault, "thrown outside a drain");
        assertTrue(Probe.heldAtFault > 0, "nothing was held at the fault");
        LambdaAnalysis lambda = Probe.lambdaAnalysis();
        assertEquals(0, Probe.held(lambda));
        assertTrue(Probe.ownHeldAtFault > 0, "no own call index was held at the fault");
        assertEquals(0, Probe.ownHeld());
        assertEquals(false, field(lambda, "drainingLambdaReceiverCalls"));
        assertTrue(Probe.queuedAtFault > 0, "no call was queued at the fault");
        assertEquals(0, Probe.queued());
    }

    private record Run(List<String> events, List<String> knownSlots, List<String> pointsTo,
                       long enterCalls, long enterFullScan, int heldOutsideDrains, LambdaCounters counters) {
    }

    /**
     * Without the option {@code lambda-deterministic-order} the order of the
     * facts follows identity hash codes, but the facts stay the same.
     */
    @Test
    void indexesKeepTheFactsWithoutTheDeterministicOrder() throws ReflectiveOperationException {
        List<String> scan = factsOf(run("LambdaReceiverTypes", "ci", false, Mode.SCAN, false));
        assertFalse(scan.isEmpty(), "no facts");
        System.setProperty(VERIFY, "true");
        for (Mode mode : new Mode[]{Mode.DEFAULT, Mode.EAGER, Mode.EVICTED}) {
            Run run = run("LambdaReceiverTypes", "ci", false, mode, false);
            assertEquals(scan, factsOf(run), mode.toString());
            if (mode == Mode.EAGER) {
                assertTrue(run.counters().drainIndexed() > 0, mode.toString());
            }
        }
    }

    private static List<String> factsOf(Run run) {
        // the points-to events follow the order, the final sets do not
        return Stream.concat(
                run.events().stream().filter(e -> !e.startsWith("pts ")).sorted(),
                run.pointsTo().stream()).toList();
    }

    private static Run run(String main, String cs, boolean sharedGroups, Mode mode)
            throws ReflectiveOperationException {
        return run(main, cs, sharedGroups, mode, true);
    }

    private static Run run(String main, String cs, boolean sharedGroups, Mode mode,
                           boolean deterministicOrder) throws ReflectiveOperationException {
        Probe.mode = mode;
        Probe.heldOutsideDrains = 0;
        Probe.heldAtFault = 0;
        Probe.ownHeldAtFault = 0;
        Probe.queuedAtFault = 0;
        Probe.drainingAtFault = false;
        Probe.counters = new LambdaCounters();
        Probe.EVENTS.clear();
        Probe.KNOWN_SLOTS.clear();
        Main.main("-cp", "src/test/resources/pta/lambda", "-m", main,
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:true;"
                        + "handle-invokedynamic:true;"
                        + (mode == Mode.SCAN ? "lambda-receiver-type-indexes:false;" : "")
                        + "lambda-deterministic-order:" + deterministicOrder + ";"
                        + "share-points-to-sets:" + sharedGroups + ";"
                        + "lambda-shared-receiver-groups:" + sharedGroups + ";"
                        + "plugins:[" + Probe.class.getName() + "];");
        LambdaAnalysis lambda = Probe.lambdaAnalysis();
        return new Run(List.copyOf(Probe.EVENTS), List.copyOf(Probe.KNOWN_SLOTS),
                LambdaOwnCallIndexTest.pointsTo(),
                (long) field(lambda, "enterCalls"), (long) field(lambda, "enterFullScan"),
                Probe.heldOutsideDrains, Probe.counters);
    }

    private static Object field(Object owner, String name) throws ReflectiveOperationException {
        for (Class<?> c = owner.getClass(); c != null; c = c.getSuperclass()) {
            try {
                Field f = c.getDeclaredField(name);
                f.setAccessible(true);
                return f.get(owner);
            } catch (NoSuchFieldException e) {
                // declared in a superclass
            }
        }
        throw new NoSuchFieldException(name);
    }

    /**
     * Sets the indexes of the run's {@link LambdaAnalysis} and records the
     * solver events in order and, at each phase end, the known slots.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        static final List<String> KNOWN_SLOTS = new ArrayList<>();

        static final String FAULT = "LambdaDrainIndexTest fault";

        private static Mode mode = Mode.DEFAULT;

        /**
         * The most entries held at a solver event outside a drain.
         */
        private static int heldOutsideDrains;

        private static int heldAtFault;

        private static int ownHeldAtFault;

        private static int queuedAtFault;

        private static boolean drainingAtFault;

        private static LambdaCounters counters = new LambdaCounters();

        private static Solver solver;

        @Override
        public void setSolver(Solver solver) {
            Probe.solver = solver;
        }

        @Override
        public void onStart() {
            ClassHierarchy hierarchy = World.get().getClassHierarchy();
            JClass object = Objects.requireNonNull(hierarchy.getJREClass(ClassNames.OBJECT));
            ReceiverTypeIndexes indexes = switch (mode) {
                case SCAN, DEFAULT -> new ReceiverTypeIndexes(hierarchy, object, counters);
                case EAGER -> new ReceiverTypeIndexes(
                        hierarchy, object, 0, 0, Long.MAX_VALUE, counters);
                case EVICTED -> new ReceiverTypeIndexes(hierarchy, object, 0, 0, 0, counters);
                case THROWS -> new ReceiverTypeIndexes(
                        hierarchy, object, 0, 0, Long.MAX_VALUE, counters) {
                    @Override
                    @Nullable
                    Slots slotsFor(ReceiverGroups<Type, ?> groups, JClass declaringClass) {
                        Slots slots = super.slotsFor(groups, declaringClass);
                        if (slots != null && queued() > 0) {
                            queuedAtFault = queued();
                            heldAtFault = indexCount();
                            ownHeldAtFault = ownHeld();
                            drainingAtFault = isDraining();
                            throw new IllegalStateException(FAULT);
                        }
                        return slots;
                    }
                };
            };
            try {
                Field f = LambdaAnalysis.class.getDeclaredField("typeIndexes");
                f.setAccessible(true);
                f.set(lambdaAnalysis(), indexes);
                if (mode == Mode.THROWS) {
                    // the call that starts the drain is held there
                    f = LambdaAnalysis.class.getDeclaredField("ownTypeIndexes");
                    f.setAccessible(true);
                    f.set(lambdaAnalysis(), new OwnCallTypeIndexes(
                            hierarchy, object, 0, 0, Long.MAX_VALUE, null));
                }
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot set the indexes", e);
            }
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            EVENTS.add("method " + csMethod);
            recordHeld();
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EVENTS.add("edge " + edge);
            recordHeld();
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            StringBuilder line = new StringBuilder("pts ").append(csVar);
            pts.forEach(obj -> line.append(' ').append(obj));
            EVENTS.add(line.toString());
            recordHeld();
        }

        @Override
        public void onPhaseFinish() {
            recordHeld();
            List<String> lines = new ArrayList<>();
            try {
                Map<?, ?> byVar = (Map<?, ?>) field(lambdaAnalysis(), "targetsByVar");
                for (Map.Entry<?, ?> e : byVar.entrySet()) {
                    for (Object target : (Object[]) field(e.getValue(), "byRef")) {
                        if (target instanceof ReceiverTargets.Target t) {
                            lines.add(e.getKey() + " " + t.ref() + " " + Arrays.toString(
                                    Arrays.copyOf(t.knownSlots(), t.knownCount())));
                        }
                    }
                }
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot read the known slots", e);
            }
            lines.sort(null);
            KNOWN_SLOTS.addAll(lines);
        }

        /**
         * @return the number of groupings the own call indexes hold
         */
        private static int ownHeld() {
            try {
                return ((OwnCallTypeIndexes) field(lambdaAnalysis(), "ownTypeIndexes"))
                        .groupings().size();
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot read the own call indexes", e);
            }
        }

        /**
         * @return the number of entries of the queue of receiver lists
         */
        private static int queued() {
            try {
                return ((Collection<?>) field(lambdaAnalysis(), "lambdaReceiverCalls")).size();
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot read the queue", e);
            }
        }

        private static boolean isDraining() {
            try {
                return (boolean) field(lambdaAnalysis(), "drainingLambdaReceiverCalls");
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot read the drain state", e);
            }
        }

        private static void recordHeld() {
            if (isDraining()) {
                return;
            }
            try {
                heldOutsideDrains = Math.max(heldOutsideDrains, held(lambdaAnalysis()));
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot read the indexes", e);
            }
        }

        /**
         * @return the entries the indexes hold, and the groupings of the
         * receiver variables that hold one
         */
        static int held(LambdaAnalysis lambda) throws ReflectiveOperationException {
            int held = ((ReceiverTypeIndexes) field(lambda, "typeIndexes")).size();
            for (Object e : ((Map<?, ?>) field(lambda, "recvByType")).values()) {
                if (((ReceiverGroupCache.Entry<?, ?>) e).groups().drainEntry != null) {
                    ++held;
                }
            }
            return held;
        }

        private static LambdaAnalysis lambdaAnalysis() throws ReflectiveOperationException {
            for (Object plugin : (List<?>) field(field(solver, "plugin"), "allPlugins")) {
                if (plugin instanceof LambdaAnalysis lambda) {
                    return lambda;
                }
            }
            throw new AssertionError("no LambdaAnalysis");
        }
    }
}
