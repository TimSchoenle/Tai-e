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
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.MethodHandle;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.ClassBuilds;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.Type;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The receiver type indexes of a call site's own calls change nothing but
 * the number of dispatches: the solver events, in order, and the known slots
 * of every target equal those of a run with the option
 * {@code lambda-receiver-type-indexes} off. What they hold is a grouping of a receiver variable,
 * and nothing after a new points-to set of one, at a phase end, after the
 * solve and after a call that throws.
 */
class LambdaOwnCallIndexTest {

    private static final String VERIFY = "spd.lambda.verify";

    private enum Mode {
        /** The reference: the option off, so every type is visited. */
        SCAN,
        /** The indexes as they are. */
        DEFAULT,
        /** Indexes from the first scan on, of any size. */
        EAGER,
        /** No index fits the bound. */
        TOO_LARGE,
        /** Like EAGER, but the first answer by an index throws. */
        THROWS,
        /** The option off: neither indexes are asked. */
        OFF,
        /** Like EAGER, also in the drains. */
        BOTH_EAGER
    }

    @AfterEach
    void reset() {
        System.clearProperty(VERIFY);
    }

    @ParameterizedTest
    @CsvSource({"LambdaOwnCallTypes,ci,false", "LambdaOwnCallTypes,1-obj,false",
            "LambdaOwnCallTypes,1-call,false", "LambdaOwnCallTypes,ci,true",
            "LambdaReceiverTypes,ci,false", "LambdaReceiverTypes,ci,true",
            "LambdaReceiver,ci,false"})
    void indexesKeepOrderAndKnownSlots(String main, String cs, boolean sharedGroups)
            throws ReflectiveOperationException {
        System.clearProperty(VERIFY);
        Run scan = run(main, cs, sharedGroups, Mode.SCAN);
        assertFalse(scan.knownSlots().isEmpty(), "no known slots");
        for (boolean verify : new boolean[]{false, true}) {
            if (verify) {
                System.setProperty(VERIFY, "true");
            }
            for (Mode mode : new Mode[]{Mode.DEFAULT, Mode.EAGER, Mode.TOO_LARGE}) {
                Run run = run(main, cs, sharedGroups, mode);
                String what = mode + " verify=" + verify;
                assertEquals(String.join("\n", scan.events()),
                        String.join("\n", run.events()), what);
                assertEquals(scan.knownSlots(), run.knownSlots(), what);
                assertEquals(scan.pointsTo(), run.pointsTo(), what);
                assertEquals(scan.enterFullScan(), run.enterFullScan(), what);
                assertEquals(List.of(), run.leaks(), what);
                LambdaCounters c = run.counters();
                // every call the scan makes is made or counted as skipped
                assertEquals(scan.enterCalls(),
                        run.enterCalls() + c.ownSkipped() + c.drainSkipped(), what);
            }
        }
    }

    /**
     * The fixture has enough types and own new targets on one variable for
     * the default index, also after the variable's grouping has grown, so
     * the equalities above compare runs that differ.
     */
    @Test
    void indexesSaveDispatches() throws ReflectiveOperationException {
        Run scan = run("LambdaOwnCallTypes", "ci", false, Mode.SCAN);
        Run indexed = run("LambdaOwnCallTypes", "ci", false, Mode.DEFAULT);
        Run eager = run("LambdaOwnCallTypes", "ci", false, Mode.EAGER);
        Run tooLarge = run("LambdaOwnCallTypes", "ci", false, Mode.TOO_LARGE);
        String counts = scan.enterCalls() + ", " + indexed.enterCalls() + ", "
                + eager.enterCalls() + ": " + eager.counters().line(List.of());
        assertTrue(indexed.enterCalls() < scan.enterCalls(), counts);
        assertTrue(eager.enterCalls() < indexed.enterCalls(), counts);
        assertTrue(indexed.counters().ownIndexed() > 0, counts);
        assertTrue(indexed.counters().ownSkipped() > 0, counts);
        assertTrue(eager.mostHeld() > 0, counts);
        assertTrue(eager.mostTypes() > eager.leastTypes(),
                "no index after the grouping has grown: " + counts);
        assertEquals(scan.enterCalls(),
                tooLarge.enterCalls() + tooLarge.counters().drainSkipped());
        assertEquals(0, tooLarge.counters().ownIndexed());
        assertEquals(0, tooLarge.counters().ownSkipped());
    }

    @Test
    void nothingIsHeldWhenAnOwnCallThrows() throws ReflectiveOperationException {
        Throwable thrown = assertThrows(Throwable.class,
                () -> run("LambdaOwnCallTypes", "ci", false, Mode.THROWS));
        boolean fault = false;
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            fault |= Probe.FAULT.equals(t.getMessage());
        }
        assertTrue(fault, () -> "another failure: " + thrown);
        assertTrue(Probe.heldAtFault > 0, "nothing was held at the fault");
        assertEquals(List.of(), Probe.ORPHANS, "targets without an invocation");
        assertEquals(0, Probe.own().groupings().size());
    }

    /**
     * Without the option {@code lambda-receiver-type-indexes} no index is
     * asked or built, and every type is visited; with the indexes of the own
     * calls and of the drains together, as they are and eager, the events in
     * order, the known slots and the points-to sets are the same.
     */
    @ParameterizedTest
    @CsvSource({"LambdaOwnCallTypes,ci,false", "LambdaOwnCallTypes,1-obj,false",
            "LambdaReceiverTypes,ci,false", "LambdaReceiverTypes,ci,true",
            "LambdaBothCallTypes,ci,false", "LambdaBothCallTypes,ci,true",
            "LambdaReceiver,ci,false"})
    void bothIndexesTogetherEqualTheOptionOff(String main, String cs, boolean sharedGroups)
            throws ReflectiveOperationException {
        Run off = run(main, cs, sharedGroups, Mode.OFF);
        assertFalse(off.knownSlots().isEmpty(), "no known slots");
        assertEquals(0, Probe.asks, "asked although the option is off");
        assertEquals(0, off.mostHeld(), "held although the option is off");
        assertTrue(off.counters().line(List.of()).contains(
                " own_scans=0 own_indexed=0 own_not_indexable=0 own_skipped=0"
                        + " own_groupings=0 own_indexes=0 "), "counted with the option off");
        for (Mode mode : new Mode[]{Mode.DEFAULT, Mode.BOTH_EAGER}) {
            Run run = run(main, cs, sharedGroups, mode);
            assertEquals(String.join("\n", off.events()),
                    String.join("\n", run.events()), mode.toString());
            assertEquals(off.knownSlots(), run.knownSlots(), mode.toString());
            assertEquals(off.pointsTo(), run.pointsTo(), mode.toString());
            assertEquals(off.enterFullScan(), run.enterFullScan(), mode.toString());
            if (mode == Mode.BOTH_EAGER) {
                assertTrue(Probe.asks > 0, "the indexes are not asked");
                LambdaCounters c = run.counters();
                assertTrue(c.ownIndexed() + c.drainIndexed() > 0, c.line(List.of()));
                assertEquals(off.enterCalls(),
                        run.enterCalls() + c.ownSkipped() + c.drainSkipped());
                if (!main.equals("LambdaReceiver")) {
                    assertTrue(c.ownSkipped() + c.drainSkipped() > 0, c.line(List.of()));
                }
                if (main.equals("LambdaBothCallTypes")) {
                    assertTrue(c.ownSkipped() > 0, c.line(List.of()));
                    assertTrue(c.drainSkipped() > 0, c.line(List.of()));
                }
            }
        }
    }

    /**
     * With a subtype index that is unusable (here for a cycle of two
     * interfaces) both indexes are asked and leave nothing out, and the
     * events in order, the known slots and the points-to sets are those of
     * the option off.
     */
    @Test
    void anUnusableSubtypeIndexLeavesNothingOut() throws ReflectiveOperationException {
        Probe.cycle = true;
        try {
            Run off = run("LambdaReceiverTypes", "ci", false, Mode.OFF);
            assertFalse(World.get().getClassHierarchy().hasUsableSubtypeIndex());
            for (Mode mode : new Mode[]{Mode.DEFAULT, Mode.BOTH_EAGER}) {
                Run run = run("LambdaReceiverTypes", "ci", false, mode);
                assertFalse(World.get().getClassHierarchy().hasUsableSubtypeIndex());
                assertEquals(String.join("\n", off.events()),
                        String.join("\n", run.events()), mode.toString());
                assertEquals(off.knownSlots(), run.knownSlots(), mode.toString());
                assertEquals(off.pointsTo(), run.pointsTo(), mode.toString());
                assertEquals(off.enterCalls(), run.enterCalls(), mode.toString());
                LambdaCounters c = run.counters();
                assertEquals(0, c.ownIndexed() + c.drainIndexed(), c.line(List.of()));
                if (mode == Mode.BOTH_EAGER) {
                    assertTrue(Probe.asks > 0, "the indexes are not asked");
                }
            }
        } finally {
            Probe.cycle = false;
        }
    }

    /**
     * The classes that a solve adds to the hierarchy are built in it, so the
     * count of builds tells the indexes of each of them.
     */
    @Test
    void aClassThatASolveAddsIsBuiltInIt() throws ReflectiveOperationException {
        run("LambdaAddedInterfaces", "ci", false, Mode.DEFAULT);
        long added = World.get().getClassHierarchy().allClasses().count()
                - Probe.classesAtStart;
        int builds = ClassBuilds.count() - Probe.buildsAtStart;
        assertTrue(added > 0, "the fixture adds no class");
        assertTrue(builds >= added, added + " added, but " + builds + " built");
    }

    private record Run(List<String> events, List<String> knownSlots, List<String> pointsTo,
                       long enterCalls, long enterFullScan, List<String> leaks, int mostHeld,
                       int leastTypes, int mostTypes, LambdaCounters counters) {
    }

    /**
     * @return the points-to set of each CS variable at the end of the last
     * solve, as sorted lines
     */
    static List<String> pointsTo() {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        List<String> lines = new ArrayList<>();
        for (CSVar v : pta.getCSVars()) {
            PointsToSet pts = v.getPointsToSet();
            lines.add(v + " -> " + (pts == null ? List.of()
                    : pts.objects().map(Object::toString).sorted().toList()));
        }
        lines.sort(null);
        assertTrue(lines.stream().anyMatch(l -> !l.endsWith("[]")), "no points-to sets");
        return lines;
    }

    /**
     * Without the option {@code lambda-deterministic-order} the order of the
     * facts follows identity hash codes, but the facts stay the same.
     */
    @Test
    void indexesKeepTheFactsWithoutTheDeterministicOrder() throws ReflectiveOperationException {
        for (String main : List.of("LambdaOwnCallTypes", "LambdaReceiverTypes")) {
            List<String> scan = factsOf(run(main, "ci", false, Mode.SCAN, false));
            assertFalse(scan.isEmpty(), "no facts");
            System.setProperty(VERIFY, "true");
            for (Mode mode : new Mode[]{Mode.OFF, Mode.DEFAULT, Mode.EAGER, Mode.BOTH_EAGER}) {
                Run run = run(main, "ci", false, mode, false);
                assertEquals(scan, factsOf(run), main + " " + mode);
                assertEquals(List.of(), run.leaks(), main + " " + mode);
                if (mode == Mode.EAGER) {
                    assertTrue(run.counters().ownIndexed() > 0, main);
                }
            }
            System.clearProperty(VERIFY);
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
        Probe.asks = 0;
        Probe.heldAtFault = 0;
        Probe.mostHeld = 0;
        Probe.leastTypes = Integer.MAX_VALUE;
        Probe.mostTypes = 0;
        Probe.counters = new LambdaCounters();
        Probe.EVENTS.clear();
        Probe.KNOWN_SLOTS.clear();
        Probe.LEAKS.clear();
        Probe.ORPHANS.clear();
        Main.main("-cp", "src/test/resources/pta/lambda", "-m", main,
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:true;"
                        + "handle-invokedynamic:true;"
                        + (mode == Mode.OFF || mode == Mode.SCAN
                        ? "lambda-receiver-type-indexes:false;" : "")
                        + "lambda-deterministic-order:" + deterministicOrder + ";"
                        + "share-points-to-sets:" + sharedGroups + ";"
                        + "lambda-shared-receiver-groups:" + sharedGroups + ";"
                        + "plugins:[" + Probe.class.getName() + "];");
        Probe.requireEmpty("after the solve");
        LambdaAnalysis lambda = Probe.lambdaAnalysis();
        return new Run(List.copyOf(Probe.EVENTS), List.copyOf(Probe.KNOWN_SLOTS), pointsTo(),
                (long) field(lambda, "enterCalls"), (long) field(lambda, "enterFullScan"),
                List.copyOf(Probe.LEAKS), Probe.mostHeld, Probe.leastTypes, Probe.mostTypes,
                Probe.counters);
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
     * Sets the own call indexes of the run's {@link LambdaAnalysis}, records
     * the solver events in order and, at each phase end, the known slots,
     * and checks what the indexes hold. Runs after the lambda analysis at
     * every event.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        static final List<String> KNOWN_SLOTS = new ArrayList<>();

        static final List<String> LEAKS = new ArrayList<>();

        /**
         * The targets at the fault that no invocation of their receiver
         * variable has.
         */
        static final List<String> ORPHANS = new ArrayList<>();

        static final String FAULT = "LambdaOwnCallIndexTest fault";

        /**
         * Only the fixture's receiver variable has that many types.
         */
        private static final int MANY_TYPES = 16;

        private static Mode mode = Mode.DEFAULT;

        /**
         * The asks of the indexes set with OFF and BOTH_EAGER.
         */
        private static int asks;

        /**
         * Whether the solve starts with a cycle in the class hierarchy.
         */
        private static boolean cycle;

        private static long classesAtStart;

        private static int buildsAtStart;

        private static int heldAtFault;

        private static int mostHeld;

        /**
         * The fewest and the most types of a grouping of at least
         * {@link #MANY_TYPES} that an index served.
         */
        private static int leastTypes;

        private static int mostTypes;

        private static LambdaCounters counters = new LambdaCounters();

        private static Solver solver;

        @Override
        public void setSolver(Solver solver) {
            Probe.solver = solver;
        }

        @Override
        public void onStart() {
            ClassHierarchy hierarchy = World.get().getClassHierarchy();
            if (cycle) {
                RebuiltClassIndexTest.addCycle(hierarchy);
            }
            JClass object = Objects.requireNonNull(hierarchy.getJREClass(ClassNames.OBJECT));
            OwnCallTypeIndexes indexes = switch (mode) {
                case SCAN, DEFAULT -> new OwnCallTypeIndexes(hierarchy, object, counters);
                case EAGER, THROWS -> new OwnCallTypeIndexes(
                        hierarchy, object, 0, 0, Long.MAX_VALUE, counters) {
                    @Override
                    ReceiverTypeIndexes.@Nullable Slots slotsFor(
                            ReceiverGroups<Type, ?> groups, JClass declaringClass) {
                        ReceiverTypeIndexes.Slots slots = super.slotsFor(groups, declaringClass);
                        if (slots != null) {
                            if (groups.keyCount() >= MANY_TYPES) {
                                leastTypes = Math.min(leastTypes, groups.keyCount());
                                mostTypes = Math.max(mostTypes, groups.keyCount());
                            }
                            if (mode == Mode.THROWS) {
                                heldAtFault = groupings().size();
                                recordOrphans();
                                throw new IllegalStateException(FAULT);
                            }
                        }
                        return slots;
                    }
                };
                case TOO_LARGE -> new OwnCallTypeIndexes(hierarchy, object, 0, 0, 0, counters);
                case OFF, BOTH_EAGER -> new OwnCallTypeIndexes(
                        hierarchy, object, 0, 0, Long.MAX_VALUE, counters) {
                    @Override
                    ReceiverTypeIndexes.@Nullable Slots slotsFor(
                            ReceiverGroups<Type, ?> groups, JClass declaringClass) {
                        ++asks;
                        return super.slotsFor(groups, declaringClass);
                    }
                };
            };
            classesAtStart = World.get().getClassHierarchy().allClasses().count();
            buildsAtStart = ClassBuilds.count();
            try {
                Field f = LambdaAnalysis.class.getDeclaredField("ownTypeIndexes");
                f.setAccessible(true);
                f.set(lambdaAnalysis(), indexes);
                f = LambdaAnalysis.class.getDeclaredField("typeIndexes");
                f.setAccessible(true);
                if (mode == Mode.OFF || mode == Mode.BOTH_EAGER) {
                    f.set(lambdaAnalysis(), new ReceiverTypeIndexes(
                            hierarchy, object, 0, 0, Long.MAX_VALUE, counters) {
                        @Override
                        @Nullable
                        Slots slotsFor(ReceiverGroups<Type, ?> groups, JClass declaringClass) {
                            ++asks;
                            return super.slotsFor(groups, declaringClass);
                        }
                    });
                } else {
                    // as they are, but counted
                    f.set(lambdaAnalysis(), new ReceiverTypeIndexes(hierarchy, object, counters));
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
            try {
                if (((Map<?, ?>) field(lambdaAnalysis(), "invoInfos")).containsKey(csVar)) {
                    requireEmpty("a new points-to set of " + csVar);
                }
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot read the invocations", e);
            }
        }

        @Override
        public void onPhaseFinish() {
            requireEmpty("a phase end");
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

        private static void recordOrphans() {
            try {
                Map<?, ?> byVar = (Map<?, ?>) field(lambdaAnalysis(), "targetsByVar");
                Map<?, ?> infos = (Map<?, ?>) field(lambdaAnalysis(), "invoInfos");
                for (Map.Entry<?, ?> e : byVar.entrySet()) {
                    List<MethodRef> refs = new ArrayList<>();
                    if (infos.get(e.getKey()) instanceof InstanceInvoInfos i) {
                        i.forEach((site, source) -> refs.add(((MethodHandle) source.getIndy()
                                .getBootstrapArgs().get(1)).getMethodRef()));
                    }
                    for (Object target : (Object[]) field(e.getValue(), "byRef")) {
                        if (target instanceof ReceiverTargets.Target t
                                && !refs.contains(t.ref())) {
                            ORPHANS.add(e.getKey() + " " + t.ref());
                        }
                    }
                }
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot read the targets", e);
            }
        }

        static OwnCallTypeIndexes own() {
            try {
                return (OwnCallTypeIndexes) field(lambdaAnalysis(), "ownTypeIndexes");
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot read the indexes", e);
            }
        }

        static void requireEmpty(String when) {
            if (!own().groupings().isEmpty()) {
                LEAKS.add("held at " + when);
            }
        }

        /**
         * Records the number of groupings held, and each that no receiver
         * variable holds.
         */
        private static void recordHeld() {
            List<ReceiverGroups<Type, ?>> held = own().groupings();
            mostHeld = Math.max(mostHeld, held.size());
            if (held.isEmpty()) {
                return;
            }
            try {
                Map<?, ?> byVar = (Map<?, ?>) field(lambdaAnalysis(), "recvByType");
                for (ReceiverGroups<Type, ?> groups : held) {
                    boolean live = false;
                    for (Object e : byVar.values()) {
                        live |= ((ReceiverGroupCache.Entry<?, ?>) e).groups() == groups;
                    }
                    if (!live) {
                        LEAKS.add("a grouping of no receiver variable");
                    }
                }
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot read the groupings", e);
            }
        }

        static LambdaAnalysis lambdaAnalysis() {
            try {
                for (Object plugin : (List<?>) field(field(solver, "plugin"), "allPlugins")) {
                    if (plugin instanceof LambdaAnalysis lambda) {
                        return lambda;
                    }
                }
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot read the plugins", e);
            }
            throw new AssertionError("no LambdaAnalysis");
        }
    }
}
