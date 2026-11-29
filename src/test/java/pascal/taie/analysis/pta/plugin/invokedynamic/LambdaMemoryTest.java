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
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.invokedynamic.LambdaAnalysis.LambdaReceiverCalls;
import pascal.taie.analysis.pta.pts.PointsToSet;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The queue of {@link LambdaAnalysis} with one entry per list of lambda
 * receivers makes the calls of a queue with one entry per receiver, which
 * {@link Probe} injects as the reference; and the delta slots dropped at the
 * end of an event are read by no later one.
 */
class LambdaMemoryTest {

    private static final String VERIFY = "spd.lambda.verify";

    private static final int SEEDS = 4;

    @TempDir
    Path dir;

    @AfterEach
    void reset() {
        System.clearProperty(VERIFY);
        Probe.mode = Mode.COUNTED;
    }

    /**
     * The events of a solve in order, with the indexes of variables and
     * objects, and its facts, sorted.
     */
    private record Solve(List<String> events, List<String> facts) {
    }

    private Solve solve(String main, String cs, String options, Mode mode) {
        Probe.mode = mode;
        Main.main("-cp", dir.toString(), "-m", main, "-a", "pta=cs:" + cs
                + ";implicit-entries:false;only-app:true;handle-invokedynamic:true;" + options
                + "plugins:[" + Probe.class.getName() + "];");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        List<String> facts = new ArrayList<>();
        // a set: with lambda-shared-edges the sources of one shape share one
        // edge, which prints as each of theirs
        facts.addAll(new TreeSet<>(pta.getCSCallGraph().edges()
                .map(e -> e.getKind() + " " + e.getCallSite() + " -> " + e.getCallee())
                .toList()));
        facts.addAll(pta.getCSVars().stream()
                .map(v -> v + " -> " + (v.getPointsToSet() == null ? "[]"
                        : v.getPointsToSet().objects().map(Object::toString)
                        .collect(Collectors.toCollection(TreeSet::new)).toString()))
                .sorted()
                .toList());
        return new Solve(List.copyOf(Probe.EVENTS), facts);
    }

    private static String options(boolean shared, boolean ordered, boolean sharedGroups) {
        return "lambda-shared-edges:" + shared + ";lambda-deterministic-order:" + ordered
                + ";lambda-shared-receiver-groups:" + sharedGroups
                + (sharedGroups ? ";share-points-to-sets:true" : "") + ";";
    }

    private String write(long seed) throws IOException {
        String name = "Random" + seed;
        Files.writeString(dir.resolve(name + ".java"), RandomLambdaProgram.source(name, seed));
        return name;
    }

    @ParameterizedTest
    @CsvSource({"1-obj, false", "1-obj, true", "2-obj, false", "2-obj, true",
            "1-call, false", "1-call, true", "ci, true"})
    void randomProgramsEqualTheReferenceInFactsAndOrder(String cs, boolean shared)
            throws IOException {
        long sharedLists = 0;
        long lists = 0;
        long nested = 0;
        long remaps = 0;
        for (long seed = 0; seed < SEEDS; ++seed) {
            String main = write(seed);
            boolean groups = seed % 2 == 1;
            String label = "seed " + seed + " " + cs + " shared " + shared;
            String ordered = options(shared, true, groups);
            Solve reference = solve(main, cs, ordered, Mode.REFERENCE);
            assertEquals(reference.events(),
                    solve(main, cs, ordered, Mode.REFERENCE).events(),
                    label + ": the order of the reference repeats");
            Solve now = solve(main, cs, ordered, Mode.COUNTED);
            assertEquals(reference.events(), now.events(), label + ": events");
            assertEquals(reference.facts(), now.facts(), label + ": facts");
            sharedLists += Probe.sharedLists;
            lists += Probe.lists;
            nested += Probe.nested;
            remaps += Probe.remaps;
            Solve unordered = solve(main, cs, options(shared, false, groups), Mode.COUNTED);
            assertEquals(reference.facts(), unordered.facts(), label + ": facts, other order");
            Solve unshared = solve(main, cs, options(!shared, true, groups), Mode.COUNTED);
            assertEquals(reference.facts(), unshared.facts(),
                    label + ": facts with and without shared edges");
        }
        System.out.println("[lma] " + cs + " shared " + shared + " lists " + lists
                + " shared " + sharedLists + " queued in a drain " + nested
                + " remaps " + remaps);
        assertTrue(remaps > 0, "a variable takes over slots in another order");
        assertTrue(lists > 0, "a queue entry has several receivers");
        assertTrue(nested > 0, "a drain queues calls");
        if (!cs.equals("1-call")) {
            // the invocations of one target share a grouping
            assertTrue(sharedLists > 0, "entries share a list");
        }
    }

    /**
     * The verify mode compares every grouping by delta slots with the one
     * over every type, and every lambda receiver call with the points-to
     * sets; the delta slots are dropped at the end of the event.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, false", "2-obj, true", "1-call, true", "ci, false"})
    void randomProgramsPassTheVerifyMode(String cs, boolean groups) throws IOException {
        System.setProperty(VERIFY, "true");
        PrintStream out = System.out;
        for (long seed = 0; seed < SEEDS; ++seed) {
            String main = write(seed);
            ByteArrayOutputStream captured = new ByteArrayOutputStream();
            System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
            try {
                solve(main, cs, options(true, true, groups), Mode.COUNTED);
            } finally {
                System.setOut(out);
            }
            assertTrue(captured.toString(StandardCharsets.UTF_8)
                    .contains("[spd] lambda verify finish OK"), "seed " + seed);
            assertTrue(Probe.targets > 0, "seed " + seed + ": targets");
            assertEquals(0, Probe.targetsWithDeltas, "seed " + seed
                    + ": targets with delta slots after their event");
        }
    }

    /**
     * A call that throws in the middle of a receiver list drops the rest of
     * the list and of the queue, and ends the drain.
     */
    @Test
    void aThrowingCallDropsTheRestOfItsList() throws IOException {
        Files.writeString(dir.resolve("ManyReceivers.java"), """
                public class ManyReceivers {
                  interface F { Object f(Object x); }
                  static F pool;
                  static F lam(Object v) { return x -> v; }
                  public static void main(String[] args) {
                    pool = lam(new Object());
                    F a = x -> x;
                    F b = x -> null;
                    F c = x -> new Object();
                    F d = x -> x;
                    pool = a;
                    pool = b;
                    pool = c;
                    pool = d;
                    F g = pool::f;
                    Object r = g.f(new Object());
                    Object s = g.f(new Object());
                  }
                }
                """);
        Throwable thrown = assertThrows(Throwable.class, () -> solve("ManyReceivers", "ci",
                options(false, true, false), Mode.THROWING));
        assertTrue(hasCause(thrown, "injected"), () -> "another failure: " + thrown);
        // the queue is first in, first out: the list the second call is of
        int last = 0;
        int size = 0;
        for (int i = 0; last < 2 && i < Probe.SIZES.size(); ++i) {
            size = Probe.SIZES.get(i);
            last += size;
        }
        assertTrue(size >= 3 && last > 2, "the second call is not in the middle of a list of"
                + " at least three receivers: " + Probe.SIZES);
        assertEquals(2, Probe.made, "calls made until the throw");
        LambdaAnalysis lambda = Probe.lambda;
        assertNotNull(lambda);
        assertTrue(((ArrayDeque<?>) Probe.get(lambda, "lambdaReceiverCalls")).isEmpty());
        assertEquals(false, Probe.get(lambda, "drainingLambdaReceiverCalls"));
    }

    private static boolean hasCause(Throwable thrown, String text) {
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            if (t.getMessage() != null && t.getMessage().contains(text)) {
                return true;
            }
        }
        return false;
    }

    /**
     * The verify mode reports the number of calls left queued, not of
     * entries.
     */
    @Test
    void theVerifyModeCountsTheCallsLeftQueued() throws IOException {
        String main = write(1);
        System.setProperty(VERIFY, "true");
        Throwable thrown = assertThrows(Throwable.class, () -> solve(main, "ci",
                options(false, true, false), Mode.STUCK));
        assertTrue(Probe.queuedCalls > Probe.queuedEntries, "a list of several receivers");
        assertTrue(hasCause(thrown, ": " + Probe.queuedCalls
                + " lambda receiver calls left queued"), () -> Probe.queuedCalls + " in " + thrown);
    }

    /**
     * The solver thread draws the same number of identity hash codes between
     * any two events as with a queue entry per receiver: the positions of
     * the codes drawn at the events, in the sequence of the thread's
     * generator, are equal. A solve that draws one code per queue entry
     * shows that the positions see a draw.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, false", "1-obj, true", "2-obj, true", "ci, true"})
    void theQueueDrawsNoIdentityHashCode(String cs, boolean shared) throws IOException {
        String main = write(1);
        // the first solves load classes, which draws codes
        positions(main, cs, shared, Mode.REFERENCE);
        positions(main, cs, shared, Mode.COUNTED);
        List<Long> reference = positions(main, cs, shared, Mode.REFERENCE);
        assertEquals(reference, positions(main, cs, shared, Mode.REFERENCE),
                "the positions of the reference repeat");
        assertEquals(reference, positions(main, cs, shared, Mode.COUNTED));
        assertTrue(Probe.lists > 0, "a queue entry has several receivers");
        List<Long> drawing = positions(main, cs, shared, Mode.DRAWING);
        assertTrue(drawing.get(drawing.size() - 1) > reference.get(reference.size() - 1),
                "a draw moves the positions");
    }

    private List<Long> positions(String main, String cs, boolean shared, Mode mode) {
        Probe.marking = true;
        try {
            solve(main, cs, options(shared, true, true), mode);
        } finally {
            Probe.marking = false;
        }
        return IdentityHashSequence.positions(Probe.MARKS);
    }

    private enum Mode {
        /**
         * The structures as they are, observed.
         */
        COUNTED,
        /**
         * A queue entry per receiver.
         */
        REFERENCE,
        /**
         * As counted; the second call of a drain throws.
         */
        THROWING,
        /**
         * As counted; each entry queued draws an identity hash code.
         */
        DRAWING,
        /**
         * As counted; the drain never runs.
         */
        STUCK
    }

    /**
     * Injects the observed or reference structures into the run's
     * {@link LambdaAnalysis} and records the events of the solve.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        static Mode mode = Mode.COUNTED;

        /**
         * Queue entries with the list of the entry before, of several
         * receivers.
         */
        static long sharedLists;

        /**
         * The numbers of receivers of the entries queued, in order.
         */
        static final List<Integer> SIZES = new ArrayList<>();

        static long queuedCalls;

        static long queuedEntries;

        /**
         * The joins and rebuilds of shared groupings, the advances that map
         * the known slots of the variable's targets.
         */
        static long remaps;

        /**
         * Whether {@link #MARKS} gets an identity hash code per event.
         */
        static boolean marking;

        /**
         * The identity hash codes drawn by this class, in order: some at the
         * start, then one per event.
         */
        static final List<Integer> MARKS = new ArrayList<>();

        private static void mark() {
            if (marking) {
                MARKS.add(System.identityHashCode(new Object()));
            }
        }

        /**
         * Queue entries with several receivers.
         */
        static long lists;

        /**
         * Queue entries queued while the drain runs.
         */
        static long nested;

        static long made;

        static long targets;

        static long targetsWithDeltas;

        @Nullable
        static LambdaAnalysis lambda;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            EVENTS.clear();
            sharedLists = 0;
            SIZES.clear();
            queuedCalls = 0;
            queuedEntries = 0;
            remaps = 0;
            MARKS.clear();
            lists = 0;
            nested = 0;
            made = 0;
            targets = 0;
            targetsWithDeltas = 0;
            lambda = lambdaAnalysis();
            for (int i = 0; i < IdentityHashSequence.PREFIX; ++i) {
                mark();
            }
            set(lambda, "lambdaReceiverCalls", new Queue(mode == Mode.REFERENCE));
            if (mode == Mode.STUCK) {
                set(lambda, "drainingLambdaReceiverCalls", true);
            }
            if (mode == Mode.THROWING) {
                set(lambda, "chainedCalls", new ChainedCalls() {
                    @Override
                    boolean add(CSCallSite csCallSite, LambdaSource source) {
                        if (++made == 2) {
                            throw new IllegalStateException("injected");
                        }
                        return super.add(csCallSite, source);
                    }
                });
            }
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            EVENTS.add("method " + csMethod);
            mark();
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EVENTS.add("edge " + edge);
            mark();
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            StringBuilder line = new StringBuilder("pts ").append(csVar.getIndex())
                    .append(' ').append(csVar);
            for (CSObj obj : pts) {
                line.append(' ').append(solver.getCSManager().getObjectIndexer().getIndex(obj))
                        .append(':').append(obj);
            }
            EVENTS.add(line.toString());
            mark();
        }

        @Override
        public void onPhaseFinish() {
            if (mode == Mode.STUCK) {
                return;
            }
            assertTrue(((ArrayDeque<?>) get(lambda, "lambdaReceiverCalls")).isEmpty(),
                    "calls left queued");
            Object groups = get(lambda, "receiverGroups");
            remaps = (long) get(groups, "joins") + (long) get(groups, "rebuilds");
            for (Object o : ((Map<?, ?>) get(lambda, "targetsByVar")).values()) {
                for (Object target : (Object[]) get(o, "byRef")) {
                    if (target != null) {
                        ++targets;
                        if (get(target, "delta") != null) {
                            ++targetsWithDeltas;
                        }
                    }
                }
            }
        }

        private LambdaAnalysis lambdaAnalysis() {
            for (Object plugin : (List<?>) get(get(solver, "plugin"), "allPlugins")) {
                if (plugin instanceof LambdaAnalysis l) {
                    return l;
                }
            }
            throw new AssertionError("no LambdaAnalysis");
        }

        static Object get(Object o, String name) {
            try {
                return field(o, name).get(o);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(name, e);
            }
        }

        private static void set(Object o, String name, Object value) {
            try {
                field(o, name).set(o, value);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(name, e);
            }
        }

        private static Field field(Object o, String name) throws NoSuchFieldException {
            Field f = o.getClass().getDeclaredField(name);
            f.setAccessible(true);
            return f;
        }
    }

    /**
     * The queue, observed, or with one entry per receiver as a reference;
     * checks that a queued list is immutable.
     */
    private static final class Queue extends ArrayDeque<LambdaReceiverCalls> {

        /**
         * The list of the entry queued before, compared by identity: no
         * identity hash code is drawn here.
         */
        private transient List<CSObj> previous = List.of();

        private final boolean reference;

        private Queue(boolean reference) {
            this.reference = reference;
        }

        @Override
        public void addLast(LambdaReceiverCalls calls) {
            assertFalse(calls.recvs().isEmpty(), "an entry without receivers");
            if (Probe.mode == Mode.DRAWING) {
                System.identityHashCode(new Object());
            }
            assertNotNull(Probe.lambda);
            if ((boolean) Probe.get(Probe.lambda, "drainingLambdaReceiverCalls")) {
                ++Probe.nested;
            }
            if (reference) {
                for (CSObj recv : calls.recvs()) {
                    super.addLast(new LambdaReceiverCalls(
                            List.of(recv), calls.csCallSite(), calls.outer()));
                }
                return;
            }
            // List.copyOf returns its argument only if it is an immutable
            // list, which is of exact size and cannot change
            assertSame(calls.recvs(), List.copyOf(calls.recvs()), "a list that can change");
            if (calls.recvs().size() > 1) {
                ++Probe.lists;
                if (previous == calls.recvs()) {
                    ++Probe.sharedLists;
                }
            }
            previous = calls.recvs();
            Probe.SIZES.add(calls.recvs().size());
            Probe.queuedCalls += calls.recvs().size();
            ++Probe.queuedEntries;
            super.addLast(calls);
        }
    }
}
