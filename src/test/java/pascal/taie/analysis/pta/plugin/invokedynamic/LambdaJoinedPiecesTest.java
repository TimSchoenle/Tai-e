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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;

import javax.tools.ToolProvider;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertIterableEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The receiver type indexes ({@link ReceiverTypeIndexes},
 * {@link OwnCallTypeIndexes}), the reuse within events
 * ({@link LambdaEventEdges}, {@link LambdaDeltaGroups} and the this
 * variables of a grouping) and the queue of receiver lists, all together and
 * from the first call on, add the facts of {@link LambdaAnalysis} without
 * any of them, in the same order. Their own tests compare each with the
 * default thresholds of the others, which small programs do not reach.
 */
class LambdaJoinedPiecesTest {

    private static final String VERIFY = "spd.lambda.verify";

    private static final int SEEDS = 3;

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        System.clearProperty(VERIFY);
    }

    /**
     * @param lists the queue entries of several receivers, counted only
     *              without the pieces
     */
    private record Run(List<String> events, List<String> knownSlots, LambdaCounters counters,
                       int lists) {
    }

    /**
     * @param counters the counters of the run with the pieces
     * @param lists    {@link Run#lists} of the run without
     */
    private record Compared(LambdaCounters counters, int lists) {
    }

    private static Run solve(String classPath, String main, String options, boolean joined) {
        Probe.joined = joined;
        Probe.EVENTS.clear();
        Probe.KNOWN_SLOTS.clear();
        Probe.lists = 0;
        Main.main("-cp", classPath, "-m", main, "-a",
                "pta=implicit-entries:false;only-app:true;handle-invokedynamic:true;"
                        + "census:true;lambda-deterministic-order:true;lambda-shared-edges:true;"
                        + "lambda-skip-repeated-call:true;share-points-to-sets:true;"
                        + options + "lambda-receiver-type-indexes:" + joined + ";"
                        + "plugins:[" + Probe.class.getName() + "];");
        return new Run(List.copyOf(Probe.EVENTS), List.copyOf(Probe.KNOWN_SLOTS),
                Probe.counters, Probe.lists);
    }

    /**
     * Solves {@code main} without the pieces and with all of them, and
     * checks that the facts, their order and the counts are equal, and that
     * every dispatch of the calls is made or left out by an index.
     */
    private static Compared compare(String classPath, String main, String program) {
        String options = program.substring(program.indexOf("cs:"));
        boolean verify = program.startsWith("verify");
        String label = main + " " + program;
        System.clearProperty(VERIFY);
        Run old = solve(classPath, main, options, false);
        assertFalse(old.events().isEmpty(), label);
        assertFalse(old.knownSlots().isEmpty(), label);
        Run now;
        if (verify) {
            System.setProperty(VERIFY, "true");
            PrintStream out = System.out;
            ByteArrayOutputStream captured = new ByteArrayOutputStream();
            System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
            try {
                now = solve(classPath, main, options, true);
            } finally {
                System.setOut(out);
            }
            assertTrue(captured.toString(StandardCharsets.UTF_8)
                    .contains("[spd] lambda verify finish OK"), label);
        } else {
            now = solve(classPath, main, options, true);
        }
        assertIterableEquals(old.events(), now.events(), label);
        assertIterableEquals(old.knownSlots(), now.knownSlots(), label);
        LambdaCounters o = old.counters();
        LambdaCounters n = now.counters();
        assertEquals(o.edgesOffered(), n.edgesOffered(), label);
        assertEquals(o.edgesNew(), n.edgesNew(), label);
        assertEquals(o.thisUpdates(), n.thisUpdates(), label);
        assertEquals(0, o.edgesRepeatedInEvent() + o.thisUpdatesAgain() + o.largeDeltas()
                + o.ownIndexed() + o.drainIndexed(), label);
        assertEquals(o.enters(LambdaCounters.PATH_CALL),
                n.enters(LambdaCounters.PATH_CALL) + n.ownSkipped() + n.drainSkipped(), label);
        return new Compared(n, old.lists());
    }

    @ParameterizedTest
    @ValueSource(strings = {
            "cs:ci;", "cs:1-obj;", "cs:1-call;",
            "cs:ci;lambda-shared-receiver-groups:true;",
            "cs:1-obj;lambda-shared-receiver-groups:true;pack-cold-deltas:1;",
            "verify cs:ci;", "verify cs:1-obj;lambda-shared-receiver-groups:true;"})
    void allTogetherKeepFactsAndOrder(String program) throws IOException {
        String options = program.substring(program.indexOf("cs:"));
        long repeated = 0;
        long again = 0;
        long reused = 0;
        long drainSkipped = 0;
        long lists = 0;
        for (int seed = 0; seed < SEEDS; ++seed) {
            String main = "J" + seed;
            Path file = dir.resolve(main + ".java");
            Files.writeString(file, LambdaEventReuseTest.RandomProgram.make(
                    main, new Random(seed * 31L + 5)));
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                    "-nowarn", "-Xlint:none", "-g:source,lines", "--release", "8",
                    "-d", dir.toString(), file.toString()));
            Compared now = compare(dir.toString(), main, program);
            LambdaCounters n = now.counters();
            lists += now.lists();
            repeated += n.edgesRepeatedInEvent();
            again += n.thisUpdatesAgain();
            reused += n.deltaGroupingsReused();
            drainSkipped += n.drainSkipped();
        }
        String counts = program + ": edges repeated " + repeated + ", this updates again " + again
                + ", groupings reused " + reused + ", dispatches skipped in drains " + drainSkipped
                + ", lists of several receivers " + lists;
        System.out.println("[joined] " + counts);
        // under 1-call the invocations of an event share no grouping
        boolean sharedGrouping = !options.contains("1-call");
        assertEquals(sharedGrouping, repeated > 0, counts);
        assertEquals(sharedGrouping, again > 0, counts);
        assertTrue(reused > 0, counts);
        assertTrue(drainSkipped > 0, counts);
        assertTrue(lists > 0, counts);
    }

    /**
     * The programs of {@link #allTogetherKeepFactsAndOrder} have few
     * receivers at a call site's own calls, where {@link OwnCallTypeIndexes}
     * leaves nothing out; those here have many, of unrelated types.
     */
    @ParameterizedTest
    @CsvSource({
            "LambdaOwnCallTypes,cs:ci;", "LambdaOwnCallTypes,cs:1-obj;",
            "LambdaOwnCallTypes,cs:ci;lambda-shared-receiver-groups:true;",
            "LambdaOwnCallTypes,verify cs:ci;",
            "LambdaBothCallTypes,cs:ci;", "LambdaBothCallTypes,cs:1-obj;",
            "LambdaBothCallTypes,cs:ci;lambda-shared-receiver-groups:true;",
            "LambdaBothCallTypes,verify cs:ci;"})
    void ownCallsTogetherKeepFactsAndOrder(String main, String program) {
        Compared now = compare("src/test/resources/pta/lambda", main, program);
        LambdaCounters n = now.counters();
        String counts = main + " " + program + ": edges repeated " + n.edgesRepeatedInEvent()
                + ", this updates again " + n.thisUpdatesAgain()
                + ", groupings reused " + n.deltaGroupingsReused()
                + ", dispatches skipped " + n.ownSkipped() + " own, "
                + n.drainSkipped() + " drain, lists of several receivers " + now.lists();
        System.out.println("[joined] " + counts);
        assertTrue(n.ownSkipped() > 0, counts);
        if (main.equals("LambdaBothCallTypes")) {
            assertTrue(n.drainSkipped() > 0, counts);
            assertTrue(now.lists() > 0, counts);
            // the reuse within events acts in a run whose own calls skip,
            // but for the reuse of delta groupings, which none of these
            // programs reaches: that is not asserted here
            assertTrue(n.edgesRepeatedInEvent() > 0, counts);
            assertTrue(n.thisUpdatesAgain() > 0, counts);
        }
    }

    /**
     * Sets the pieces of the run's {@link LambdaAnalysis} and records the
     * events in order and, at each phase end, the known slots.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        static final List<String> KNOWN_SLOTS = new ArrayList<>();

        /**
         * Whether the pieces act from the first call on, or not at all.
         */
        private static boolean joined;

        private static LambdaCounters counters = new LambdaCounters();

        /**
         * {@link Run#lists}.
         */
        private static int lists;

        private Solver solver;

        private LambdaAnalysis lambda;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            lambda = lambdaAnalysis();
            counters = (LambdaCounters) get(lambda, "counters");
            assertEquals(Boolean.getBoolean(VERIFY), get(lambda, "verifier") != null);
            int threshold = joined ? 1 : Integer.MAX_VALUE;
            for (String name : List.of("eventEdgesMinInvocations", "thisVarsMinCallees",
                    "deltaGroupsMinObjects")) {
                set(lambda, name, threshold);
            }
            if (joined) {
                ClassHierarchy hierarchy = World.get().getClassHierarchy();
                JClass object = Objects.requireNonNull(hierarchy.getJREClass(ClassNames.OBJECT));
                set(lambda, "typeIndexes", new ReceiverTypeIndexes(
                        hierarchy, object, 0, 0, Long.MAX_VALUE, counters));
                set(lambda, "ownTypeIndexes", new OwnCallTypeIndexes(
                        hierarchy, object, 0, 0, Long.MAX_VALUE, counters));
            } else {
                set(lambda, "lambdaReceiverCalls", new SingleCalls());
            }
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
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            StringBuilder line = new StringBuilder("pts ").append(csVar.getIndex()).append(' ')
                    .append(csVar);
            for (CSObj obj : pts) {
                line.append(' ').append(obj.getIndex());
            }
            EVENTS.add(line.toString());
            if (((Map<?, ?>) get(lambda, "invoInfos")).containsKey(csVar)) {
                assertEquals(0, ((OwnCallTypeIndexes) get(lambda, "ownTypeIndexes"))
                        .groupings().size(), "held after the event of a receiver variable");
            }
        }

        @Override
        public void onPhaseFinish() {
            List<String> lines = new ArrayList<>();
            for (Map.Entry<?, ?> e : ((Map<?, ?>) get(lambda, "targetsByVar")).entrySet()) {
                for (Object target : (Object[]) get(e.getValue(), "byRef")) {
                    if (target instanceof ReceiverTargets.Target t) {
                        lines.add(e.getKey() + " " + t.ref() + " " + Arrays.toString(
                                Arrays.copyOf(t.knownSlots(), t.knownCount())));
                        assertEquals(0, t.deltaSlots().length, "delta slots after the event");
                    }
                }
            }
            lines.sort(null);
            KNOWN_SLOTS.addAll(lines);
            for (Object e : ((Map<?, ?>) get(lambda, "recvByType")).values()) {
                assertEquals(null, ((ReceiverGroupCache.Entry<?, ?>) e).groups().drainEntry,
                        "an index entry held outside of a drain");
            }
        }

        @Override
        public void onFinish() {
            assertEquals(0, ((ReceiverTypeIndexes) get(lambda, "typeIndexes")).size());
            assertFalse(((LambdaDeltaGroups) get(lambda, "deltaGroups")).isKeeping());
            assertEquals(null, get(lambda, "eventEdges"));
            assertTrue(((ArrayDeque<?>) get(lambda, "lambdaReceiverCalls")).isEmpty());
        }

        private LambdaAnalysis lambdaAnalysis() {
            for (Object plugin : (List<?>) get(get(solver, "plugin"), "allPlugins")) {
                if (plugin instanceof LambdaAnalysis l) {
                    return l;
                }
            }
            throw new AssertionError("no LambdaAnalysis");
        }

        private static Object get(Object o, String name) {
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
     * The queue with one entry per receiver.
     */
    private static final class SingleCalls
            extends ArrayDeque<LambdaAnalysis.LambdaReceiverCalls> {

        @Override
        public void addLast(LambdaAnalysis.LambdaReceiverCalls calls) {
            if (calls.recvs().size() > 1) {
                ++Probe.lists;
            }
            for (CSObj recv : calls.recvs()) {
                super.addLast(new LambdaAnalysis.LambdaReceiverCalls(
                        List.of(recv), calls.csCallSite(), calls.outer()));
            }
        }
    }
}
