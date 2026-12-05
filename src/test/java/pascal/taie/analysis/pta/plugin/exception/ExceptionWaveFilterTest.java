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

package pascal.taie.analysis.pta.plugin.exception;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.ProgressCounters;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.core.solver.SolverPool;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Stmt;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.lang.reflect.Field;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Proxy;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * A wave over at least exception-wave-parallel-threshold call edges skips
 * the callers found, in parallel, to already throw its exceptions, with
 * the same events in the same order as the wave that takes every edge.
 */
public class ExceptionWaveFilterTest {

    private static final String DIR = "exception";

    private static final String FILTER_ALL = "exception-wave-parallel-threshold:1";

    @ParameterizedTest
    @ValueSource(strings = {"ExceptionSharedCallSite", "ExceptionManyCallers",
            "ExceptionTwoHandlers", "ExceptionCircle", "ExceptionCircleAndRecursion",
            "ExceptionTreeAndRecursion", "ExceptionThrownTwice", "ExceptionNoneCaught",
            "ExceptionFromClinit", "ExceptionOverOtherEdges", "CatchDispatch"})
    void filteredWavesGiveTheSameEventsInTheSameOrder(String main) {
        // merged objects use dense sets, unmerged ones sparse sets
        for (String merge : new String[]{"merge-exception-objects:true",
                "merge-exception-objects:false"}) {
            String label = main + " " + merge;
            Run sequential = run(main, merge);
            Run filtered = run(main, merge, FILTER_ALL);
            assertEquals(0, sequential.parallelWaves(), "the default threshold filtered " + label);
            assertEquals(sequential.events(), filtered.events(), label);
            assertEquals(sequential.results(), filtered.results(), label);
            assertEquals(sequential.emptyDiffs(), filtered.emptyDiffs(), label);
            assertEquals(sequential.waveStats(), filtered.waveStats(), label);
            assertEquals(sequential.counters(), filtered.counters(),
                    "visits, edges visited, progress empty diffs, entries drained " + label);
        }
    }

    /**
     * The waves of the second and third callee of the shared call sites
     * find them covered and skip them.
     */
    @Test
    void coveredCallersAreSkipped() {
        Run sequential = run("ExceptionSharedCallSite");
        Run filtered = run("ExceptionSharedCallSite", FILTER_ALL);
        System.out.println("ExceptionSharedCallSite sequential: " + sequential.waveStats()
                + "; filtered: " + filtered.parallelWaves() + " parallel waves, "
                + filtered.skippedEdges() + " edges skipped");
        assertEquals(0, sequential.skippedEdges());
        assertTrue(filtered.parallelWaves() > 0, "no wave was filtered");
        assertTrue(filtered.skippedEdges() > 0, "no covered caller was skipped");
    }

    /**
     * Repeated filtered runs (parallel on every wave) agree with each other.
     */
    @Test
    void repeatedFilteredRunsAgree() {
        Run first = run("ExceptionSharedCallSite", FILTER_ALL);
        for (int i = 0; i < 5; i++) {
            Run again = run("ExceptionSharedCallSite", FILTER_ALL);
            assertEquals(first.events(), again.events());
            assertEquals(first.results(), again.results());
            assertEquals(first.skippedEdges(), again.skippedEdges());
        }
    }

    /**
     * The filter runs on the solve's own pool, which is shut down when the
     * solve ends, and the next solve gets a new one.
     */
    @Test
    void filterRunsOnTheSolversPoolWhichEndsWithTheSolve() {
        run("ExceptionSharedCallSite", FILTER_ALL);
        SolverPool first = Recorder.lastPool;
        assertTrue(first != null, "the solver has no pool");
        assertFalse(Recorder.poolShutDownAtFinish, "pool shut down before the plugins finished");
        assertEquals(Recorder.last.parallelWaves(), Recorder.poolStepsAtFinish,
                "one pool step per filtered wave");
        assertTrue(first.isStarted(), "the pool never ran");
        assertTrue(first.isShutdown(), "the pool outlived the solve");
        run("ExceptionSharedCallSite", FILTER_ALL);
        assertNotSame(first, Recorder.lastPool, "two solves share a pool");
        assertTrue(Recorder.lastPool.isShutdown());
        run("ExceptionSharedCallSite");
        assertFalse(Recorder.lastPool.isStarted(), "the default threshold started the pool");
    }

    /**
     * With call hubs (hub edges read by index) the filtered waves give the
     * same throw results as the sequential ones without hubs.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ExceptionSharedCallSite", "ExceptionManyCallers",
            "ExceptionOverOtherEdges", "CatchDispatch"})
    void hubEdgesGiveTheSameThrowResults(String main) {
        Run plain = run(main);
        Run hubbed = run(main, FILTER_ALL, "call-batching:batched", "call-hubs:true");
        assertEquals(plain.results(), hubbed.results(), main);
    }

    /**
     * Option {@code call-edge-chunks} on random programs in which every
     * thrower and lambda body is called by far more sites than a chunk
     * holds: the events, throw results, waves and counters are those
     * without the option, and at every new call edge and every object a
     * wave adds, each read index gives the edge that arrived there.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;", "cs:1-call;", "cs:ci;exception-wave-parallel-threshold:1;",
            "cs:1-obj;lambda-shared-edges:true;exception-wave-parallel-threshold:1;",
            "cs:1-call;lambda-shared-edges:true;call-batching:batched;call-hubs:true;"})
    void chunkedCallEdgesGiveTheSameWaves(String options, @TempDir Path dir) throws IOException {
        for (int seed = 0; seed < 3; ++seed) {
            String name = "Random" + seed;
            Path file = dir.resolve(name + ".java");
            Files.writeString(file, program(name, new Random(seed)));
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                    "-nowarn", "-Xlint:none", "--release", "8", "-d", dir.toString(), file.toString()));
            Run off = solve(dir, name, options);
            assertEquals(0, EdgeWatcher.chunks, "chunks without the option");
            Run on = solve(dir, name, options + "call-edge-chunks:true;");
            assertTrue(EdgeWatcher.chunks > 0, "no chunk in " + name);
            assertTrue(EdgeWatcher.checks > 1000, "checks " + EdgeWatcher.checks);
            String label = name + " " + options;
            assertEquals(off.events(), on.events(), label);
            assertEquals(off.results(), on.results(), label);
            assertEquals(off.emptyDiffs(), on.emptyDiffs(), label);
            assertEquals(off.waveStats(), on.waveStats(), label);
            assertEquals(off.parallelWaves(), on.parallelWaves(), label);
            assertEquals(off.skippedEdges(), on.skippedEdges(), label);
            assertEquals(off.counters(), on.counters(), label);
            System.out.println("call edge chunks " + label + ": " + EdgeWatcher.chunks + " chunks, "
                    + EdgeWatcher.checks + " checks, counters " + on.counters());
        }
    }

    private static Run solve(Path dir, String main, String options) {
        Recorder.last = null;
        EdgeWatcher.error = null;
        Main.main("-cp", dir.toString(), "-m", main, "-a",
                "pta=implicit-entries:false;only-app:false;handle-invokedynamic:true;"
                        + "lambda-deterministic-order:true;distinguish-string-constants:all;"
                        + options + "plugins:[" + EdgeWatcher.class.getName() + ","
                        + Recorder.class.getName() + "];");
        assertEquals(null, EdgeWatcher.error);
        assertTrue(Recorder.last != null, "no run recorded for " + main);
        return Recorder.last;
    }

    private static String program(String name, Random random) {
        StringBuilder s = new StringBuilder("class " + name + " {\n"
                + "static class A extends RuntimeException {}\n"
                + "static class B extends A {}\n"
                + "static class C extends RuntimeException {}\n"
                + "interface F { Object f(Object x); }\n"
                + "static F field;\n");
        String[] thrown = {"new A()", "new B()", "new C()"};
        for (int t = 0; t < 4; ++t) {
            s.append("static Object t").append(t).append("(Object x) {\n");
            for (int i = random.nextInt(2); i >= 0; --i) {
                s.append("if (x == null) throw ").append(thrown[random.nextInt(3)]).append(";\n");
            }
            if (t > 0) {
                s.append("return t").append(random.nextInt(t)).append("(x);\n}\n");
            } else {
                s.append("return x;\n}\n");
            }
        }
        s.append("static void fill(Object y) {\n");
        for (int l = 0; l < 4; ++l) {
            s.append("field = x -> t").append(random.nextInt(4)).append("(x);\n")
                    .append("field = x -> { t").append(random.nextInt(4)).append("(x); return y; };\n")
                    .append("field = ").append(name).append("::t").append(l).append(";\n");
        }
        s.append("}\n");
        for (int m = 0; m < 6; ++m) {
            s.append("static void m").append(m).append("(Object x) {\n");
            for (int i = 0; i < 45; ++i) {
                String call = random.nextBoolean() ? "field.f(x);" : "t" + random.nextInt(4) + "(x);";
                s.append(switch (random.nextInt(4)) {
                    case 0 -> "try { " + call + " } catch (A e) { x = e; }\n";
                    case 1 -> "try { " + call + " } catch (C e) { x = e; }\n";
                    default -> call + "\n";
                });
            }
            if (m > 0) {
                s.append("try { m").append(m - 1).append("(new Object()); } catch (B e) { x = e; }\n");
            }
            s.append("}\n");
        }
        return s.append("public static void main(String[] a) { fill(new Object()); m5(new Object());"
                + " m5(a); field = x -> { throw new B(); }; m4(a); }\n}\n").toString();
    }

    /**
     * Keeps, per callee, the call edges in the order they arrived and
     * compares the callee's reads by index with them.
     */
    public static class EdgeWatcher implements Plugin {

        static String error;

        static long checks;

        static long chunks;

        private static EdgeWatcher current;

        private Solver solver;

        private final Map<CSMethod, List<Edge<CSCallSite, CSMethod>>> arrived = new IdentityHashMap<>();

        private final List<CSMethod> callees = new ArrayList<>();

        private final Random random = new Random(1);

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            arrived.clear();
            callees.clear();
            checks = 0;
            chunks = 0;
            current = this;
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            List<Edge<CSCallSite, CSMethod>> edges = arrived.get(edge.getCallee());
            if (edges == null) {
                edges = new ArrayList<>();
                arrived.put(edge.getCallee(), edges);
                callees.add(edge.getCallee());
            }
            edges.add(edge);
            check(edge.getCallee(), edges.size() - 1);
            check(edge.getCallee(), random.nextInt(edges.size()));
        }

        /** Checks edges of callees at random, from inside a wave. */
        static void checkSome() {
            EdgeWatcher watcher = current;
            if (watcher != null && !watcher.callees.isEmpty()) {
                for (int i = 0; i < 8; ++i) {
                    CSMethod callee = watcher.callees.get(watcher.random.nextInt(watcher.callees.size()));
                    watcher.check(callee, watcher.random.nextInt(watcher.arrived.get(callee).size()));
                }
            }
        }

        private void check(CSMethod callee, int i) {
            ++checks;
            List<Edge<CSCallSite, CSMethod>> edges = arrived.get(callee);
            if (callee.getHubCount() != 0) {
                // hub edges follow the stored ones: no arrival order
                return;
            }
            Edge<CSCallSite, CSMethod> expected = edges.get(i);
            Edge<CSCallSite, CSMethod> edge = callee.getEdge(i);
            CSCallSite site = CSMethod.propagatesExceptions(expected) ? expected.getCallSite() : null;
            // an edge being added is stored before the plugins are told of it
            int untold = callee.getEdgeCount() - edges.size();
            if (untold < 0 || untold > 1 || !expected.equals(edge)
                    || callee.exceptionCallSiteAt(i) != site) {
                error = "edge " + i + " of " + callee + ": " + edge + " for " + expected;
            }
        }

        @Override
        public void onFinish() {
            arrived.forEach((callee, edges) -> {
                for (int i = 0; i < edges.size(); ++i) {
                    check(callee, i);
                }
                if (callee.getHubCount() == 0 && callee.getEdgeCount() != edges.size()) {
                    error = "edge count of " + callee;
                }
                if (callee.getHubCount() == 0 && !callee.getEdges().stream().toList().equals(edges)) {
                    error = "edges of " + callee;
                }
            });
            current = null;
            try {
                // every full block of every callee, counted in its list
                for (CSMethod callee : callees) {
                    Object list = value(callee, "edges");
                    Object[] full = list == null ? null : (Object[]) value(list, "chunks");
                    for (int k = 0; full != null && k < full.length; ++k) {
                        chunks += full[k] == null ? 0 : 1;
                    }
                }
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }
    }

    private static Object value(Object holder, String name) throws ReflectiveOperationException {
        Field field = holder.getClass().getDeclaredField(name);
        field.setAccessible(true);
        return field.get(holder);
    }

    private static Run run(String main, String... opts) {
        String[] all = new String[opts.length + 1];
        all[0] = "plugins:[" + Recorder.class.getName() + "]";
        System.arraycopy(opts, 0, all, 1, opts.length);
        Recorder.last = null;
        Tests.testPTA(false, DIR, main, all);
        assertTrue(Recorder.last != null, "no run recorded for " + main);
        return Recorder.last;
    }

    /**
     * @param events      in order: every object the exception analysis
     *                    adds to a variable, and every points-to set the
     *                    solver hands to the plugins
     * @param results     the throw results of every CS method
     */
    private record Run(List<String> events, List<String> results, long emptyDiffs,
                       String waveStats, long parallelWaves, long skippedEdges,
                       List<Long> counters) {
    }

    /**
     * Records the events and, after the solve, the results and counters.
     */
    public static class Recorder implements Plugin {

        static Run last;

        static SolverPool lastPool;

        static boolean poolShutDownAtFinish;

        static long poolStepsAtFinish;

        private Solver solver;

        private List<String> events;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            List<String> recorded = new ArrayList<>();
            events = recorded;
            Solver real = solver;
            Solver recording = (Solver) Proxy.newProxyInstance(
                    Solver.class.getClassLoader(), new Class<?>[]{Solver.class},
                    (proxy, method, args) -> {
                        if (method.getName().equals("addVarPointsTo")
                                && args.length == 3 && args[2] instanceof CSObj obj) {
                            EdgeWatcher.checkSome();
                            Var var = (Var) args[1];
                            recorded.add("add " + args[0] + ":" + var + "@"
                                    + var.getMethod() + " <- " + obj);
                        }
                        try {
                            return method.invoke(real, args);
                        } catch (InvocationTargetException e) {
                            throw e.getCause();
                        }
                    });
            ExceptionAnalysisAccess.replaceSolver(solver, recording);
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            events.add("pts " + csVar + " <- " + pts);
        }

        @Override
        public void onFinish() {
            ExceptionAnalysis analysis = ExceptionAnalysisAccess.of(solver);
            List<String> results = new ArrayList<>();
            for (CSMethod csMethod : solver.getCallGraph()) {
                CSMethodThrowResult result = csMethod.getThrowResult();
                if (result == null) {
                    continue;
                }
                results.add(csMethod + " uncaught " + result.mayThrowUncaught());
                for (Stmt stmt : csMethod.getMethod().getIR()) {
                    results.add(csMethod + " " + stmt + " "
                            + result.mayThrowExplicitly(stmt));
                }
            }
            assertFalse(results.isEmpty(), "no throw result recorded");
            for (CSMethod csMethod : solver.getCallGraph()) {
                for (int i = 0; i < csMethod.getEdgeCount(); ++i) {
                    Edge<CSCallSite, CSMethod> edge = csMethod.getEdge(i);
                    assertSame(CSMethod.propagatesExceptions(edge) ? edge.getCallSite() : null,
                            csMethod.exceptionCallSiteAt(i), csMethod + " edge " + i + " " + edge);
                }
            }
            lastPool = solver.getSolverPool();
            poolShutDownAtFinish = lastPool != null && lastPool.isShutdown();
            poolStepsAtFinish = lastPool == null ? -1 : lastPool.steps();
            // the call graph iterates its methods in no fixed order
            results.sort(null);
            ProgressCounters progress = solver.getProgressCounters();
            List<Long> counters = List.of(analysis.visits, progress.getEdgesVisited(),
                    progress.getEmptyDiffs(), progress.getEntriesDrained());
            last = new Run(List.copyOf(events), results, analysis.emptyDiffs,
                    analysis.waveStats.toString(), analysis.parallelWaves,
                    analysis.skippedEdges, counters);
        }
    }
}
