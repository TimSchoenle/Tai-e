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

import org.apache.logging.log4j.Level;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.core.Appender;
import org.apache.logging.log4j.core.LogEvent;
import org.apache.logging.log4j.core.LoggerContext;
import org.apache.logging.log4j.core.appender.AbstractAppender;
import org.apache.logging.log4j.core.config.Property;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.core.solver.SolverPool;
import pascal.taie.ir.stmt.Nop;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.Throw;
import pascal.taie.util.Indexer;
import pascal.taie.util.collection.BitSetInterner;
import pascal.taie.util.collection.CopyOnWriteIndexerBitSet;
import pascal.taie.util.collection.IndexerBitSet;
import pascal.taie.util.collection.SetEx;
import pascal.taie.util.collection.SharedBits;

import java.io.IOException;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.function.Supplier;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Differential solve: the exception analysis with sets that share equal bits
 * gives the same events in the same order, throw results and counters as
 * with the plain sets it used before.
 */
public class ExceptionSetSharingTest {

    private static final String DIR = "exception";

    @ParameterizedTest
    @ValueSource(strings = {"ExceptionSharedCallSite", "ExceptionManyCallers",
            "ExceptionTwoHandlers", "ExceptionCircle", "ExceptionCircleAndRecursion",
            "ExceptionTreeAndRecursion", "ExceptionThrownTwice", "ExceptionNoneCaught",
            "ExceptionFromClinit", "ExceptionOverOtherEdges", "CatchDispatch"})
    void sharedSetsGiveTheSameEventsInTheSameOrder(String main) {
        for (String merge : new String[]{"true", "false"}) {
            for (String threshold : new String[]{"1", "1000000"}) {
                String[] opts = {"merge-exception-objects:" + merge,
                        "exception-wave-parallel-threshold:" + threshold};
                String label = main + " " + String.join(" ", opts);
                Object plain = run(main, PlainSetsRecorder.class, opts);
                assertEquals(0, SharedSetsRecorder.hits + SharedSetsRecorder.misses,
                        "the reference run interned sets " + label);
                Object shared = run(main, SharedSetsRecorder.class, opts);
                assertEquals(plain, shared, label);
            }
        }
    }

    @Test
    void equalSetsOfASolveAreShared() {
        run("ExceptionManyCallers", SharedSetsRecorder.class, "merge-exception-objects:true");
        System.out.println("ExceptionManyCallers: " + SharedSetsRecorder.hits + " hits, "
                + SharedSetsRecorder.misses + " misses");
        assertTrue(SharedSetsRecorder.misses > 0, "no set was interned");
        assertTrue(SharedSetsRecorder.hits > SharedSetsRecorder.misses,
                "the call sites of many callers do not share their sets");
    }

    /**
     * Sets that share bits are made by the factory of the throw results
     * only; the scratch set cannot share any.
     */
    @Test
    void theScratchSetIsAPlainSet() {
        run("ExceptionCircle", SharedSetsRecorder.class, "merge-exception-objects:true");
        assertSame(CopyOnWriteIndexerBitSet.class, SharedSetsRecorder.resultSetClass);
        assertSame(IndexerBitSet.class, SharedSetsRecorder.scratchClass);
    }

    /**
     * The table keeps bits alive, so it must not outlive the solve.
     */
    @Test
    void theTableIsReleasedAfterTheSolve() {
        for (String collect : new String[]{"true", "false"}) {
            run("ExceptionManyCallers", SharedSetsRecorder.class,
                    "merge-exception-objects:true", "collect-throw-results:" + collect);
            assertTrue(SharedSetsRecorder.misses > 0, "no set was interned");
            String counters = SharedSetsRecorder.analysis.interner.toString();
            assertTrue(counters.endsWith("table 0/16384 slots with 0 bytes"), counters);
        }
    }

    @Test
    void unmergedSparseSetsAreNotInterned() {
        run("ExceptionManyCallers", SharedSetsRecorder.class, "merge-exception-objects:false");
        assertEquals(0, SharedSetsRecorder.hits + SharedSetsRecorder.misses);
    }

    /**
     * Each of the three kinds of sets (statement, call site, uncaught) is
     * interned after a change, and its copy on write is counted before one.
     */
    @Test
    void everyKindOfSetIsInternedAndItsCopyCounted() throws ReflectiveOperationException {
        Supplier<SetEx<CSObj>> factory =
                () -> new CopyOnWriteIndexerBitSet<>(new ExceptionObjIndexerStub(), false);
        IndexerBitSet<CSObj> one = new IndexerBitSet<>(new ExceptionObjIndexerStub(), false);
        one.addIndex(1);
        IndexerBitSet<CSObj> more = new IndexerBitSet<>(new ExceptionObjIndexerStub(), false);
        more.addIndex(2);
        for (String kind : List.of("statement", "call site", "uncaught")) {
            BitSetInterner interner = new BitSetInterner();
            CSMethodThrowResult first = new CSMethodThrowResult(factory, null);
            CSMethodThrowResult second = new CSMethodThrowResult(factory, null);
            CSCallSite firstSite = callSite(factory);
            CSCallSite secondSite = callSite(factory);
            Stmt stmt = new Nop();
            grow(kind, first, firstSite, stmt, one, interner);
            grow(kind, second, secondSite, stmt, one, interner);
            assertEquals(1, interner.misses(), kind);
            assertEquals(1, interner.hits(), kind);
            assertEquals(0, interner.hitCopies(), kind);
            grow(kind, second, secondSite, stmt, more, interner);
            assertEquals(1, interner.hitCopies(), kind);
            assertEquals(2, interner.misses(), kind);
            grow(kind, second, secondSite, stmt, more, interner);
            assertEquals(1, interner.hitCopies(), "covered " + kind);
        }
    }

    private static void grow(String kind, CSMethodThrowResult result, CSCallSite callSite,
                             Stmt stmt, Set<CSObj> exceptions, BitSetInterner interner) {
        SetEx<CSObj> scratch = new IndexerBitSet<>(new ExceptionObjIndexerStub(), false);
        switch (kind) {
            case "statement" -> result.propagate(stmt, exceptions, scratch, interner);
            case "call site" -> result.propagate(callSite, exceptions, scratch, true, interner);
            default -> result.addUncaughtExceptions(exceptions, interner);
        }
    }

    private static CSCallSite callSite(Supplier<SetEx<CSObj>> factory)
            throws ReflectiveOperationException {
        Constructor<?> constructor = CSCallSite.class.getDeclaredConstructors()[0];
        constructor.setAccessible(true);
        CSCallSite callSite = (CSCallSite) constructor.newInstance(null, null, null);
        callSite.setThrownExceptions(factory.get());
        return callSite;
    }

    /**
     * The sets of the test above are filled by index, so no object is
     * looked up. All instances are equal, as contexts of sets.
     */
    private static final class ExceptionObjIndexerStub implements Indexer<CSObj> {

        @Override
        public int getIndex(CSObj o) {
            throw new AssertionError("an object was looked up");
        }

        @Override
        public CSObj getObject(int index) {
            throw new AssertionError("an object was looked up");
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof ExceptionObjIndexerStub;
        }

        @Override
        public int hashCode() {
            return 1;
        }
    }

    /**
     * A census logs the counters of the sharing only with the solver's
     * counters on.
     */
    @Test
    void aCensusLogsTheCountersOnlyWhenCounting() {
        run("ExceptionCircle", SharedSetsRecorder.class, "census:false");
        assertEquals(List.of(), censusMessages());
        run("ExceptionCircle", SharedSetsRecorder.class, "census:true");
        List<String> logged = censusMessages();
        assertEquals(1, logged.size(), logged.toString());
        assertTrue(logged.get(0).contains(" interns: "), logged.toString());
    }

    private static List<String> censusMessages() {
        List<String> messages = new ArrayList<>();
        Appender appender = new AbstractAppender("SharingCensus", null, null, true,
                Property.EMPTY_ARRAY) {
            @Override
            public void append(LogEvent event) {
                messages.add(event.getMessage().getFormattedMessage());
            }
        };
        appender.start();
        LoggerContext context = (LoggerContext) LogManager.getContext(false);
        context.getConfiguration().getRootLogger().addAppender(appender, Level.INFO, null);
        context.updateLoggers();
        try {
            SharedSetsRecorder.analysis.onCensus();
        } finally {
            context.getConfiguration().getRootLogger().removeAppender("SharingCensus");
            context.updateLoggers();
            appender.stop();
        }
        return messages;
    }

    /**
     * @return what {@link ExceptionWaveFilterTest.Recorder} recorded, a
     * record that compares by content.
     */
    private static Object run(String main, Class<? extends SharedSetsRecorder> recorder,
                              String... opts) {
        String[] all = new String[opts.length + 1];
        all[0] = "plugins:[" + recorder.getName() + "]";
        System.arraycopy(opts, 0, all, 1, opts.length);
        ExceptionWaveFilterTest.Recorder.last = null;
        SharedSetsRecorder.resultSetClass = null;
        SharedSetsRecorder.scratchClass = null;
        Tests.testPTA(false, DIR, main, all);
        Object last = ExceptionWaveFilterTest.Recorder.last;
        assertNotNull(last, "no run recorded for " + main);
        return last;
    }

    /**
     * Records a run of the analysis as it is, and the counters of its sets.
     */
    public static class SharedSetsRecorder extends ExceptionWaveFilterTest.Recorder {

        /**
         * The analysis of the last run.
         */
        static ExceptionAnalysis analysis;

        static long hits;

        static long misses;

        static long hitCopies;

        static int mostWords;

        static boolean statementsShare;

        static boolean callSitesShare;

        static boolean uncaughtShare;

        /**
         * The size of the pool that replaces the solver's own; 0 keeps it.
         */
        static int parallelism;

        static boolean solverHadPool;

        static int poolParallelism;

        static boolean poolStarted;

        static long poolSteps;

        static Class<?> resultSetClass;

        static Class<?> scratchClass;

        Solver solver;

        @Override
        public void setSolver(Solver solver) {
            super.setSolver(solver);
            this.solver = solver;
        }

        @Override
        public void onStart() {
            super.onStart();
            resultSetClass = ExceptionAnalysisAccess.setFactory(solver).get().getClass();
            scratchClass = field(solver, "newExceptions").getClass();
            SolverPool own = solver.getSolverPool();
            solverHadPool = own != null;
            if (parallelism != 0) {
                replacePool(newPool(parallelism));
                // the solve shuts down the pool it made
            }
        }

        @Override
        public void onFinish() {
            super.onFinish();
            analysis = ExceptionAnalysisAccess.of(solver);
            hits = analysis.interner.hits();
            misses = analysis.interner.misses();
            hitCopies = analysis.interner.hitCopies();
            SolverPool pool = solver.getSolverPool();
            poolParallelism = pool.parallelism();
            poolStarted = pool.isStarted();
            poolSteps = pool.steps();
            if (parallelism != 0) {
                pool.shutdown();
            }
            List<Set<CSObj>> statements = new ArrayList<>();
            List<Set<CSObj>> callSites = new ArrayList<>();
            List<Set<CSObj>> uncaught = new ArrayList<>();
            for (CSMethod method : solver.getCallGraph()) {
                CSMethodThrowResult result = method.getThrowResult();
                if (result == null) {
                    continue;
                }
                uncaught.add(result.uncaughtSet());
                for (Stmt stmt : method.getMethod().getIR()) {
                    Set<CSObj> set = result.mayThrowExplicitly(stmt);
                    (stmt instanceof Throw ? statements : callSites).add(set);
                }
            }
            statementsShare = SharedBits.anyTwoShare(statements);
            callSitesShare = SharedBits.anyTwoShare(callSites);
            uncaughtShare = SharedBits.anyTwoShare(uncaught);
            mostWords = Stream.of(statements, callSites, uncaught)
                    .flatMap(List::stream)
                    .mapToInt(SharedBits::sharedWords)
                    .max().orElse(0);
        }

        private static SolverPool newPool(int parallelism) {
            try {
                Constructor<SolverPool> constructor =
                        SolverPool.class.getDeclaredConstructor(int.class);
                constructor.setAccessible(true);
                return constructor.newInstance(parallelism);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }

        private void replacePool(SolverPool pool) {
            try {
                Field field = DefaultSolver.class.getDeclaredField("solverPool");
                field.setAccessible(true);
                field.set(solver, pool);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }

        static Object field(Solver solver, String name) {
            try {
                Field field = ExceptionAnalysis.class.getDeclaredField(name);
                field.setAccessible(true);
                return field.get(ExceptionAnalysisAccess.of(solver));
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }
    }

    /**
     * More exception types than the bits of one word.
     */
    private static final int TYPES = 70;

    /**
     * A chain of methods, each reached one step later than the one before:
     * each hands its own exception type to two throwing methods and a
     * virtual call, so their sets grow by many waves into the same call
     * sites, and each method lets out what the methods behind it throw. Two
     * methods of the chain catch a few types.
     */
    private static String chainProgram() {
        StringBuilder types = new StringBuilder();
        StringBuilder chain = new StringBuilder();
        for (int i = 0; i < TYPES; ++i) {
            types.append("class E").append(i).append(" extends RuntimeException {}\n")
                    .append("class T").append(i).append(" extends T {\n")
                    .append("  void run() { throw new E").append(i).append("(); }\n}\n");
            String next = i + 1 < TYPES ? "m" + (i + 1) + "();" : "";
            if (i % 30 == 20) {
                next = "try { " + next + " } catch (E" + (i + 5) + " e) { seen = e; }"
                        + " catch (E" + (i + 8) + " e) { seen = e; }";
            }
            chain.append("  static void m").append(i).append("() {\n")
                    .append("    if (seen == null) call(new T").append(i).append("());\n")
                    .append("    if (seen == null) first(new E").append(i).append("());\n")
                    .append("    if (seen == null) second(new E").append(i).append("());\n")
                    .append("    ").append(next).append("\n  }\n");
        }
        return "abstract class T { abstract void run(); }\n" + types
                + "public class Chain {\n  static Object seen;\n"
                + "  static void first(RuntimeException e) { throw e; }\n"
                + "  static void second(RuntimeException e) { throw e; }\n"
                + "  static void call(T t) { if (seen == null) t.run(); else t.run(); }\n"
                + chain
                + "  public static void main(String[] args) {\n"
                + "    try { m0(); } catch (RuntimeException e) { seen = e; }\n  }\n}\n";
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 3, 16})
    void manyTypesAndWavesGiveTheSameEventsOnPoolsOfAnySize(int parallelism, @TempDir Path dir)
            throws IOException {
        Files.writeString(dir.resolve("Chain.java"), chainProgram());
        SharedSetsRecorder.parallelism = parallelism;
        try {
            Object plain = runChain(dir, PlainSetsRecorder.class, true);
            assertEquals(0, SharedSetsRecorder.hits + SharedSetsRecorder.misses);
            assertPoolRan(parallelism);
            Object shared = runChain(dir, SharedSetsRecorder.class, true);
            assertPoolRan(parallelism);
            assertEquals(plain, shared);
            assertTrue(SharedSetsRecorder.hits > 0, "no hit");
            assertTrue(SharedSetsRecorder.hitCopies > 0, "no copy on write after a hit");
            assertTrue(SharedSetsRecorder.mostWords >= 2, "no shared set of two words");
            assertTrue(SharedSetsRecorder.statementsShare, "no two statement sets share");
            assertTrue(SharedSetsRecorder.callSitesShare, "no two call site sets share");
            assertTrue(SharedSetsRecorder.uncaughtShare, "no two uncaught sets share");
            // without merged objects the sets are sparse and share nothing
            Object plainSparse = runChain(dir, PlainSetsRecorder.class, false);
            assertEquals(plainSparse, runChain(dir, SharedSetsRecorder.class, false));
        } finally {
            SharedSetsRecorder.parallelism = 0;
        }
    }

    private static void assertPoolRan(int parallelism) {
        assertTrue(SharedSetsRecorder.solverHadPool, "the solve made no pool of its own");
        assertEquals(parallelism, SharedSetsRecorder.poolParallelism);
        assertTrue(SharedSetsRecorder.poolStarted, "the pool did not start");
        assertTrue(SharedSetsRecorder.poolSteps > 100,
                "the pool ran only " + SharedSetsRecorder.poolSteps + " steps");
    }

    private static Object runChain(Path dir, Class<? extends SharedSetsRecorder> recorder,
                                   boolean merge) {
        ExceptionWaveFilterTest.Recorder.last = null;
        Main.main("-cp", dir.toString(), "-m", "Chain", "-a",
                "pta=implicit-entries:false;only-app:true;exception-wave-parallel-threshold:1"
                        + ";merge-exception-objects:" + merge
                        + ";plugins:[" + recorder.getName() + "];");
        Object last = ExceptionWaveFilterTest.Recorder.last;
        assertNotNull(last, "no run recorded");
        return last;
    }

    /**
     * Records a run with the sets the analysis used before, of the same
     * numbering.
     */
    public static class PlainSetsRecorder extends SharedSetsRecorder {

        @Override
        @SuppressWarnings("unchecked")
        public void onStart() {
            super.onStart();
            Indexer<CSObj> indexer = (Indexer<CSObj>) field(solver, "exceptionIndexer");
            boolean isSparse = !solver.getOptions().getBoolean("merge-exception-objects");
            ExceptionAnalysisAccess.replaceSetFactory(solver,
                    () -> new IndexerBitSet<>(indexer, isSparse));
            assertFalse(ExceptionAnalysisAccess.setFactory(solver).get()
                    instanceof CopyOnWriteIndexerBitSet, "the factory was not replaced");
        }
    }
}
