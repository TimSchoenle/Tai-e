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

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.exception.CatchAnalysis;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.MapBasedCSManager;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.Log2Histogram;
import pascal.taie.analysis.pta.core.solver.ProgressCounters;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.core.solver.SolverPool;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.ExceptionEntry;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.Throw;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.BitSetInterner;
import pascal.taie.util.collection.CopyOnWriteIndexerBitSet;
import pascal.taie.util.collection.IndexerBitSet;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.SetEx;

import java.util.ArrayDeque;
import java.util.Arrays;
import java.util.Collection;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Supplier;

public class ExceptionAnalysis implements Plugin {

    private static final Logger logger = LoggerFactory.getLogger(ExceptionAnalysis.class);

    private static final Comparator<CSObj> BY_GLOBAL_INDEX =
            Comparator.comparingInt(CSObj::getIndex);

    private Solver solver;

    private CSManager csManager;

    private TypeSystem typeSystem;

    private ExceptionObjIndexer exceptionIndexer;

    /**
     * Creates the sets of exception objects; every set it creates is over
     * {@link #exceptionIndexer}, so a set from elsewhere (such as a
     * points-to set) enters them element by element.
     */
    private Supplier<SetEx<CSObj>> setFactory;

    /**
     * Receives the exceptions new to a statement or call site, so that a
     * propagation allocates no set for them: they are read only until the
     * propagation that computed them ends (by {@link #handleNew}).
     */
    private SetEx<CSObj> newExceptions;

    /**
     * Lets equal sets of the throw results share their bits. Used by the
     * solver thread only; the tasks of {@link #findCovered} read the bits.
     */
    BitSetInterner interner;

    /**
     * Whether only application methods are analyzed (option only-app).
     */
    private boolean onlyApp;

    /**
     * The solver's progress counters, which this analysis bumps.
     */
    private ProgressCounters progress;

    /**
     * Map from thrown variables to the corresponding throw statements.
     */
    private MultiMap<Var, Throw> var2Throws = Maps.newMultiMap();

    /**
     * Map from each method with exception entries to the result of catch
     * analysis on it: the entries that may catch what each statement
     * throws, indexed by statement index. Read once per CS method, when
     * its {@link CSMethodThrowResult} is created.
     */
    private Map<JMethod, CSMethodThrowResult.Catchers> catchers = Maps.newMap(1024);

    /**
     * The wrapper objects of the {@link ExceptionWrappingEdge}s.
     */
    private ExceptionWrappers wrappers;

    /**
     * What the start of a class hands to the place that asks for it, or null
     * without option {@code class-start-exceptions}.
     */
    private @Nullable ClassStartExceptions classStarts;

    /**
     * The uncaught exceptions under option {@code exception-rings}, or null
     * without it. With it there are no waves and the work-list stays empty:
     * what a method throws itself goes to its own handlers at once
     * ({@link #throwHere}), and to its callers once the solver has no other
     * work ({@link #propagateInRings}).
     */
    private @Nullable ExceptionRings rings;

    /**
     * With {@link #rings}: the operations on whole sets, else null.
     */
    private @Nullable ExceptionSets sets;

    /**
     * With {@link #rings}: how many exceptions were put into the solver's
     * sets one by one, and how many with a copy of a whole set; set at the
     * end of the solve.
     */
    long movedExceptions;

    long copiedExceptions;

    /**
     * How often {@link #propagateInRings} had anything to do, and how many
     * rounds it took in all.
     */
    int flushes;

    int flushRounds;

    /**
     * A flush that takes longer is logged.
     */
    private static final double LOGGED_FLUSH_SECONDS = 5;

    private static final double NANOS_PER_SECOND = 1e9;

    /**
     * How many methods and hubs the largest ring had at the end of the solve.
     */
    int largestRing;

    /**
     * How many times the rings were found.
     */
    int ringBuilds;

    /**
     * With {@link #rings}: whether the exceptions of every statement are kept
     * (option {@code collect-throw-results}), not only of those that a
     * handler covers.
     */
    private boolean keepsAll;

    /**
     * With {@link #rings}: the methods whose uncaught exceptions somebody
     * besides their callers waits for (class initializers, callees of
     * wrapping edges), each with those that were told.
     */
    private Map<CSMethod, SetEx<CSObj>> watched = Maps.newLinkedHashMap();

    /**
     * Whether an exception new to a method joins the wave of that method that
     * waits in the work-list, if one does. So it is while the exceptions of
     * {@link #classStarts} go out, when the solver has no other work: each of
     * them goes to most methods of the program, so they go together.
     */
    private boolean merging;

    /**
     * Number of map probes on the propagation path: the explicit-exception
     * probes of throw statements and the catcher probes made when a
     * {@link CSMethodThrowResult} is created.
     */
    long mapProbes;

    /**
     * Number of propagations of a non-empty exception set to a statement.
     */
    long visits;

    /**
     * Number of call edges whose callee's uncaught set was read when the
     * edge was added.
     */
    long callEdgeReads;

    /**
     * Work-list of exception entries to be propagated.
     */
    private ArrayDeque<Work> workList = new ArrayDeque<>();

    /**
     * A drain whose work-list held more items than this replaces the
     * deque afterwards, as an {@link ArrayDeque} never shrinks.
     */
    private static final int TRIM_ABOVE = 1024;

    /**
     * Number of drained entries that brought no exception new to their
     * statement.
     */
    long emptyDiffs;

    /**
     * Largest number of items the work-list held.
     */
    int maxWorkListSize;

    /**
     * A wave over at least this many call edges finds, in parallel and
     * before it hands out its first edge, the callers whose call site
     * already throws all its exceptions (option
     * exception-wave-parallel-threshold).
     */
    private int parallelThreshold;

    /**
     * The number of edges that {@link #probeBlock} probes at once. A probe
     * reads a chain of objects that are rarely cached; the chains of
     * neighbouring probes do not depend on each other, so a tight loop over
     * them lets the processor load several at a time.
     */
    private static final int PROBE_BLOCK = 32;

    /**
     * The default of {@link #probeMinEdges}.
     */
    static final int PROBE_MIN_EDGES = 4;

    /**
     * A wave over at least this many call edges, but below
     * {@link #parallelThreshold}, is probed block by block
     * ({@link #probeBlock}); only for dense sets and without only-app.
     */
    int probeMinEdges = PROBE_MIN_EDGES;

    /**
     * Whether waves may be probed: the sets are dense, so that a probe only
     * reads, and every caller is analyzed.
     */
    private boolean probing;

    /**
     * The end of the last block probed of the wave at the head, at most one
     * wave at a time as it stays there until its last edge is taken; the
     * largest int while that wave is not probed.
     */
    private int probedEnd = Integer.MAX_VALUE;

    /**
     * The edges of the last block probed whose caller already throws all
     * exceptions of the wave at the call site, and those that propagate no
     * exception: bit {@code index % 64} for the edge at {@code index}.
     */
    private long probedCovered;

    private long probedNone;

    /**
     * The call sites of the block being probed; all null outside of
     * {@link #probeBlock}.
     */
    private final @Nullable CSCallSite[] probeSites = new CSCallSite[PROBE_BLOCK];

    /**
     * Number of buckets of {@link #waveStats}: bucket {@code b} holds the
     * waves over {@code [2^(b-1), 2^b)} call edges (bucket 0: no edge).
     */
    private static final int WAVE_BUCKETS = Integer.SIZE;

    /**
     * Per bucket of wave size: the waves, their call edges, and the edges
     * whose caller already threw all the exceptions of the wave.
     */
    final WaveStats waveStats = new WaveStats();

    /**
     * Number of waves whose covered callers were found in parallel, and
     * of the edges they skipped for it.
     */
    long parallelWaves;

    long skippedEdges;

    /**
     * Whether the solver's counters are on ({@link DefaultSolver#countersEnabled}).
     */
    private boolean counting;

    /**
     * With {@link #counting}: the sizes of the exception sets of the waves
     * filtered in parallel, the operand of each covered check.
     */
    final Log2Histogram operandSizes = new Log2Histogram();

    /**
     * Work counters of the waves, by bucket of wave size.
     */
    static final class WaveStats {

        final long[] waves = new long[WAVE_BUCKETS];

        final long[] edges = new long[WAVE_BUCKETS];

        final long[] emptyDiffs = new long[WAVE_BUCKETS];

        private void record(Wave wave) {
            int bucket = Integer.SIZE - Integer.numberOfLeadingZeros(wave.end);
            waves[bucket]++;
            edges[bucket] += wave.end;
            emptyDiffs[bucket] += wave.emptyDiffs;
        }

        private void clear() {
            Arrays.fill(waves, 0);
            Arrays.fill(edges, 0);
            Arrays.fill(emptyDiffs, 0);
        }

        @Override
        public String toString() {
            StringBuilder sb = new StringBuilder();
            for (int b = 0; b < WAVE_BUCKETS; b++) {
                if (waves[b] != 0) {
                    sb.append(sb.isEmpty() ? "" : "; ")
                            .append("<").append(1L << b).append(" edges: ")
                            .append(waves[b]).append(" waves, ")
                            .append(edges[b]).append(" edges, ")
                            .append(emptyDiffs[b]).append(" empty");
                }
            }
            return sb.isEmpty() ? "no waves" : sb.toString();
        }
    }

    /**
     * Work-list items.
     */
    private sealed interface Work permits Entry, CallEntry, Wave {
    }

    /**
     * Exceptions that {@code stmt} of {@code csMethod} may throw.
     */
    private record Entry(CSMethod csMethod, Stmt stmt, Set<CSObj> exceptions)
            implements Work {
    }

    /**
     * Exceptions that {@code callSite} may throw.
     */
    private record CallEntry(CSCallSite callSite, Set<CSObj> exceptions)
            implements Work {
    }

    /**
     * Uncaught exceptions of {@code callee} that go out over its call edges
     * {@code next} to {@code end - 1}, one edge at a time, each as an entry
     * at the head of the work-list.
     */
    private static final class Wave implements Work {

        private final CSMethod callee;

        private final Set<CSObj> exceptions;

        private final int end;

        private int next;

        /**
         * Whether the covered callers were looked for.
         */
        private boolean filtered;

        /**
         * The edges whose caller already throws all {@link #exceptions} at
         * the call site, by edge index; null if they were not looked for.
         */
        private boolean[] covered;

        /**
         * Whether no two edges of this wave come from one call site, so that
         * an edge found not covered is still not covered when taken; set
         * with {@link #covered}.
         */
        private boolean distinctCallSites;

        /**
         * Number of edges of this wave that brought nothing new.
         */
        private int emptyDiffs;

        private Wave(CSMethod callee, Set<CSObj> exceptions) {
            this.callee = callee;
            this.exceptions = exceptions;
            this.end = callee.getEdgeCount();
        }

        private boolean isDone() {
            return next >= end;
        }
    }

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.typeSystem = solver.getTypeSystem();
        // use sparse bit set only when exception objects are NOT merged
        boolean isSparse = !solver.getOptions().getBoolean("merge-exception-objects");
        // number exception objects locally, so that the width of a set
        // follows the number of exception objects, not the global indexes
        this.exceptionIndexer = new ExceptionObjIndexer();
        this.setFactory = () -> new CopyOnWriteIndexerBitSet<>(exceptionIndexer, isSparse);
        this.interner = new BitSetInterner();
        // rewritten by every propagation: a plain set, which never shares bits
        this.newExceptions = new IndexerBitSet<>(exceptionIndexer, isSparse);
        this.onlyApp = solver.getOptions().getBoolean("only-app");
        this.wrappers = new ExceptionWrappers(solver);
        this.classStarts = solver.getOptions().getBoolean("class-start-exceptions")
                ? new ClassStartExceptions(solver, setFactory) : null;
        this.progress = solver.getProgressCounters();
        this.rings = solver.getOptions().getBoolean("exception-rings")
                ? new ExceptionRings(setFactory, this::throwResultOf,
                this::throwAtCall, this::takesExceptions, interner) : null;
        this.sets = rings == null ? null : new ExceptionSets(
                solver::makePointsToSet, typeSystem, exceptionIndexer, isSparse);
        this.flushes = 0;
        this.flushRounds = 0;
        this.keepsAll = solver.getOptions().getBoolean("collect-throw-results");
        this.emptyDiffs = 0;
        this.maxWorkListSize = 0;
        this.mapProbes = 0;
        this.visits = 0;
        this.callEdgeReads = 0;
        this.parallelThreshold = solver.getOptions()
                .getInt("exception-wave-parallel-threshold");
        if (parallelThreshold < 1) {
            throw new ConfigException("exception-wave-parallel-threshold must be"
                    + " at least 1, got " + parallelThreshold);
        }
        this.probing = !isSparse && !onlyApp;
        this.probedEnd = Integer.MAX_VALUE;
        this.waveStats.clear();
        this.parallelWaves = 0;
        this.skippedEdges = 0;
        this.counting = DefaultSolver.countersEnabled(solver.getOptions());
        this.operandSizes.clear();
    }

    /**
     * For the throw statements in the method, analyzes and records all the
     * exception entries that handle the exceptions thrown by the statements.
     *
     * @param method the method that the solver meet now
     */
    @Override
    public void onNewMethod(JMethod method) {
        IR ir = method.getIR();
        Map<Stmt, List<ExceptionEntry>> potential = CatchAnalysis.getPotentialCatchers(ir);
        if (!potential.isEmpty()) {
            ExceptionEntry[][] byIndex = new ExceptionEntry[ir.getStmts().size()][];
            potential.forEach((stmt, entries) ->
                    byIndex[stmt.getIndex()] = entries.toArray(new ExceptionEntry[0]));
            catchers.put(method, new CSMethodThrowResult.Catchers(ir.getStmts(), byIndex));
        }
        if (classStarts != null) {
            classStarts.onNewMethod(method);
        }
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        if (classStarts != null) {
            classStarts.onNewCSMethod(csMethod);
            if (rings != null && csMethod.getMethod().isStaticInitializer()) {
                watched.put(csMethod, setFactory.get());
            }
        }
    }

    @Override
    public void onWorkListEmpty() {
        if (rings != null) {
            propagateInRings();
        }
    }

    @Override
    public void onPhaseFinish() {
        if (rings != null) {
            // nothing is left here, but when the time limit ended the phase:
            // then the log shows what this flush costs
            propagateInRings();
        }
        if (classStarts != null) {
            merging = true;
            while (classStarts.handOver(this::fromClassStart)) {
                if (rings != null) {
                    propagateInRings();
                } else {
                    propagateExceptions();
                }
            }
            merging = false;
        }
    }

    /**
     * The call statements {@code callSites} throw {@code exception} by
     * themselves: the machine throws it, no body of a callee does. Goes on at
     * once, as this analysis may have had its turn of an empty work-list.
     */
    public void throwAt(Collection<CSCallSite> callSites, CSObj exception) {
        callSites.forEach(callSite -> throwAlone(callSite, one(exception)));
        propagateAll();
    }

    /**
     * As {@link #throwAt} for the call of {@code edge}, as that edge hands on
     * what its callee throws: as it is, in the wrapper of the edge, or not at
     * all. Only for a new call edge: with {@link #rings} the exception goes on
     * when the solver's work-list is empty, as those of throw statements do.
     */
    public void throwsBesides(Edge<CSCallSite, CSMethod> edge, CSObj exception) {
        if (CSMethod.propagatesExceptions(edge)) {
            throwAlone(edge.getCallSite(), one(exception));
        } else if (edge instanceof ExceptionWrappingEdge) {
            for (ExceptionWrappers.Wrap wrap : wrappers.of(edge.getCallee())) {
                if (wrap.callSite().equals(edge.getCallSite())) {
                    wrap(wrap, one(exception));
                }
            }
        }
        if (rings == null) {
            propagateExceptions();
        }
    }

    /**
     * @return the field that the constructor {@code init} of
     * {@code Throwable} keeps the message in
     */
    public static JField messageField(JMethod init) {
        return ExceptionWrappers.storedIn(init, 0);
    }

    private SetEx<CSObj> one(CSObj exception) {
        SetEx<CSObj> thrown = setFactory.get();
        thrown.add(exception);
        return thrown;
    }

    private void throwAlone(CSCallSite callSite, Set<CSObj> thrown) {
        if (rings != null) {
            throwHere(callSite.getContainer(), callSite.getCallSite(), thrown);
        } else {
            workList.add(new CallEntry(callSite, thrown));
        }
    }

    private void propagateAll() {
        if (rings != null) {
            propagateInRings();
        } else {
            propagateExceptions();
        }
    }

    /**
     * {@code stmt} of {@code csMethod} may start {@code cls}, for another
     * reason than what the statement and its call edges show. Does nothing
     * without option {@code class-start-exceptions}.
     */
    void mayStart(CSMethod csMethod, Stmt stmt, JClass cls) {
        if (classStarts != null) {
            classStarts.mayStart(csMethod, stmt, cls);
        }
    }

    /**
     * Adds what the start of a class hands to {@code stmt}; the wave of what
     * {@code csMethod} does not catch waits in the work-list.
     */
    private void fromClassStart(CSMethod csMethod, Stmt stmt, Set<CSObj> exceptions) {
        progress.drainEntry(workList.size());
        if (rings != null) {
            throwHere(csMethod, stmt, exceptions);
        } else if (stmt instanceof Invoke invoke) {
            propagate(csManager.getCSCallSite(csMethod.getContext(), invoke), exceptions, true);
        } else {
            propagate(csMethod, stmt, exceptions);
        }
    }

    /**
     * @return the {@link CSMethodThrowResult} of {@code csMethod}, created
     * on the first call.
     */
    private CSMethodThrowResult throwResultOf(CSMethod csMethod) {
        CSMethodThrowResult result = csMethod.getThrowResult();
        if (result == null) {
            ++mapProbes;
            result = new CSMethodThrowResult(setFactory,
                    catchers.get(csMethod.getMethod()));
            csMethod.setThrowResult(result);
        }
        return result;
    }

    /**
     * Establishes the map from all exception references to related throw statements.
     *
     * @param stmt new reachable stmt
     */
    @Override
    public void onNewStmt(Stmt stmt, JMethod container) {
        if (stmt instanceof Throw throwStmt) {
            Var exceptionRef = throwStmt.getExceptionRef();
            var2Throws.put(exceptionRef, throwStmt);
        }
    }

    /**
     * If the csVar is an exception reference, propagate all the exception
     * it newly throws.
     *
     * @param csVar variable pointer
     * @param pts   objects added to the csVar points to set
     */
    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        Set<Throw> throwStmts = var2Throws.get(csVar.getVar());
        if (!throwStmts.isEmpty()) {
            Var exceptionRef = csVar.getVar();
            Context ctx = csVar.getContext();
            JMethod currentMethod = exceptionRef.getMethod();
            CSMethod currentCSMethod = csManager.getCSMethod(ctx, currentMethod);
            // copy element by element: pts is numbered by the global indexer
            SetEx<CSObj> thrown = setFactory.get();
            for (CSObj obj : pts) {
                thrown.add(obj);
            }
            if (rings != null) {
                throwStmts.forEach(throwStmt -> throwHere(currentCSMethod, throwStmt, thrown));
                return;
            }
            throwStmts.forEach(throwStmt -> workList.add(
                    new Entry(currentCSMethod, throwStmt, thrown)));
            propagateExceptions();
        }
    }

    /**
     * For a new call edge, the exception thrown by the callee method should be
     * propagated to its callers, and thrown by the invoke statement,
     * then we propagate the thrown exceptions accordingly.
     *
     * @param edge the newly established call edge
     */
    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        // a reflective edge into a constructor starts the class of that
        // constructor, and its errors come out as they are, also where the
        // edge wraps what the constructor throws. One into a method starts
        // nothing here: the member object may be of a class above it or
        // below (see ClassStartPlaces)
        if (classStarts != null && (edge instanceof ExceptionWrappingEdge
                ? edge.getCallee().getMethod().isConstructor()
                : CSMethod.propagatesExceptions(edge))) {
            classStarts.onNewCallEdge(edge.getCallSite(), edge.getCallee().getMethod());
        }
        if (rings != null && CSMethod.propagatesExceptions(edge)) {
            rings.onNewEdge(edge.getCallSite(), edge.getCallee());
        } else if (CSMethod.propagatesExceptions(edge)) {
            CSMethodThrowResult csResult = edge.getCallee().getThrowResult();
            if (csResult != null) {
                ++callEdgeReads;
                // the live set, as the unmodifiable view passed before:
                // it is only read, and the work-list is empty, so this
                // entry is drained first, before addUncaughtExceptions
                // can grow the set
                Set<CSObj> exceptions = csResult.uncaughtSet();
                if (!exceptions.isEmpty()) {
                    workList.add(new CallEntry(edge.getCallSite(), exceptions));
                    propagateExceptions();
                }
            }
        } else if (edge instanceof ExceptionWrappingEdge wrapping) {
            String wrapperName = wrapping.exceptionWrapper();
            if (wrapperName != null) {
                ExceptionWrappers.Wrap wrap = wrappers.add(
                        edge.getCallSite(), edge.getCallee(), wrapperName);
                CSMethodThrowResult csResult = edge.getCallee().getThrowResult();
                if (rings != null) {
                    watched.computeIfAbsent(edge.getCallee(), callee -> setFactory.get());
                }
                if (wrap != null && csResult != null) {
                    // the later ones arrive by handleNew
                    Set<CSObj> exceptions = csResult.uncaughtSet();
                    if (!exceptions.isEmpty()) {
                        wrap(wrap, exceptions);
                        propagateExceptions();
                    }
                }
            }
        }
    }

    /**
     * Adds {@code exceptions}, which a callee of a wrapping edge does not
     * catch, to the cause of the wrapper of the edge's call site, and queues
     * the wrapper as thrown by the call site the first time.
     */
    private void wrap(ExceptionWrappers.Wrap wrap, Set<CSObj> exceptions) {
        CSObj wrapper = wrappers.wrap(wrap, toPointsToSet(exceptions));
        if (wrapper != null) {
            SetEx<CSObj> thrown = setFactory.get();
            thrown.add(wrapper);
            if (rings != null) {
                CSCallSite callSite = wrap.callSite();
                throwHere(callSite.getContainer(), callSite.getCallSite(), thrown);
            } else {
                workList.add(new CallEntry(wrap.callSite(), thrown));
            }
        }
    }

    private PointsToSet toPointsToSet(Set<CSObj> exceptions) {
        if (sets != null) {
            return sets.toPointsToSet(exceptions);
        }
        // copy element by element: the exception sets are numbered locally
        PointsToSet pts = solver.makePointsToSet();
        exceptions.forEach(pts::addObject);
        return pts;
    }

    /**
     * With {@link #rings}: {@code stmt} of {@code csMethod} throws
     * {@code exceptions}, by itself or as the call of something that is no
     * method of the call graph.
     */
    private void throwHere(CSMethod csMethod, Stmt stmt, Set<CSObj> exceptions) {
        if (!takesExceptions(csMethod)) {
            return;
        }
        CSMethodThrowResult result = throwResultOf(csMethod);
        if (!keepsAll && result.catchersOf(stmt) == null) {
            rings.add(result, exceptions);
        } else if (stmt instanceof Invoke invoke) {
            throwAtCall(csManager.getCSCallSite(csMethod.getContext(), invoke), exceptions);
        } else {
            letThrough(csMethod, result, stmt,
                    result.propagate(stmt, exceptions, newExceptions, interner));
        }
    }

    /**
     * With {@link #rings}: a call throws {@code exceptions}.
     */
    private void throwAtCall(CSCallSite callSite, Set<CSObj> exceptions) {
        if (exceptions.isEmpty()) {
            return;
        }
        CSMethod csMethod = callSite.getContainer();
        CSMethodThrowResult result = throwResultOf(csMethod);
        letThrough(csMethod, result, callSite.getCallSite(),
                result.propagate(callSite, exceptions, newExceptions, true, interner));
    }

    private boolean takesExceptions(CSMethod csMethod) {
        // Temporary fix: skip non-application methods when only-app is enabled.
        return !onlyApp || csMethod.getMethod().isApplication();
    }

    private void letThrough(CSMethod csMethod, CSMethodThrowResult result,
                            Stmt stmt, Set<CSObj> diff) {
        if (!diff.isEmpty()) {
            Set<CSObj> uncaught = handleAtOnce(stmt, diff, csMethod, result);
            if (!uncaught.isEmpty()) {
                rings.add(result, uncaught);
            }
        }
    }

    /**
     * With {@link #rings}: hands the exceptions on to the callers, and tells
     * those who wait for the ones of {@link #watched}, which may make more.
     * A wrapper gets the exceptions of all its callees in a round together:
     * thousands of methods may be behind one reflective call.
     */
    private void propagateInRings() {
        int roundsBefore = flushRounds;
        long movedBefore = sets.moved();
        long copiedBefore = sets.copied();
        long start = System.nanoTime();
        Map<ExceptionWrappers.Wrap, SetEx<CSObj>> wrapped = Maps.newLinkedHashMap();
        while (rings.propagate(() -> solver.getCallGraph().reachableMethods())) {
            ++flushRounds;
            progress.addWave();
            watched.forEach((csMethod, told) -> {
                CSMethodThrowResult result = csMethod.getThrowResult();
                if (result == null || told.containsAll(result.uncaughtSet())) {
                    return;
                }
                interner.beforeChange(told);
                Set<CSObj> fresh = told.addAllDiff(result.uncaughtSet());
                interner.intern(told);
                JMethod method = csMethod.getMethod();
                if (classStarts != null && method.isStaticInitializer()) {
                    classStarts.onUncaught(method.getDeclaringClass(), fresh);
                }
                for (ExceptionWrappers.Wrap wrap : wrappers.of(csMethod)) {
                    wrapped.computeIfAbsent(wrap, w -> setFactory.get()).addAll(fresh);
                }
            });
            wrapped.forEach(this::wrap);
            wrapped.clear();
        }
        if (flushRounds == roundsBefore) {
            return;
        }
        ++flushes;
        sets.dropKept();
        double seconds = (System.nanoTime() - start) / NANOS_PER_SECOND;
        if (seconds > LOGGED_FLUSH_SECONDS) {
            logger.info("Exception flush {}: {} s, {} rounds, {} methods watched, {} exception"
                            + " objects; put into sets of the solver: {} one by one, {} with a copy",
                    flushes, Math.round(seconds), flushRounds - roundsBefore, watched.size(),
                    exceptionIndexer.size(), sets.moved() - movedBefore, sets.copied() - copiedBefore);
        }
    }

    /**
     * With {@link #rings} and {@link #keepsAll}: gives each call site what
     * its callees do not catch; those that a handler covers have it already.
     */
    private void collectCallSites() {
        solver.getCallGraph().reachableMethods().forEach(callee -> {
            CSMethodThrowResult result = callee.getThrowResult();
            if (result != null && !result.uncaughtSet().isEmpty()) {
                for (int i = 0; i < callee.getEdgeCount(); ++i) {
                    CSCallSite callSite = callee.exceptionCallSiteAt(i);
                    if (callSite != null && takesExceptions(callSite.getContainer())) {
                        throwResultOf(callSite.getContainer()).propagate(callSite,
                                result.uncaughtSet(), newExceptions, true, interner);
                    }
                }
            }
        });
    }

    /**
     * Propagates exceptions from callees to callers (and callers' caller).
     * When a statement throws new exceptions, call {@link #analyzeIntraUncaught}
     * to handle the exceptions that can be caught by the containing method.
     * If there are uncaught exceptions in the method, they will be propagated
     * to call site (invoke) of the method.
     */
    private void propagateExceptions() {
        int peak = 0;
        while (!workList.isEmpty()) {
            peak = Math.max(peak, workList.size());
            progress.drainEntry(workList.size());
            Work head = workList.peek();
            if (head instanceof Wave wave) {
                // the wave stays at the head until its last edge is taken,
                // so its entries drain where the entries queued per edge
                // used to: the edges do not change during a drain
                if (!wave.filtered) {
                    wave.filtered = true;
                    if (merging) {
                        // what is new from here on needs a wave of its own
                        throwResultOf(wave.callee).setWaiting(null);
                    }
                    probedEnd = Integer.MAX_VALUE;
                    if (wave.end >= parallelThreshold) {
                        findCovered(wave);
                    } else if (probing && wave.end >= probeMinEdges) {
                        probedEnd = 0;
                    }
                }
                CSCallSite callSite = takeEdge(wave);
                boolean done = wave.isDone();
                if (done) {
                    workList.poll();
                }
                if (callSite != null) {
                    progress.visitEdge();
                    // an edge found not covered is re-tested only if another
                    // edge of the wave may have added to its call site since
                    boolean retest = wave.covered == null || !wave.distinctCallSites;
                    if (propagate(callSite, wave.exceptions, retest)) {
                        wave.emptyDiffs++;
                    }
                }
                if (done) {
                    waveStats.record(wave);
                }
            } else if (head instanceof CallEntry callEntry) {
                workList.poll();
                propagate(callEntry.callSite(), callEntry.exceptions(), true);
            } else {
                workList.poll();
                Entry entry = (Entry) head;
                propagate(entry.csMethod(), entry.stmt(), entry.exceptions());
            }
        }
        progress.setPendingEntries(0);
        maxWorkListSize = Math.max(maxWorkListSize, peak);
        if (peak > TRIM_ABOVE) {
            workList = new ArrayDeque<>();
        }
    }

    /**
     * @return the call site of the next edge of {@code wave} that propagates
     * exceptions and whose caller was not found covered, or null if no such
     * edge is left; builds no edge object.
     * Each edge found covered counts as an entry that brought nothing new.
     */
    private @Nullable CSCallSite takeEdge(Wave wave) {
        boolean[] covered = wave.covered;
        boolean probed = probedEnd != Integer.MAX_VALUE;
        while (wave.next < wave.end) {
            if (wave.next >= probedEnd) {
                probeBlock(wave);
            }
            int index = wave.next++;
            if (probed ? (probedCovered >>> index & 1) != 0
                    : covered != null && covered[index]) {
                // the counters the sequential visit of this edge would
                // have moved (visitEdge, skips, handleNew's empty diff)
                progress.visitEdge();
                ++visits;
                emptyDiffs++;
                progress.addEmptyDiff();
                wave.emptyDiffs++;
                if (!probed) {
                    skippedEdges++;
                }
                if (wave.next < wave.end) {
                    // sequentially the rest of the wave is taken in the
                    // next loop iteration of propagateExceptions, which
                    // drains one entry (and may run the progress check)
                    progress.drainEntry(workList.size());
                }
                continue;
            }
            if (probed && (probedNone >>> index & 1) != 0) {
                continue;
            }
            CSCallSite callSite = wave.callee.exceptionCallSiteAt(index);
            if (callSite != null) {
                return callSite;
            }
        }
        return null;
    }

    /**
     * Finds, for the next {@link #PROBE_BLOCK} edges of {@code wave}, those
     * whose caller already throws all exceptions of the wave at the call
     * site. Only reads. Until the block is taken, only edges of this wave
     * are, which adds to the thrown sets and no edge: an edge found covered
     * stays covered, and taking it would bring nothing new, so it needs its
     * counters only; an edge found not covered is taken and tested again.
     */
    private void probeBlock(Wave wave) {
        int from = wave.next;
        int to = Math.min(wave.end, from + PROBE_BLOCK);
        CSMethod callee = wave.callee;
        Set<CSObj> exceptions = wave.exceptions;
        CSCallSite[] sites = probeSites;
        long none = 0;
        for (int i = from; i < to; ++i) {
            CSCallSite callSite = callee.exceptionCallSiteAt(i);
            sites[i - from] = callSite;
            if (callSite == null) {
                none |= 1L << i;
            }
        }
        long covered = 0;
        for (int i = from; i < to; ++i) {
            CSCallSite callSite = sites[i - from];
            if (callSite != null && CSMethodThrowResult.throwsAll(callSite, exceptions)) {
                covered |= 1L << i;
            }
        }
        Arrays.fill(sites, 0, to - from, null);
        probedCovered = covered;
        probedNone = none;
        probedEnd = to;
    }

    /**
     * Finds, in parallel, the edges of {@code wave} whose caller already
     * throws all exceptions of the wave at the call site. Nothing adds to
     * the call sites' thrown sets while the tasks run. A dense set only reads in
     * containsAll; a sparse set may drop its all-zero blocks there, which
     * changes no element. Two edges of one call site (a regular and an
     * other edge into the same callee) can make two tasks check one set;
     * a dropped block is zero either way, so each answer is the one a
     * single thread gives. The sets only grow while the wave drains, so an
     * edge found covered stays covered until it is taken, and taking it
     * would bring nothing new. An edge found not covered stays so until it
     * is taken unless an earlier edge of the wave adds to the same call
     * site's set, which needs two edges of one call site; the wave records
     * whether its callee rules that out ({@link CSMethod#hasDistinctCallSites}).
     * The tasks run on the solver's pool, or on this thread for a solver
     * without one; each writes only its own index.
     */
    private void findCovered(Wave wave) {
        boolean[] covered = new boolean[wave.end];
        CSMethod callee = wave.callee;
        Set<CSObj> exceptions = wave.exceptions;
        if (counting) {
            operandSizes.record(exceptions.size());
        }
        // the edges must not change while the tasks read them: nothing adds
        // an edge during a drain, so the edge count is still the wave's
        wave.distinctCallSites = callee.hasDistinctCallSites();
        SolverPool pool = solver.getSolverPool();
        if (pool != null) {
            pool.forEach(covered.length, i ->
                    covered[i] = isCovered(callee.exceptionCallSiteAt(i), exceptions));
        } else {
            for (int i = 0; i < covered.length; ++i) {
                covered[i] = isCovered(callee.exceptionCallSiteAt(i), exceptions);
            }
        }
        wave.covered = covered;
        parallelWaves++;
    }

    /**
     * @return whether {@link #propagate} over an edge from {@code callSite}
     * (null for an edge that propagates no exception) would count the
     * exceptions as bringing nothing new; reads only.
     */
    private boolean isCovered(@Nullable CSCallSite callSite, Set<CSObj> exceptions) {
        if (callSite == null || exceptions.isEmpty()) {
            return false;
        }
        CSMethod caller = callSite.getContainer();
        if (onlyApp && !caller.getMethod().isApplication()) {
            return false;
        }
        return CSMethodThrowResult.throwsAll(callSite, exceptions);
    }

    /**
     * Adds the exceptions to those that {@code stmt} of {@code csMethod} may
     * throw, and queues a wave of those that the method newly does not catch.
     */
    private void propagate(CSMethod csMethod, Stmt stmt, Set<CSObj> exceptions) {
        if (skips(csMethod, exceptions)) {
            return;
        }
        CSMethodThrowResult result = throwResultOf(csMethod);
        ++mapProbes;
        handleNew(csMethod, result, stmt,
                result.propagate(stmt, exceptions, newExceptions, interner));
    }

    /**
     * Adds the exceptions to those that {@code callSite} may throw, and
     * queues a wave of those that its container newly does not catch.
     *
     * @param retest as for {@link CSMethodThrowResult#propagate(CSCallSite, Set, SetEx, boolean, BitSetInterner)}
     * @return whether the exceptions brought nothing new to {@code callSite}
     * (false when the propagation was skipped).
     */
    private boolean propagate(CSCallSite callSite, Set<CSObj> exceptions, boolean retest) {
        CSMethod csMethod = callSite.getContainer();
        if (skips(csMethod, exceptions)) {
            return false;
        }
        CSMethodThrowResult result = throwResultOf(csMethod);
        return handleNew(csMethod, result, callSite.getCallSite(),
                result.propagate(callSite, exceptions, newExceptions, retest, interner));
    }

    /**
     * @return whether a propagation of {@code exceptions} into
     * {@code csMethod} does nothing; otherwise counts it as a visit.
     */
    private boolean skips(CSMethod csMethod, Set<CSObj> exceptions) {
        if (!takesExceptions(csMethod) || exceptions.isEmpty()) {
            return true;
        }
        ++visits;
        return false;
    }

    /**
     * Passes the exceptions {@code diff} new to {@code stmt} of
     * {@code csMethod} to its handlers, and queues a wave of those that the
     * method newly does not catch.
     *
     * @return whether {@code diff} is empty (nothing new to {@code stmt}).
     */
    private boolean handleNew(CSMethod csMethod, CSMethodThrowResult result,
                              Stmt stmt, Set<CSObj> diff) {
        if (diff.isEmpty()) {
            emptyDiffs++;
            progress.addEmptyDiff();
            return true;
        }
        Set<CSObj> uncaught = analyzeIntraUncaught(stmt, diff, csMethod, result);
        // only the exceptions new to the uncaught set go out: every
        // other one went out over each edge into csMethod when it
        // entered the set, or with the whole set when the edge was
        // added (onNewCallEdge), and those entries drained first
        Set<CSObj> fresh = uncaught.isEmpty()
                ? uncaught
                : result.addUncaughtExceptions(uncaught, interner);
        if (classStarts != null && !fresh.isEmpty()
                && csMethod.getMethod().isStaticInitializer()) {
            classStarts.onUncaught(csMethod.getMethod().getDeclaringClass(), fresh);
        }
        if (!fresh.isEmpty() && csMethod.getEdgeCount() > 0) {
            if (!merging) {
                workList.add(new Wave(csMethod, fresh));
                progress.addWave();
            } else if (result.getWaiting() != null) {
                result.getWaiting().addAll(fresh);
            } else {
                SetEx<CSObj> joined = setFactory.get();
                joined.addAll(fresh);
                result.setWaiting(joined);
                workList.add(new Wave(csMethod, joined));
                progress.addWave();
            }
            if (!wrappers.isEmpty()) {
                // the wave passes over the wrapping edges, which propagate nothing
                for (ExceptionWrappers.Wrap wrap : wrappers.of(csMethod)) {
                    wrap(wrap, fresh);
                }
            }
        }
        return false;
    }

    /**
     * Performs an intra-procedural analysis to compute the exceptions that are
     * not caught by the current method.
     *
     * @param currentStmt   the statements that throws exceptions
     * @param newExceptions the new-found exceptions thrown by currentStmt
     * @param csMethod      the csMethod containing currentStmt
     * @param result        the throw result of csMethod
     * @return the exceptions thrown by currentStmt but not caught by
     * csMethod: {@code newExceptions} itself when no handler catches any
     */
    private Set<CSObj> analyzeIntraUncaught(
            Stmt currentStmt,
            Set<CSObj> newExceptions,
            CSMethod csMethod,
            CSMethodThrowResult result) {
        ExceptionEntry[] entries = result.catchersOf(currentStmt);
        if (entries == null) {
            return newExceptions;
        }
        Context ctx = csMethod.getContext();
        // the exceptions still uncaught, in global index order, kept in
        // place: each handler keeps a prefix of what the previous one kept
        CSObj[] toCheck = inGlobalIndexOrder(newExceptions);
        int size = toCheck.length;
        for (ExceptionEntry entry : entries) {
            Type catchType = entry.catchType();
            Var exceptionRef = entry.handler().getExceptionRef();
            Type lastType = null;
            boolean lastCaught = false;
            int kept = 0;
            for (int i = 0; i < size; ++i) {
                CSObj newException = toCheck[i];
                Type type = newException.getObject().getType();
                if (type != lastType) {
                    lastType = type;
                    lastCaught = typeSystem.isSubtype(catchType, type);
                }
                if (!lastCaught) {
                    toCheck[kept++] = newException;
                } else {
                    solver.addVarPointsTo(ctx, exceptionRef, newException);
                }
            }
            size = kept;
        }
        if (size == toCheck.length) {
            return newExceptions;
        }
        SetEx<CSObj> uncaughtExceptions = setFactory.get();
        for (int i = 0; i < size; ++i) {
            uncaughtExceptions.add(toCheck[i]);
        }
        return uncaughtExceptions;
    }

    /**
     * As {@link #analyzeIntraUncaught} with {@link #rings}: a handler gets all
     * its exceptions as one set.
     */
    private Set<CSObj> handleAtOnce(Stmt stmt, Set<CSObj> exceptions,
                                    CSMethod csMethod, CSMethodThrowResult result) {
        ExceptionEntry[] entries = result.catchersOf(stmt);
        if (entries == null) {
            return exceptions;
        }
        IndexerBitSet<CSObj> left = sets.copyOf(exceptions);
        IndexerBitSet<CSObj> caught = sets.copyOf(Set.of());
        for (ExceptionEntry entry : entries) {
            caught.setTo(left);
            caught.retainAll(sets.caughtBy(entry.catchType()));
            if (!caught.isEmpty()) {
                solver.addVarPointsTo(csMethod.getContext(), entry.handler().getExceptionRef(),
                        sets.toPointsToSet(caught));
                left.removeAll(caught);
                if (left.isEmpty()) {
                    break;
                }
            }
        }
        return left;
    }

    /**
     * @return the given objects in the order of their global indexes, the
     * iteration order of sets over the global {@link CSObj} indexer, so the
     * solver receives caught objects in the same order whichever indexer
     * numbers the exception sets; a new array the caller may change.
     */
    private static CSObj[] inGlobalIndexOrder(Set<CSObj> objs) {
        CSObj[] sorted = objs.toArray(new CSObj[0]);
        if (sorted.length > 1) {
            Arrays.sort(sorted, BY_GLOBAL_INDEX);
        }
        return sorted;
    }

    /**
     * With {@link #counting}, logs the counters of the shared sets so far
     * at a census during the solve; reads only.
     */
    @Override
    public void onCensus() {
        if (counting) {
            logger.info("Exception work at the census: equal sets: {}", interner);
        }
    }

    @Override
    public void onFinish() {
        logCensus();
        if (!solver.getOptions().getBoolean("collect-throw-results")) {
            clear();
            return;
        }
        if (rings != null) {
            collectCallSites();
        }
        // Collects context-sensitive throw results and stores them in
        // a context-insensitive manner.
        PTAThrowResult throwResult = new PTAThrowResult();
        for (CSMethod csMethod : solver.getCallGraph()) {
            JMethod method = csMethod.getMethod();
            MethodThrowResult result = throwResult.getOrCreateResult(method);
            CSMethodThrowResult csResult = csMethod.getThrowResult();
            if (csResult != null) {
                result.addCSMethodThrowResult(csResult);
            }
        }
        solver.getResult().storeResult(getClass().getName(), throwResult);
        clear();
    }

    /**
     * Logs the work counters, then one line: how many exception objects
     * got a local index and, for a {@link MapBasedCSManager}, how many
     * throwable objects got a global
     * index and whether and when they ran out of their reserved range.
     */
    private void logCensus() {
        logger.info("Exception work: {} entries brought nothing new;"
                + " work-list peak {} items; equal sets: {}",
                emptyDiffs, maxWorkListSize, interner);
        if (rings != null) {
            largestRing = rings.largestRing();
            ringBuilds = rings.builds();
            movedExceptions = sets.moved();
            copiedExceptions = sets.copied();
            logger.info("Exception rings: {}; {} flushes of {} rounds, {} methods watched;"
                            + " exceptions put into sets of the solver: {} one by one, {} with a copy",
                    rings, flushes, flushRounds, watched.size(), movedExceptions, copiedExceptions);
        }
        logger.info("Exception waves: {}; {} waves filtered in parallel,"
                + " {} covered edges skipped", waveStats, parallelWaves, skippedEdges);
        if (counting) {
            logger.info("Exception filter operand sizes: {}", operandSizes);
        }
        if (csManager instanceof MapBasedCSManager mapBased) {
            MapBasedCSManager.ThrowableCensus census = mapBased.getThrowableCensus();
            logger.info("Exception objects: {} indexed by exception analysis;"
                            + " throwable objects: {} (reserved indexes {}, {})",
                    exceptionIndexer.size(), census.throwableObjects(), census.budget(),
                    census.budgetExceeded()
                            ? "exceeded after " + census.budgetExceededAfterMillis() + " ms"
                            : "not exceeded");
        } else {
            logger.info("Exception objects: {} indexed by exception analysis",
                    exceptionIndexer.size());
        }
    }

    private void clear() {
        var2Throws = null;
        catchers = null;
        wrappers = null;
        rings = null;
        sets = null;
        watched = null;
        classStarts = null;
        workList = null;
        newExceptions = null;
        interner.release();
    }
}
