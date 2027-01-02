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

package pascal.taie.analysis.pta.core.solver;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallGraphs;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.PointerAnalysisResultImpl;
import pascal.taie.analysis.pta.core.cs.CSCallGraph;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.CallSitePages;
import pascal.taie.analysis.pta.core.cs.element.EdgeChunks;
import pascal.taie.analysis.pta.core.cs.element.CallHub;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.MapBasedCSManager;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.RelayDescriptor;
import pascal.taie.analysis.pta.core.cs.element.StaticField;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelector;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.MergedArrayClasses;
import pascal.taie.analysis.pta.core.heap.MergedArrayObjs;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.gson.GsonBoundFields;
import pascal.taie.analysis.pta.gson.GsonReadClosure;
import pascal.taie.analysis.pta.gson.GsonReadTargets;
import pascal.taie.analysis.pta.gson.GsonWriteAccessors;
import pascal.taie.analysis.pta.gson.GuavaInvokableDoor;
import pascal.taie.analysis.pta.gson.EqualsBuilderRecursiveGuard;
import pascal.taie.analysis.pta.gson.GsonReflectGuards;
import pascal.taie.analysis.pta.gson.GsonReflectGuards2;
import pascal.taie.analysis.pta.gson.KeepSetFilter;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.analysis.pta.plugin.exception.CSMethodThrowResult;
import pascal.taie.analysis.pta.plugin.reflection.CheckedClassArguments;
import pascal.taie.analysis.pta.plugin.reflection.TestedClasses;
import pascal.taie.analysis.pta.plugin.reflection.TestedMethodArguments;
import pascal.taie.analysis.pta.plugin.reflection.TestedMethodCopies;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.analysis.pta.pts.HeapOwnerCensus;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.analysis.pta.pts.PointsToSetInterner;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.ConfigException;
import pascal.taie.config.JdkImage;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.InvokeStatic;
import pascal.taie.ir.exp.Literal;
import pascal.taie.ir.exp.NewExp;
import pascal.taie.ir.exp.NewMultiArray;
import pascal.taie.ir.exp.PhiExp;
import pascal.taie.ir.exp.ReferenceLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Phi;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StmtVisitor;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassHierarchyImpl;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.function.Consumer;
import java.util.function.Predicate;
import java.util.stream.Stream;

import static pascal.taie.language.classes.Signatures.FINALIZE;
import static pascal.taie.language.classes.Signatures.FINALIZER_REGISTER;

public class DefaultSolver implements Solver {

    private static final Logger logger = LoggerFactory.getLogger(DefaultSolver.class);

    /**
     * Descriptor for array objects created implicitly by multiarray instruction.
     */
    private static final Descriptor MULTI_ARRAY_DESC = () -> "MultiArrayObj";

    /** Option: array copies are new arrays, read per call site ({@link #inlinesClone}). */
    static final String COPIES_PER_CALL_SITE = "copies-per-call-site";

    static final String EMPTY_FINALIZERS = "empty-finalizers-unregistered";

    private static final String OBJECT_CLONE = "<java.lang.Object: java.lang.Object clone()>";

    /**
     * Descriptor of the array that a call of {@code Object.clone()} on an
     * array of references returns with option {@code copies-per-call-site}.
     */
    private static final Descriptor CLONE_COPY_DESC = () -> "ArrayCloneCopy";

    /**
     * Number that represents unlimited elapsed time.
     */
    private static final long UNLIMITED = -1;

    /**
     * Mask of the work list iterations at which the progress clock is read:
     * every 8192 iterations.
     */
    private static final long PROGRESS_CHECK_MASK = (1L << 13) - 1;

    private static final long NANOS_PER_SECOND = 1_000_000_000L;

    private static final long NANOS_PER_MS = 1_000_000L;

    private static final long BYTES_PER_MB = 1L << 20;

    private static final String PROGRESS_FORMAT = "PTA progress: elapsed_s={}"
            + " iterations={} pending_pointers={} pending_call_edges={}"
            + " cs_methods={} methods={} cs_call_edges={} pointers={}"
            + " heap_used_mb={}";

    /**
     * The work list counters after a progress line; it must not contain
     * {@code PTA progress}, which tools match to find the last progress line.
     */
    static final String PROGRESS_WORK_LIST_FORMAT = "Work list counters at progress: {}";

    private static final String PROGRESS_EXT_FORMAT = PROGRESS_FORMAT
            + " ext_pending={} ext_waves={} ext_drained={} ext_edges={}"
            + " ext_empty_diffs={}";

    private final AnalysisOptions options;

    private final HeapModel heapModel;

    private final ContextSelector contextSelector;

    private final CSManager csManager;

    private final ClassHierarchy hierarchy;

    private final TypeSystem typeSystem;

    private final PointsToSetFactory ptsFactory;

    /**
     * Shares equal points-to sets between pointers; null unless the option
     * {@code share-points-to-sets} is true.
     */
    @Nullable
    private final PointsToSetInterner interner;

    /**
     * With {@link #interner} and the option {@code pack-cold-sets} above 0:
     * the window over the pointers whose shared sets, held by them alone,
     * were changed last; a set that leaves it without a later change is
     * packed between two polls. Null otherwise, and after
     * {@link #releaseSolverState()}.
     */
    @Nullable
    private ColdSetQueue coldSoleSets;

    @Nullable
    private Consumer<Pointer> packColdSole;

    private final PropagateTypes propTypes;

    /**
     * See {@link #setObjectGuard}; null if there is none.
     */
    @Nullable
    private Predicate<CSObj> objectGuard;

    /**
     * One type filter per guard type: edges with the same guard type share
     * the filter (a filter's behavior depends only on its type and this
     * solver).
     */
    private final Map<Type, TypeFilter> typeFilters = Maps.newMap();

    /**
     * Applies the transfers of out-edges to a propagated delta, each type
     * filter once per delta.
     */
    private final DeltaTransfers deltaTransfers = new DeltaTransfers();

    /**
     * Keeps the type filter results on whole points-to sets that the
     * initial transfers of new array store edges and of new edges guarded
     * by a type compute, for the next such edge from the same pointer.
     */
    private final FilteredSetCache filteredSets;

    /**
     * Option {@code array-store-incremental-filter}: each propagation
     * moves the kept results of {@link #filteredSets} on to the grown set
     * of its pointer with the filtered difference, so that a new edge from
     * the pointer does not filter the whole set again.
     */
    private final boolean incrementalFilteredSets;

    /**
     * Whether only analyzes application code.
     */
    private final boolean onlyApp;

    /**
     * Whether an object whose class has an empty {@code finalize()} is not
     * registered for finalization (option {@code empty-finalizers-unregistered}).
     */
    private final boolean emptyFinalizersUnregistered;

    /**
     * Whether a call to a trivial getter is taken as a load at the call site
     * (option {@code trivial-getters}, px/s115-P57), see {@link #inlinesGetter}.
     */
    private final boolean trivialGetters;

    /**
     * For which receivers a call of a trivial instance field getter reads
     * the field at the call site (option {@code getter-inlining}, s118 N2),
     * see {@link #inlinesGetterLoad}.
     */
    private final GetterInlining getterInlining;

    /**
     * Whether a static or special call edge into a method that returns a
     * parameter unchanged passes the call's argument to its result (option
     * {@code identity-call-passthrough} exact or regular, px/s118 cx2), see
     * {@link #passedParam}.
     */
    private final boolean passExactCalls;

    /**
     * Whether a virtual or interface call edge does the same (option
     * {@code identity-call-passthrough} regular or lambda).
     */
    private final boolean passVirtualCalls;

    /**
     * Whether a lambda call edge does the same, through
     * {@link #lambdaIdentityParam} (option {@code identity-call-passthrough}
     * lambda, px/s118 cx9).
     */
    private final boolean passLambdaCalls;

    /**
     * Whether a call of a method that returns its receiver gives back the
     * receivers of the call (option {@code identity-call-receiver}).
     */
    private final boolean passReceivers;

    /**
     * Whether a call of a method that returns its parameter or null passes
     * the argument, as one that returns its parameter does (option
     * {@code identity-call-or-null}).
     */
    private final boolean passOrNull;

    /**
     * How {@link #processCall} handles the receiver objects of one call site
     * (option {@code call-batching}, px/s116 L-B).
     */
    private final CallBatching callBatching;

    /**
     * Batched {@link #processCall}: per receiver type of the current call
     * site its callee, or {@link #UNRESOLVED}.
     */
    private final IdentityScratchMap batchTypes = new IdentityScratchMap();

    /**
     * Option {@code perf-dispatch-fastpath}: {@link #batchCallee} answers a
     * receiver of the type it answered last at the current call site without
     * a look into {@link #batchTypes}, and {@link ClassHierarchyImpl} keeps a
     * cache in front of its dispatch answers while {@link #solve} runs.
     */
    private final boolean dispatchFastPath;

    /**
     * The receivers of batched calls split by callee; null without option {@code perf-receiver-splits}.
     */
    private final @Nullable ReceiverSplits receiverSplits;

    /**
     * Option {@code perf-receiver-runs}.
     */
    private final boolean receiverRunsWanted;

    /**
     * The receivers of the current batched call site; null without option
     * {@code perf-receiver-runs}, and while a probe is on that looks at
     * every single add or offer.
     */
    private @Nullable ReceiverRuns receiverRuns;

    /**
     * With {@link #dispatchFastPath}: the receiver type that
     * {@link #batchCallee} answered last at the current call site, null
     * before the first; reset with {@link #batchTypes}.
     */
    private @Nullable Type batchLastType;

    /**
     * The value of {@link #batchLastType} in {@link #batchTypes}.
     */
    private @Nullable Object batchLastCallee;

    /**
     * Batched {@link #processCall}: per callee of the current call site its
     * CS callee when the selector says its context does not depend on the
     * receiver object, otherwise {@link #RECEIVER_DEPENDENT}.
     */
    private final IdentityScratchMap batchCallees = new IdentityScratchMap();

    /**
     * Batched {@link #processCall}: the distinct CS callees (callee nodes) of
     * the current call site in first-offer order, each with the CS
     * {@code this} variable of its callee or {@link #IGNORED_THIS}.
     */
    private final IdentityScratchMap batchNodes = new IdentityScratchMap();

    /**
     * Whether a batched {@link #processCall} runs; it uses the scratch maps
     * above and must not run nested.
     */
    private boolean inCallBatch;

    /**
     * Plain call offers (receiver object, callee) made by {@link #processCall}
     * in either mode, and those of them whose callee context batched
     * {@link #processCall} took as independent of the receiver object (0
     * with {@code per-object}); counted only when the counters are kept.
     */
    private long plainOffers;

    private long receiverFreeOffers;

    /**
     * Callee dispatches ({@link CallGraphs#resolveCallee}) made by
     * {@link #processCall}: one per receiver object with {@code per-object},
     * one per receiver type and call site within one points-to delta when
     * batched; counted only when the counters are kept.
     */
    private long dispatches;

    /**
     * Offers of {@link #processCall} that checked the call edge and looked up
     * the {@code this} variable: every offer with {@code per-object}, the
     * first offer of each CS callee at a call site within one points-to delta
     * when batched; counted only when the counters are kept.
     */
    private long firstOffers;

    private static final Object UNRESOLVED = new Object();

    private static final Object RECEIVER_DEPENDENT = new Object();

    private static final Object IGNORED_THIS = new Object();

    /**
     * Values of option {@code getter-inlining}.
     */
    enum GetterInlining {
        /**
         * {@code false}: every getter call passes the getter's return.
         */
        OFF,
        /**
         * {@code exact} (also {@code true}, the spelling before mode
         * {@code all}): only for a receiver whose callee context the selector
         * reports exact
         * ({@link ContextSelector#isInstanceContextReceiverExact}); every
         * context-insensitive result stays.
         */
        EXACT,
        /**
         * {@code all}: for every receiver dispatched to the getter. The
         * call's result for receiver {@code o} is {@code o.f}, so the union
         * of the fields over the site's receivers in the caller's context
         * holds every real result, and is a subset of what the getter's
         * merged return passes: context-insensitive results can only shrink.
         */
        ALL,
        /**
         * {@code all-lambda} (px/s118 cx15): {@link #ALL}, and the same for
         * the lambda call edges into a getter
         * ({@link DefaultSolver#lambdaGetterField}):
         * a method reference to a getter runs it on the receiver it is
         * handed, so the call's result for receiver {@code o} is
         * {@code o.f} there too. A value of its own, so that {@code all}
         * keeps its results.
         */
        ALL_LAMBDA;

        static GetterInlining of(String value) {
            return switch (value) {
                case "false" -> OFF;
                case "true", "exact" -> EXACT;
                case "all" -> ALL;
                case "all-lambda" -> ALL_LAMBDA;
                default -> throw new ConfigException(
                        "getter-inlining must be false, exact (or true), all or all-lambda: "
                                + value);
            };
        }
    }

    /**
     * Values of option {@code call-batching}.
     */
    enum CallBatching {
        /**
         * {@code per-object}: each receiver object resolves, selects and adds
         * its edge alone.
         */
        OFF,
        /**
         * {@code batched}: per call site, one dispatch per receiver type, one context
         * selection per callee whose context does not depend on the receiver
         * ({@link ContextSelector#isInstanceContextReceiverFree}), and one
         * edge check and this-variable lookup per CS callee. Within one
         * points-to delta of a call site it queues no equal call edge twice
         * (per-object queues one per receiver object), so the solver polls
         * fewer work-list
         * entries: its iteration count, and with it the cadence of the
         * progress log and of the live census, can be lower than with
         * {@link #OFF}, while the solver events and their order are the same.
         */
        ON,
        /**
         * {@link #ON}, and every receiver-free context is checked against
         * the per-object selection.
         */
        VERIFY;

        static CallBatching of(String value) {
            return switch (value) {
                case "per-object" -> OFF;
                case "batched" -> ON;
                case "verify" -> VERIFY;
                default -> throw new ConfigException(
                        "call-batching must be batched, per-object or verify: " + value);
            };
        }
    }

    /**
     * The trivial getter shape of each resolved callee, made on first use.
     */
    private final Map<JMethod, TrivialGetter> getterShapes = Maps.newMap();

    /**
     * {@link #identityParam} of each callee of a call edge, made on first
     * use (option {@code identity-call-passthrough}).
     */
    private final Map<JMethod, Integer> identityParams = Maps.newMap();

    /**
     * {@link IdentityReturns#isReceiver} of each callee of such a call.
     */
    private final Map<JMethod, Boolean> receiverReturns = Maps.newMap();

    /**
     * Time limit for pointer analysis (in seconds).
     */
    private final long timeLimit;

    /**
     * Where a solve stopped by {@link #timeLimit} writes its
     * {@link ProbeSnapshot} (option {@code probe-snapshot}); null when off.
     */
    private final @Nullable Path probeSnapshotDir;

    /**
     * Whether a time-limit stop writes the probe snapshot when it ends the
     * main loop, before the plugins' phase-end work (option
     * {@code probe-snapshot-at-stop}); false writes it after the phase end.
     */
    private final boolean probeSnapshotAtStop;

    /**
     * The summary row that names when a snapshot written by
     * {@code probe-snapshot-at-stop} was cut: a label, not a counter.
     */
    private static final String[] CUT_BEFORE_PHASE_END =
            {"cut", "time-limit, before phase end"};

    /**
     * Whether a solve that reaches its fixed point writes the probe snapshot
     * too (option {@code probe-snapshot-at-end}, a diagnostic of converged
     * runs).
     */
    private final boolean probeSnapshotAtEnd;

    /**
     * The summary row of a snapshot written by {@code probe-snapshot-at-end}:
     * a label, not a counter.
     */
    private static final String[] CUT_FIXED_POINT = {"cut", "fixed point"};

    /**
     * Whether the last solve wrote its probe snapshot before the phase end
     * of its time-limit stop (option {@code probe-snapshot-at-stop}).
     */
    private boolean snapshotCutBeforePhaseEnd;

    /**
     * The writer table of the probe snapshot (option
     * {@code probe-field-writers}, read only with {@code probe-snapshot});
     * null when off, then each hook below is one null check.
     */
    private final @Nullable FieldWriterTable fieldWriters;

    /**
     * The array writer table of the probe snapshot (option
     * {@code probe-array-writers}, read only with {@code probe-snapshot});
     * null when off, then each hook below is one null check.
     */
    private final @Nullable ArrayWriterTable arrayWriters;

    /**
     * The pool-origin table of the probe snapshot (option
     * {@code probe-pool-origins}, read only with {@code probe-snapshot});
     * null when off, then each hook below is one null check.
     */
    private final @Nullable PoolOriginTable poolOrigins;

    /**
     * What no statement of a body and no call edge tells (option
     * {@code pfg-plugin-flows}), new for every solve; null when off, then
     * each hook below is one null check.
     */
    private @Nullable PluginFlows pluginFlows;

    /**
     * The method whose callbacks {@link Plugin#onNewMethod} and
     * {@link Plugin#onNewStmt} run, null if none do.
     */
    private @Nullable JMethod newMethod;

    /**
     * The cap of membership tests per escape table of the probe snapshot
     * (option {@code probe-escape-edges}, read only with
     * {@code probe-snapshot}); 0 when off. Read only when a snapshot is
     * written, never during the solve.
     */
    private final long escapeEdgesCap;

    /**
     * The member-door table of the probe snapshot (option
     * {@code probe-member-doors}, read only with {@code probe-snapshot});
     * null when off, then each hook below is one null check.
     */
    private final @Nullable MemberDoorTable memberDoors;

    /**
     * The largest points-to sets of the largest-sites table of the probe
     * snapshot (option {@code probe-largest-sites}, read only with
     * {@code probe-snapshot}); 0 when off. Read only when a snapshot is
     * written, never during the solve.
     */
    private final int largestSites;

    private TimeLimiter timeLimiter;

    /**
     * Interval between progress lines in nanoseconds; 0 means off
     * (option {@code progress-interval}, in seconds). Not final only for
     * {@link #setProgressCheckForTesting(long, long)}.
     */
    private long progressIntervalNanos;

    /**
     * Mask of the work list iterations at which the progress clock is read;
     * {@link #PROGRESS_CHECK_MASK} except in tests.
     */
    private long progressCheckMask = PROGRESS_CHECK_MASK;

    private final ProgressCounters progressCounters = new ProgressCounters();

    /**
     * What the rules refused, with the place.
     */
    private final LeftOut leftOut = new LeftOut();

    /**
     * The block-sharing probe (option {@code call-block-probe}), null when
     * off; it only counts.
     */
    private @Nullable CallBlockProbe blockProbe;

    /**
     * Whether the plain call edges of batched {@link #processCall} are linked
     * through call hubs (option {@code call-hubs}, px/s116 re-keyed B).
     */
    private final boolean callHubs;

    /**
     * A call site with this many hubs links its later fresh callee nodes as
     * stored edges, which bounds the hub scan of
     * {@link CSCallSite#hasPlainEdge}.
     */
    static final int HUB_REFS_MAX = 16;

    private static final RelayDescriptor HUB_RELAY_DESC = () -> "CallHubRelay";

    private static final RelayDescriptor ADDED_USES_DESC = () -> "AddedServiceUses";

    /** The call hubs of the current solve by key. */
    private CallHubTable hubTable = new CallHubTable();

    /** The hub link of the current batched call site, null if none yet. */
    private @Nullable HubLink batchLink;

    /** The nodes {@link #batchLink} holds. */
    private final IdentityScratchMap linkSeen = new IdentityScratchMap();

    /** Call hub counters of the current solve. */
    private long hubsCreated;

    private long hubJoins;

    private long hubTargets;

    private long hubEdges;

    private long hubDirectLinks;

    /**
     * Work list entries processed by the current solve.
     */
    private long iterations;

    /**
     * Context-sensitive call edges added to the call graph by the current
     * solve; kept because counting the graph's edges is not O(1).
     */
    private long csCallEdges;

    private long progressLines;

    private long solveStartNanos;

    private long lastProgressNanos;

    /**
     * Whether the analysis has reached time limit.
     */
    private volatile boolean isTimeout;

    /**
     * Whether the last analysis stopped at its time limit with work left.
     */
    private boolean stoppedByTimeLimit;

    private Plugin plugin;

    private WorkList workList;

    /**
     * The poll order of option {@code worklist-order} that the work list
     * follows; null for {@code fifo}.
     */
    private @Nullable PollPriority pollPriority;

    /**
     * Whether {@link #releaseSolverState()} ran: from then on the solver
     * refuses new work (points-to entries, call edges, pointer flow edges),
     * which it would never process.
     */
    private boolean solverStateReleased;

    /**
     * The census taken at the finish with the option {@code census}, or
     * null if the option is off.
     */
    private @Nullable SolverCensus census;

    /**
     * The heap owner census taken with {@link #census}, or null.
     */
    private @Nullable HeapOwnerCensus owners;

    /**
     * When a census is taken during the solve (see {@link LiveCensusClock}).
     */
    private LiveCensusClock liveCensusClock;

    /**
     * The censuses taken during the last solve, and the last of them, or
     * null if none was taken.
     */
    private long liveCensuses;

    /**
     * The time the censuses during the last solve took, reported apart
     * from the solve (a time limit still counts it).
     */
    private long liveCensusNanos;

    private @Nullable SolverCensus lastLiveCensus;

    private @Nullable HeapOwnerCensus lastLiveOwners;

    /**
     * Whether the measurement counters of the solver, its work list, its
     * interner and the type filters are kept and logged (with the option
     * {@code census} or the system property {@value #COUNTERS_PROPERTY});
     * they change no result and no order.
     */
    private final boolean counting;

    /**
     * The work list's cold window over the merged pending deltas (option
     * {@code pack-cold-deltas}); 0 packs none again.
     */
    private final int coldDeltaWindow;

    static final String COUNTERS_PROPERTY = "taie.pta.counters";

    /**
     * The system property that times each fan-out of at least
     * {@link #fanOutTimeMinDegree} targets into {@link #fanOutTimes}; apart
     * from {@link #COUNTERS_PROPERTY}, which is too slow for a full run.
     * Cost on: two {@link System#nanoTime} per measured fan-out, and one
     * {@code getOutDegree} per fan-out. Cost off: one null test of a final
     * field per fan-out. It changes no result and no order.
     */
    static final String FAN_OUT_TIMES_PROPERTY = "spd.fanout.times";

    /**
     * The system property for the smallest out-degree that is timed;
     * {@value #DEFAULT_FAN_OUT_TIME_MIN_DEGREE} unless a test lowers it.
     */
    static final String FAN_OUT_TIMES_MIN_PROPERTY = "spd.fanout.times.min";

    static final int DEFAULT_FAN_OUT_TIME_MIN_DEGREE = 64;

    /**
     * The system property for the seconds between two table lines of
     * {@link #fanOutTimes} during the solve, checked on the progress
     * interval; {@value #DEFAULT_FAN_OUT_TIMES_INTERVAL_S} unless a test
     * lowers it.
     */
    static final String FAN_OUT_TIMES_INTERVAL_PROPERTY = "spd.fanout.times.interval.s";

    static final int DEFAULT_FAN_OUT_TIMES_INTERVAL_S = 600;

    /**
     * The fan-out time histogram, null (nothing created) unless the
     * property {@value #FAN_OUT_TIMES_PROPERTY} is set; read once.
     */
    private final @Nullable FanOutTimes fanOutTimes =
            Boolean.getBoolean(FAN_OUT_TIMES_PROPERTY)
                    ? new FanOutTimes(Integer.getInteger(FAN_OUT_TIMES_INTERVAL_PROPERTY,
                    DEFAULT_FAN_OUT_TIMES_INTERVAL_S) * NANOS_PER_SECOND) : null;

    private final int fanOutTimeMinDegree = Integer.getInteger(
            FAN_OUT_TIMES_MIN_PROPERTY, DEFAULT_FAN_OUT_TIME_MIN_DEGREE);

    /**
     * The guards listed in the type filter block at the finish (see
     * {@link TypeFilter#guardsBlock}).
     */
    private static final int GUARD_LINES = 20;

    /**
     * @return whether the measurement counters are kept for a pointer
     * analysis with these options: with the option {@code census} or the
     * system property {@value #COUNTERS_PROPERTY}. Plugins that keep
     * counters of their own ask this too.
     */
    public static boolean countersEnabled(AnalysisOptions options) {
        return options.getBoolean("census") || Boolean.getBoolean(COUNTERS_PROPERTY);
    }

    /**
     * The origins of new points-to work that the counters tell apart, an
     * index into {@link #addsByOrigin}: the initial flow of a new pointer
     * flow edge, the fan-out of a propagation, the receiver objects of
     * {@link #processCall}, and everything else (statements, plugins).
     */
    static final int ORIGIN_OTHER = 0;

    static final int ORIGIN_INITIAL_FLOW = 1;

    static final int ORIGIN_FAN_OUT = 2;

    static final int ORIGIN_PROCESS_CALL = 3;

    private static final String[] ORIGIN_NAMES = {
            "other", "initial_flow", "fan_out", "process_call"};

    private static final String[] MERGE_ORIGIN_NAMES = {
            "other", "initial_flow", "fan_out", "process_call", "again"};

    /** The adds of {@link #addPointsToAgain}, told apart in {@link #mergeOrigins} only. */
    private static final int ORIGIN_AGAIN = 4;

    /** Counts the merges by origin; null unless the counters are kept. */
    private final @Nullable MergeOrigins mergeOrigins;

    /** The callee and call site of the getter load offered last, for {@link #mergeOrigins}. */
    private @Nullable Object lastGetter;

    private @Nullable Object lastGetterSite;

    /**
     * The origin of the points-to work being added; kept only with
     * {@link #counting}.
     */
    private int addOrigin = ORIGIN_OTHER;

    private final long[] addsByOrigin = new long[ORIGIN_NAMES.length];

    /**
     * Per propagation with a non-empty diff, kept only with
     * {@link #counting}: the out-degree of the pointer (the targets the diff
     * fans out to) and the size of the diff (the operand of each target's
     * transfer).
     */
    private final Log2Histogram fanOutSizes = new Log2Histogram();

    private final Log2Histogram diffSizes = new Log2Histogram();

    private CSCallGraph callGraph;

    /**
     * Whether the option {@code cast-operand-filter} is on.
     */
    private final boolean filterCastOperands;

    /**
     * The self stores left out (option {@code array-self-stores}), or null
     * without the option.
     */
    private final @Nullable ArraySelfStores selfStores;

    /**
     * The sort routines whose stores write only into the arrays they
     * allocate (option {@code premise-sort-own-elements}, S118-P17), or null
     * without the option or when it stands down.
     */
    private final @Nullable SortOwnElements sortOwnElements;

    /**
     * {@code Object.clone()} when option {@code copies-per-call-site} is on,
     * else null: a call edge into it gives the call's result at the call
     * site, see {@link #inlinesClone}.
     */
    private final @Nullable JMethod perSiteClone;

    /**
     * What {@link #perSiteClone} refuses (option
     * {@code clone-checks-cloneable}), or null.
     */
    private @Nullable CloneChecks cloneChecks;

    /**
     * Whether option {@code reflective-array-merge} is on: an array load from
     * a merged array object ({@link MergedArrayObjs}) is then filtered by the
     * type of the loaded variable, see {@link #processArrayLoad}.
     */
    private final boolean mergedArrays;

    /**
     * The operands of casts of this solve, or null without the option.
     */
    private @Nullable CastOperandFilter castOperandFilter;

    /**
     * Whether the option {@code gson-read-closure} is on.
     */
    private final boolean gsonReadClosureOn;

    /**
     * The client and authlib jars of option {@code gson-entry-jars}, or null
     * when {@code gson-read-closure} is off.
     */
    private final @Nullable Set<Path> gsonEntryJars;

    /**
     * The gson pin check (SD1), taken when the solver is made, before the
     * plugins are set up (their setup may build the IR of gson classes,
     * which releases the class files), or null when
     * {@code gson-read-closure} and {@code gson-bound-fields-instance-only}
     * are off.
     */
    private final GsonReadClosure.@Nullable PinCheck gsonPins;

    /**
     * The gson read closure of this solve, or null without the option.
     */
    private @Nullable GsonReadClosure gsonReadClosure;

    /**
     * Whether the option {@code gson-bound-fields-instance-only} is on.
     */
    private final boolean gsonBoundFieldsOn;

    /**
     * The rule of option {@code gson-bound-fields-instance-only} of this
     * solve, or null when the option is off or stood down.
     */
    private @Nullable GsonBoundFields gsonBoundFields;

    /**
     * Whether the option {@code gson-read-targets-kept} is on.
     */
    private final boolean gsonReadTargetsOn;

    /**
     * The rule of option {@code gson-read-targets-kept} of this solve, or
     * null when the option is off or stood down.
     */
    private @Nullable GsonReadTargets gsonReadTargets;

    /**
     * Whether the option {@code gson-write-accessor-record} is on.
     */
    private final boolean gsonWriteAccessorsOn;

    /**
     * The rule of option {@code gson-write-accessor-record} of this solve,
     * or null when the option is off or stood down.
     */
    private @Nullable GsonWriteAccessors gsonWriteAccessors;

    /**
     * The rule of option {@code guava-invokable-no-reflective}, checked when
     * the solver is made (it reads class files), or null when the option is
     * off or stood down.
     */
    private final @Nullable GuavaInvokableDoor guavaInvokableDoor;

    /**
     * Whether the option {@code gson-reflect-guards} is on.
     */
    private final boolean gsonReflectGuardsOn;

    /**
     * The guards of option {@code gson-reflect-guards} of this solve, or
     * null when the option is off or every guard stood down.
     */
    private @Nullable GsonReflectGuards gsonReflectGuards;

    /**
     * Whether the option {@code gson-reflect-guards-2} is on.
     */
    private final boolean gsonReflectGuards2On;

    /**
     * The guards of option {@code gson-reflect-guards-2} of this solve, or
     * null when the option is off or every guard stood down.
     */
    private @Nullable GsonReflectGuards2 gsonReflectGuards2;

    /**
     * Whether the option {@code guard-equalsbuilder-recursive} is on.
     */
    private final boolean equalsBuilderRecursiveOn;

    /**
     * The call of option {@code guard-equalsbuilder-recursive} that never
     * runs (no call edge is made for it), or null when the option is off or
     * stood down.
     */
    private @Nullable Invoke equalsBuilderRecursiveCall;

    /**
     * The return gate of option {@code reflection-getters-model-return}
     * ({@link ReturnGate}), set by its plugin before the solve; null when
     * the option is off.
     */
    private @Nullable ReturnGate returnGate;

    /**
     * The per-call-site argument filters of this solve, or null if no
     * option registers one.
     */
    private @Nullable ArgumentFilters argumentFilters;

    /**
     * The filters of option {@code reflection-tested-copies}, or null.
     */
    private final @Nullable TestedMethodCopies testedCopies;

    /**
     * The filters of option {@code class-checker-arguments}, or null.
     */
    private final @Nullable CheckedClassArguments checkedClasses;

    /**
     * The filters of option {@code class-tests}, or null.
     */
    private final @Nullable TestedClasses classTests;

    private final @Nullable MergedArrayClasses mergedArrayClasses;

    /**
     * The filters of option reflection-tested-arguments, or null.
     */
    private final @Nullable TestedMethodArguments testedArguments;

    /**
     * Whether the option {@code service-loader-caller-uses} is on.
     */
    private final boolean serviceUsesOn;

    /**
     * The services the modules of the JDK can load, or null without the
     * option or when it stands down.
     */
    private @Nullable ServiceUses serviceUses;

    /** The edges with a filter of {@link #serviceUses}. */
    private final List<PointerFlowEdge> serviceUsesEdges = new ArrayList<>();

    /**
     * The worker threads of the current solve ({@link #getSolverPool()}).
     */
    private @Nullable SolverPool solverPool;

    private PointerFlowGraph pointerFlowGraph;

    /**
     * The options {@code pfg-transfer-union} and
     * {@code pfg-transfer-union-verify}.
     */
    private final boolean transferUnion;

    private final boolean verifyTransferUnion;

    /**
     * The checks of the last solve, null unless {@link #verifyTransferUnion}.
     */
    private @Nullable TransferUnionVerifier unionVerifier;

    /**
     * The cycle groups (option {@code pfg-cycle-collapse}), or null without
     * the option.
     */
    private final @Nullable CycleCollapse collapse;

    private static final String KEEP_BOUNDARIES = "pfg-cycle-collapse-keep-boundaries";

    private static final String PACE = "pfg-cycle-collapse-pace";

    private static final String COLLAPSE_STATS = "pfg-cycle-collapse-stats";

    private Set<JMethod> reachableMethods;

    /**
     * Set of classes that have been initialized.
     */
    private Set<JClass> initializedClasses;

    /**
     * Whether the initialization of a class also initializes its
     * superinterfaces that declare a non-abstract, non-static method
     * (option {@code initialize-default-superinterfaces}).
     */
    private final boolean initializeDefaultSuperinterfaces;

    /**
     * The interfaces {@link #initializeImplementedInterface} has walked. Apart
     * from {@link #initializedClasses}: an interface initialized by itself
     * leaves its superinterfaces uninitialized.
     */
    private Set<JClass> implementedInterfaces;

    /**
     * Set of methods to be intercepted and ignored.
     */
    private Set<JMethod> ignoredMethods;

    private StmtProcessor stmtProcessor;

    private PointerAnalysisResult result;

    /**
     * Not refused: {@code lambda-creation-contexts}. Its object guard
     * ({@link #setObjectGuard}) sees only the objects that are added one by
     * one ({@link #addPointsTo(Pointer, CSObj)}: allocations and plugin adds),
     * never what an edge passes, and the filter rewrites only edges; so the
     * guard is offered the same objects with and without the filter, and the
     * option reads no operand.
     *
     * @throws ConfigException if an option is on with which others than the
     *                         solver's rules may read the operand of a cast
     */
    private void refuseReadersOfCastOperands() {
        String with = null;
        if (World.get().getOptions().isAndroidMode()) {
            with = "the Android mode";
        } else if (options.getString("advanced") != null) {
            with = "advanced";
        } else if (options.getString("taint-config") != null
                || !((List<?>) options.get("taint-config-providers")).isEmpty()) {
            with = "taint analysis";
        } else if (options.getBoolean("spring")) {
            with = "spring";
        } else if ("solar".equals(options.getString("reflection-inference"))) {
            with = "reflection-inference: solar";
        }
        if (with != null) {
            throw new ConfigException("cast-operand-filter is refused with " + with);
        }
    }

    /**
     * @return {@code Object.clone()} with option {@code copies-per-call-site},
     * else null
     */
    @Nullable JMethod getPerSiteClone() {
        return perSiteClone;
    }

    void setCloneChecks(CloneChecks cloneChecks) {
        this.cloneChecks = cloneChecks;
    }

    /**
     * @return {@code Object.clone()}, which option {@code copies-per-call-site}
     * reads at each call site
     * @throws ConfigException with an analysis that reads the return of a
     *                         callee (as for {@code getter-inlining}), or when
     *                         the class path has no {@code Object.clone()}
     */
    private JMethod perSiteClone() {
        String advanced = options.getString("advanced");
        String with = null;
        if (World.get().getOptions().isAndroidMode()) {
            with = "the Android mode";
        } else if (advanced != null && !advanced.equals("collection")) {
            with = "advanced: " + advanced;
        } else if (options.getString("taint-config") != null
                || !((List<?>) options.get("taint-config-providers")).isEmpty()) {
            with = "taint analysis";
        } else if (options.getBoolean("spring")) {
            with = "spring";
        }
        if (with != null) {
            throw new ConfigException(COPIES_PER_CALL_SITE + " is refused with " + with);
        }
        JMethod clone = hierarchy.getJREMethod(OBJECT_CLONE);
        if (clone == null) {
            throw new ConfigException(COPIES_PER_CALL_SITE + ": no " + OBJECT_CLONE);
        }
        return clone;
    }

    /**
     * Refuses option {@code getter-inlining} where a part of the analysis
     * reads a getter's flows out of its return variable or writes its
     * {@code this} variable in a context the selector does not give: the
     * pre-analyses of Zipper, Scaler and Mahjong (they read the return flows
     * of the callees), the Android models, taint analysis (sanitizers and
     * transfers at the getter's variables), Spring (its bean calls), and
     * option {@code trivial-getters} (another form of the same calls).
     */
    private void refuseGetterInlining() {
        String advanced = options.getString("advanced");
        String with = null;
        if (trivialGetters) {
            with = "trivial-getters";
        } else if (World.get().getOptions().isAndroidMode()) {
            with = "the Android mode";
        } else if (advanced != null && !advanced.equals("collection")) {
            with = "advanced: " + advanced;
        } else if (options.getString("taint-config") != null
                || !((List<?>) options.get("taint-config-providers")).isEmpty()) {
            with = "taint analysis";
        } else if (options.getBoolean("spring")) {
            with = "spring";
        }
        if (with != null) {
            throw new ConfigException("getter-inlining is refused with " + with);
        }
    }

    /**
     * The cycle groups of the option {@code pfg-cycle-collapse}, after the
     * options it needs: shared sets (a group shares one set object), the
     * union of offered transfers (the first-wins dedup depends on the order,
     * which groups change), no taint analysis (its sanitizer filters, edge
     * removal and unshared sets) and no first-N member split of
     * {@code reflection-members-lazy} (order-dependent too). Every object
     * must have a reference type, so that the filter of {@code Object}
     * passes all of them.
     *
     * @throws ConfigException if an option it needs is off or one it refuses
     *                         is on
     */
    private CycleCollapse makeCycleCollapse() {
        if (interner == null) {
            throw new ConfigException("pfg-cycle-collapse needs share-points-to-sets");
        }
        if (!transferUnion) {
            throw new ConfigException("pfg-cycle-collapse needs pfg-transfer-union");
        }
        if (options.getString("taint-config") != null
                || !((List<?>) options.get("taint-config-providers")).isEmpty()) {
            throw new ConfigException("pfg-cycle-collapse is refused with taint analysis");
        }
        if (options.getInt("reflection-members-lazy") > 0) {
            throw new ConfigException("pfg-cycle-collapse is refused with"
                    + " reflection-members-lazy N > 0 (its first N classes depend on the order)");
        }
        if (!(csManager instanceof MapBasedCSManager manager)) {
            throw new ConfigException("pfg-cycle-collapse needs the MapBasedCSManager,"
                    + " given " + csManager.getClass().getName());
        }
        manager.requireReferenceTypes();
        if (timeLimit != UNLIMITED) {
            logger.warn("pfg-cycle-collapse: the result is the same only at the fixed point;"
                    + " a solve stopped by the time limit may differ");
        }
        int freeSteps = options.getInt(PACE);
        if (freeSteps < 0) {
            throw new ConfigException(PACE + " must not be negative: " + freeSteps);
        }
        return new CycleCollapse(typeSystem.objectType(), new CycleCollapse.Settings(
                options.getBoolean(KEEP_BOUNDARIES), freeSteps,
                options.getBoolean(COLLAPSE_STATS)));
    }

    /**
     * @throws ConfigException if an option of the cycle detection is on
     *                         without {@code pfg-cycle-collapse}
     */
    private @Nullable CycleCollapse refuseCollapseOptions() {
        if (options.getBoolean(KEEP_BOUNDARIES) || options.getInt(PACE) != 0
                || options.getBoolean(COLLAPSE_STATS)) {
            throw new ConfigException(KEEP_BOUNDARIES + ", " + PACE + " and "
                    + COLLAPSE_STATS + " need pfg-cycle-collapse");
        }
        return null;
    }

    /**
     * Logs the counters of the cycle detection (option
     * {@code pfg-cycle-collapse-stats}), nothing without them.
     */
    private void logCollapseStats() {
        String line = collapse != null ? collapse.statsLine() : null;
        if (line != null) {
            logger.info("Cycle detection: {}", line);
        }
    }

    @SuppressWarnings("unchecked")
    public DefaultSolver(AnalysisOptions options, HeapModel heapModel,
                         ContextSelector contextSelector, CSManager csManager) {
        this.options = options;
        this.heapModel = heapModel;
        this.contextSelector = contextSelector;
        this.csManager = csManager;
        hierarchy = World.get().getClassHierarchy();
        dispatchFastPath = options.getBoolean("perf-dispatch-fastpath");
        receiverRunsWanted = options.getBoolean("perf-receiver-runs");
        emptyFinalizersUnregistered = options.getBoolean(EMPTY_FINALIZERS);
        typeSystem = World.get().getTypeSystem();
        ptsFactory = new PointsToSetFactory(csManager.getObjectIndexer());
        incrementalFilteredSets = options.getBoolean("array-store-incremental-filter");
        SharedFilterResults sharedResults = null;
        if (options.getBoolean("share-filtered-sets")) {
            if (!options.getBoolean("share-points-to-sets")) {
                throw new ConfigException("share-filtered-sets needs share-points-to-sets");
            }
            sharedResults = new SharedFilterResults();
        }
        filteredSets = incrementalFilteredSets
                ? new FilteredSetCache(FilteredSetCache.MAX_KEPT_OBJECTS, ptsFactory::make,
                        csManager.getObjectIndexer(), sharedResults)
                : new FilteredSetCache(FilteredSetCache.MAX_KEPT_OBJECTS, sharedResults);
        int coldWindow = options.getInt("pack-cold-sets");
        if (coldWindow < 0) {
            throw new IllegalArgumentException(
                    "pack-cold-sets must not be negative: " + coldWindow);
        }
        coldDeltaWindow = options.getInt("pack-cold-deltas");
        if (coldDeltaWindow < 0) {
            throw new IllegalArgumentException(
                    "pack-cold-deltas must not be negative: " + coldDeltaWindow);
        }
        interner = options.getBoolean("share-points-to-sets")
                ? new PointsToSetInterner(ptsFactory, coldWindow > 0) : null;
        counting = countersEnabled(options);
        mergeOrigins = counting ? new MergeOrigins(MERGE_ORIGIN_NAMES) : null;
        if (counting && interner != null) {
            interner.enableFormCounters();
        }
        if (interner != null && coldWindow > 0) {
            coldSoleSets = new ColdSetQueue(coldWindow);
            packColdSole = interner::packSoleHeld;
        } else {
            coldSoleSets = null;
            packColdSole = null;
        }
        propTypes = new PropagateTypes(
                (List<String>) options.get("propagate-types"),
                typeSystem);
        onlyApp = options.getBoolean("only-app");
        initializeDefaultSuperinterfaces =
                options.getBoolean("initialize-default-superinterfaces");
        trivialGetters = options.getBoolean("trivial-getters");
        String passthrough = String.valueOf(options.get("identity-call-passthrough"));
        switch (passthrough) {
            case "none" -> {
                passExactCalls = false;
                passVirtualCalls = false;
                passLambdaCalls = false;
            }
            case "exact" -> {
                passExactCalls = true;
                passVirtualCalls = false;
                passLambdaCalls = false;
            }
            case "regular" -> {
                passExactCalls = true;
                passVirtualCalls = true;
                passLambdaCalls = false;
            }
            case "lambda" -> {
                passExactCalls = true;
                passVirtualCalls = true;
                passLambdaCalls = true;
            }
            default -> throw new ConfigException(
                    "identity-call-passthrough must be none, exact, regular or lambda, given: "
                            + passthrough);
        }
        passReceivers = options.getBoolean("identity-call-receiver");
        if (passReceivers && !passVirtualCalls) {
            throw new ConfigException("identity-call-receiver needs"
                    + " identity-call-passthrough regular or lambda");
        }
        passOrNull = options.getBoolean("identity-call-or-null");
        if (passOrNull && !passExactCalls) {
            throw new ConfigException("identity-call-or-null needs"
                    + " identity-call-passthrough exact, regular or lambda");
        }
        // read as an object: YAML turns an unquoted on/off into a boolean
        callBatching = CallBatching.of(String.valueOf(options.get("call-batching")));
        receiverSplits = options.getBoolean("perf-receiver-splits") ? receiverSplits() : null;
        callHubs = options.getBoolean("call-hubs");
        if (callHubs && callBatching == CallBatching.OFF) {
            throw new ConfigException("call-hubs needs call-batching batched or verify");
        }
        if (callHubs && !"none".equals(options.getString("call-block-probe"))) {
            // the probe counts the polled call edges one by one
            throw new ConfigException("call-hubs is refused with call-block-probe");
        }
        if (trivialGetters && World.get().getOptions().isAndroidMode()) {
            // the Android models read loads in a callee's body against its
            // own this variable (OtherMiscModel), which a getter taken as a
            // load leaves empty
            throw new ConfigException("trivial-getters is refused in Android mode");
        }
        String advanced = options.getString("advanced");
        if (trivialGetters && advanced != null && !advanced.equals("collection")) {
            // the pre-analyses of Zipper, Scaler and Mahjong read the methods
            // invoked on a type and their flows from the callees' this
            // variables, which a getter taken as a load leaves empty
            throw new ConfigException("trivial-getters is refused with advanced: " + advanced);
        }
        if (trivialGetters && (options.getString("taint-config") != null
                || !((List<?>) options.get("taint-config-providers")).isEmpty())) {
            // a taint sanitizer of a getter's base filters its this variable,
            // which the load at the call site does not pass through
            throw new ConfigException("trivial-getters is refused with taint analysis");
        }
        // read as an object: YAML turns an unquoted true/false into a boolean
        getterInlining = GetterInlining.of(String.valueOf(options.get("getter-inlining")));
        if (getterInlining != GetterInlining.OFF) {
            refuseGetterInlining();
        }
        filterCastOperands = options.getBoolean("cast-operand-filter");
        if (filterCastOperands) {
            refuseReadersOfCastOperands();
        }
        selfStores = options.getBoolean("array-self-stores") ? new ArraySelfStores() : null;
        sortOwnElements = options.getBoolean(SortOwnElements.OPTION) ? SortOwnElements.of(hierarchy) : null;
        perSiteClone = options.getBoolean(COPIES_PER_CALL_SITE) ? perSiteClone() : null;
        mergedArrays = options.getInt("reflective-array-merge") >= 0;
        transferUnion = options.getBoolean("pfg-transfer-union");
        verifyTransferUnion = options.getBoolean("pfg-transfer-union-verify");
        if (verifyTransferUnion && !transferUnion) {
            throw new ConfigException("pfg-transfer-union-verify needs pfg-transfer-union");
        }
        if (passLambdaCalls && !transferUnion) {
            // two identities at one call pass the same argument to the same
            // result, each under its own parameter's type: without the
            // union the first filter wins and the other's objects are lost
            throw new ConfigException("identity-call-passthrough lambda needs pfg-transfer-union");
        }
        gsonReadClosureOn = options.getBoolean("gson-read-closure");
        if (gsonReadClosureOn && !transferUnion) {
            // without it the first transfer between two pointers wins: an
            // unfiltered flow into the parameter of S1 after the filtered
            // one would be dropped
            throw new ConfigException("gson-read-closure needs pfg-transfer-union");
        }
        if (options.getBoolean(TestedMethodCopies.OPTION)) {
            if (!transferUnion || !options.getBoolean("reflection-tested-methods")) {
                throw new ConfigException(TestedMethodCopies.OPTION
                        + " needs pfg-transfer-union and reflection-tested-methods");
            }
            testedCopies = new TestedMethodCopies(ptsFactory);
        } else {
            testedCopies = null;
        }
        if (options.getBoolean(TestedMethodArguments.OPTION)) {
            if (!transferUnion || !options.getBoolean("reflection-tested-methods")) {
                throw new ConfigException(TestedMethodArguments.OPTION
                        + " needs pfg-transfer-union and reflection-tested-methods");
            }
            testedArguments = new TestedMethodArguments(ptsFactory);
        } else {
            testedArguments = null;
        }
        if (options.getBoolean(CheckedClassArguments.OPTION)) {
            if (!transferUnion) {
                // as for gson-read-closure: the first transfer would win
                throw new ConfigException(CheckedClassArguments.OPTION + " needs pfg-transfer-union");
            }
            if (options.getString("taint-config") != null
                    || !((List<?>) options.get("taint-config-providers")).isEmpty()) {
                throw new ConfigException(CheckedClassArguments.OPTION + " does not work with taint analysis");
            }
            checkedClasses = new CheckedClassArguments(ptsFactory, typeSystem,
                    literal -> csManager.getCSObj(contextSelector.getEmptyContext(),
                            heapModel.getConstantObj(literal)));
        } else {
            checkedClasses = null;
        }
        if (options.getBoolean(MergedArrayClasses.OPTION)) {
            if (options.getInt("reflective-array-merge") < 0 || !options.getBoolean("reflection-get-class-uses")) {
                throw new ConfigException(MergedArrayClasses.OPTION
                        + " needs reflective-array-merge and reflection-get-class-uses");
            }
            mergedArrayClasses = new MergedArrayClasses(heapModel, typeSystem.getClassType(ClassNames.CLASS));
        } else {
            mergedArrayClasses = null;
        }
        if (options.getBoolean(TestedClasses.OPTION)) {
            if (!transferUnion) {
                // as for gson-read-closure: the first transfer would win
                throw new ConfigException(TestedClasses.OPTION + " needs pfg-transfer-union");
            }
            classTests = new TestedClasses(ptsFactory,
                    obj -> csManager.getCSObj(contextSelector.getEmptyContext(), obj), heapModel,
                    options.getBoolean(TestedClasses.KINDS_OPTION));
        } else if (options.getBoolean(TestedClasses.KINDS_OPTION)) {
            throw new ConfigException(TestedClasses.KINDS_OPTION + " needs " + TestedClasses.OPTION);
        } else {
            classTests = null;
        }
        serviceUsesOn = options.getBoolean(ServiceUses.OPTION);
        if (serviceUsesOn && !transferUnion) {
            // as for gson-read-closure: the first transfer would win
            throw new ConfigException(ServiceUses.OPTION + " needs pfg-transfer-union");
        }
        gsonEntryJars = gsonReadClosureOn
                ? GsonReadClosure.parseEntryJars(options.getString("gson-entry-jars")) : null;
        gsonBoundFieldsOn = options.getBoolean(GsonBoundFields.OPTION);
        gsonReadTargetsOn = options.getBoolean(GsonReadTargets.OPTION);
        gsonReflectGuardsOn = options.getBoolean(GsonReflectGuards.OPTION);
        gsonReflectGuards2On = options.getBoolean(GsonReflectGuards2.OPTION);
        equalsBuilderRecursiveOn = options.getBoolean(EqualsBuilderRecursiveGuard.OPTION);
        gsonWriteAccessorsOn = options.getBoolean(GsonWriteAccessors.OPTION);
        gsonPins = gsonReadClosureOn || gsonBoundFieldsOn || gsonReadTargetsOn || gsonReflectGuardsOn
                || gsonReflectGuards2On || gsonWriteAccessorsOn
                ? GsonReadClosure.checkPins(hierarchy, LibraryData.of(options)) : null;
        guavaInvokableDoor = options.getBoolean(GuavaInvokableDoor.OPTION)
                ? GuavaInvokableDoor.build(hierarchy, LibraryData.of(options)) : null;
        timeLimit = options.getInt("time-limit");
        String snapshotDir = options.getString("probe-snapshot");
        probeSnapshotDir = snapshotDir == null ? null : Path.of(snapshotDir);
        probeSnapshotAtStop = options.getBoolean("probe-snapshot-at-stop");
        if (probeSnapshotAtStop && probeSnapshotDir == null) {
            throw new IllegalArgumentException(
                    "probe-snapshot-at-stop needs a probe-snapshot directory");
        }
        probeSnapshotAtEnd = options.getBoolean("probe-snapshot-at-end");
        if (probeSnapshotAtEnd && probeSnapshotDir == null) {
            throw new IllegalArgumentException(
                    "probe-snapshot-at-end needs a probe-snapshot directory");
        }
        boolean lazyOrigin = options.getBoolean(FieldWriterTable.LAZY_ORIGIN_OPTION);
        fieldWriters = probeSnapshotDir == null ? null : FieldWriterTable.of(
                options.getString(FieldWriterTable.OPTION), hierarchy, this::makePointsToSet,
                lazyOrigin);
        arrayWriters = probeSnapshotDir == null ? null : ArrayWriterTable.of(
                options.getString(ArrayWriterTable.OPTION), this::makePointsToSet, lazyOrigin);
        poolOrigins = probeSnapshotDir == null ? null : PoolOriginTable.of(
                options.getString(PoolOriginTable.OPTION), hierarchy, lazyOrigin);
        int escapeCap = options.getInt(EscapeEdgeTable.OPTION);
        if (escapeCap < 0) {
            throw new IllegalArgumentException(
                    EscapeEdgeTable.OPTION + " must be >= 0, given: " + escapeCap);
        }
        escapeEdgesCap = probeSnapshotDir == null ? 0 : escapeCap;
        memberDoors = probeSnapshotDir == null ? null
                : MemberDoorTable.of(options.getBoolean(MemberDoorTable.OPTION), typeSystem);
        int largest = options.getInt(LargestSiteTable.OPTION);
        if (largest < 0) {
            throw new IllegalArgumentException(
                    LargestSiteTable.OPTION + " must be >= 0, given: " + largest);
        }
        largestSites = probeSnapshotDir == null ? 0 : largest;
        collapse = options.getBoolean("pfg-cycle-collapse")
                ? makeCycleCollapse() : refuseCollapseOptions();
        int progressInterval = options.getInt("progress-interval");
        if (progressInterval < 0) {
            throw new IllegalArgumentException(
                    "progress-interval must be >= 0, given: " + progressInterval);
        }
        progressIntervalNanos = progressInterval * NANOS_PER_SECOND;
        progressCounters.setProgressCheck(this::checkProgressIfOn, progressCheckMask);
    }

    @Override
    public AnalysisOptions getOptions() {
        return options;
    }

    @Override
    public HeapModel getHeapModel() {
        return heapModel;
    }

    @Override
    public ContextSelector getContextSelector() {
        return contextSelector;
    }

    @Override
    public CSManager getCSManager() {
        return csManager;
    }

    @Override
    public ClassHierarchy getHierarchy() {
        return hierarchy;
    }

    @Override
    public TypeSystem getTypeSystem() {
        return typeSystem;
    }

    @Override
    public CSCallGraph getCallGraph() {
        return callGraph;
    }

    @Override
    public ProgressCounters getProgressCounters() {
        return progressCounters;
    }

    @Override
    public LeftOut getLeftOut() {
        return leftOut;
    }

    @Override
    public @Nullable CallBlockProbe getCallBlockProbe() {
        return blockProbe;
    }

    @Override
    public @Nullable GsonReadClosure getGsonReadClosure() {
        return gsonReadClosure;
    }

    @Override
    public @Nullable GsonReflectGuards getGsonReflectGuards() {
        return gsonReflectGuards;
    }

    @Override
    public @Nullable GsonReflectGuards2 getGsonReflectGuards2() {
        return gsonReflectGuards2;
    }

    @Override
    public @Nullable MergedArrayClasses getMergedArrayClasses() {
        return mergedArrayClasses;
    }

    @Override
    public @Nullable TestedClasses getTestedClasses() {
        return classTests;
    }

    @Override
    public @Nullable GsonBoundFields getGsonBoundFields() {
        return gsonBoundFields;
    }

    @Override
    public @Nullable GsonReadTargets getGsonReadTargets() {
        return gsonReadTargets;
    }

    @Override
    public @Nullable GsonWriteAccessors getGsonWriteAccessors() {
        return gsonWriteAccessors;
    }

    @Override
    public @Nullable GuavaInvokableDoor getGuavaInvokableDoor() {
        return guavaInvokableDoor;
    }

    @Override
    public void setReturnGate(ReturnGate gate) {
        returnGate = returnGate == null ? gate : ReturnGate.either(returnGate, gate);
    }

    @Override
    public boolean holdsReturn(CSCallSite site, JMethod callee) {
        return returnGate != null && returnGate.holds(site, callee);
    }

    /**
     * Connects the returns that {@link #processCallEdge} held back for the
     * edges {@code site} has now; the edges still on the work list connect
     * theirs when they are processed, as the gate holds no more.
     */
    @Override
    public void releaseReturns(CSCallSite site) {
        ReturnGate gate = Objects.requireNonNull(returnGate, "no return gate");
        Invoke invoke = site.getCallSite();
        if (gate.holds(site, Objects.requireNonNull(invoke.getMethodRef().resolveNullable(),
                "unresolved gated call"))) {
            throw new IllegalStateException("the return gate still holds " + site);
        }
        Var lhs = invoke.getResult();
        if (lhs == null || !propTypes.isAllowed(lhs)) {
            return;
        }
        if (pluginFlows != null) {
            // the returns of the call, not flows of the plugin that held them
            pluginFlows.withoutPlugin(() -> passReturns(site, lhs));
        } else {
            passReturns(site, lhs);
        }
    }

    private void passReturns(CSCallSite site, Var lhs) {
        Invoke invoke = site.getCallSite();
        atStmt(invoke, invoke.getContainer());
        CSVar csLHS = csManager.getCSVar(site.getContext(), lhs);
        for (Edge<CSCallSite, CSMethod> edge : List.copyOf(site.getEdges())) {
            JMethod callee = edge.getCallee().getMethod();
            if (edge.getKind() == CallKind.OTHER || isIgnored(callee)) {
                continue;
            }
            int passed = passExactCalls
                    ? passedParam(edge.getKind(), invoke, callee) : IdentityReturns.NONE;
            if (passed != IdentityReturns.NONE) {
                addPassedEdge(site.getContext(), invoke, passed, csLHS);
                continue;
            }
            for (Var ret : callee.getIR().getReturnVars()) {
                if (propTypes.isAllowed(ret)) {
                    addPFGEdge(csManager.getCSVar(edge.getCallee().getContext(), ret),
                            csLHS, FlowKind.RETURN);
                }
            }
        }
        atNoStmt();
    }

    /**
     * Option {@code gson-bound-fields-instance-only}: runs its checks
     * before any plugin starts (the pins were checked when the solver was
     * made).
     */
    private void initializeGsonBoundFields() {
        gsonBoundFields = gsonBoundFieldsOn && gsonPins != null
                ? GsonBoundFields.build(hierarchy, gsonPins) : null;
    }

    /**
     * Option {@code gson-read-closure}: computes the keep set (before any
     * plugin starts; the pins were checked when the solver was made) and
     * filters argument 0 of S1 unless the option stands down.
     */
    private void initializeGsonReadClosure() {
        gsonReadClosure = null;
        argumentFilters = null;
        if (gsonEntryJars == null || gsonPins == null) {
            return;
        }
        GsonReadClosure closure = GsonReadClosure.build(hierarchy, typeSystem, gsonEntryJars,
                gsonPins);
        gsonReadClosure = closure;
        Invoke unsafeSite = closure.unsafeSite();
        if (unsafeSite != null) {
            ArgumentFilters filters = new ArgumentFilters();
            filters.register(unsafeSite, 0, new KeepSetFilter(closure,
                    csManager.getObjectIndexer(), this::makePointsToSet));
            argumentFilters = filters;
        }
    }

    /**
     * Option {@code service-loader-caller-uses}: reads the modules of the JDK.
     */
    private void initializeServiceUses() {
        serviceUsesEdges.clear();
        serviceUses = serviceUsesOn
                ? ServiceUses.of(World.get().getOptions().getWorldBuilderClass(),
                JdkImage.isReadBy(World.get().getOptions()), hierarchy, typeSystem,
                literal -> csManager.getCSObj(contextSelector.getEmptyContext(),
                        heapModel.getConstantObj(literal)), this::makePointsToSet)
                : null;
    }

    /**
     * @return the pointer that gets every service added to a module at run
     * time (option {@code service-loader-caller-uses})
     */
    private MockPointer addedServiceUses() {
        return csManager.getMockPointer(ADDED_USES_DESC, ServiceUses.OPTION, objectType());
    }

    /**
     * Collects the last of {@code vars}, a service added to a module.
     */
    private void addServiceUse(CSMethod csMethod, List<Var> vars) {
        addRuleEdge(PluginFlows.Rule.SERVICE_USE,
                csManager.getCSVar(csMethod.getContext(), vars.get(vars.size() - 1)),
                addedServiceUses(), FlowKind.PARAMETER_PASSING);
    }

    @Override
    public void onReflectiveTarget(JMethod target, JClass caller) {
        if (serviceUses != null && serviceUses.mayAddUses(target, caller)) {
            openServiceUses(target);
        }
    }

    /**
     * Lets every class pass the filtered calls of {@link ServiceUses}, those
     * seen and those to come.
     */
    private void openServiceUses(Object cause) {
        if (serviceUses != null && serviceUses.open(cause)) {
            List.copyOf(serviceUsesEdges).forEach(edge -> byRule(PluginFlows.Rule.SERVICE_USE,
                    () -> addPFGEdge(new PointerFlowEdge(edge.kind(), edge.source(), edge.target()),
                            Identity.get())));
            serviceUsesEdges.clear();
        }
    }

    /**
     * @return the filters of the arguments of the call, or null if none has
     * one: those of {@link ArgumentFilters}, else those of
     * {@link CheckedClassArguments}; where they give an argument none, that
     * of {@link TestedClasses}; and for the arguments of type {@code Method}
     * those of {@link TestedMethodArguments}
     */
    private @Nullable Transfer @Nullable [] argumentFiltersOf(Invoke invoke) {
        Transfer[] filters = argumentFilters == null ? null : argumentFilters.of(invoke);
        filters = filters != null || checkedClasses == null ? filters : checkedClasses.of(invoke);
        filters = firstOf(filters, classTests == null ? null : classTests.of(invoke));
        return firstOf(filters, testedArguments == null ? null : testedArguments.of(invoke));
    }

    /**
     * @return the filters of {@code first}, and those of {@code second} for
     * the arguments that have none there
     */
    private static @Nullable Transfer @Nullable [] firstOf(@Nullable Transfer @Nullable [] first,
                                                           @Nullable Transfer @Nullable [] second) {
        if (first == null || second == null) {
            return first == null ? second : first;
        }
        Transfer[] both = first.clone();
        for (int i = 0; i < both.length; ++i) {
            if (both[i] == null) {
                both[i] = second[i];
            }
        }
        return both;
    }

    /**
     * Adds the edge of an argument into a parameter or an argument relay:
     * with the filter of {@link ServiceUses}, else that of
     * {@link ArgumentFilters}, else without one.
     */
    private void addArgumentEdge(Invoke invoke, int index, CSVar argVar, Pointer target,
                                 @Nullable Transfer filter) {
        Transfer services = serviceUses == null ? null : serviceUses.filterOf(invoke, index);
        if (services != null) {
            PointerFlowEdge edge = new PointerFlowEdge(FlowKind.PARAMETER_PASSING, argVar, target);
            serviceUsesEdges.add(edge);
            addPFGEdge(edge, services);
            addRuleEdge(PluginFlows.Rule.SERVICE_USE, addedServiceUses(), target,
                    FlowKind.PARAMETER_PASSING);
        } else if (filter == null) {
            addPFGEdge(argVar, target, FlowKind.PARAMETER_PASSING);
        } else {
            addPFGEdge(new PointerFlowEdge(FlowKind.PARAMETER_PASSING, argVar, target), filter);
        }
    }

    /**
     * @return the pool of the current or last solve: a new one per
     * {@link #solve()}, shut down when it ends; null before the first.
     */
    @Override
    public @Nullable SolverPool getSolverPool() {
        return solverPool;
    }

    /**
     * @return the work list entries processed by the last solve.
     */
    public long getIterations() {
        return iterations;
    }

    /**
     * @return the context-sensitive call edges the last solve added.
     */
    public long getNumberOfCSCallEdges() {
        return csCallEdges;
    }

    /**
     * @return the progress lines the last solve logged.
     */
    public long getProgressLines() {
        return progressLines;
    }

    /**
     * @return the cycle groups of option {@code pfg-cycle-collapse}, or null
     * without it; for tests, never logged
     */
    @Nullable CycleCollapse cycleCollapseForTesting() {
        return collapse;
    }

    /**
     * @return the number of pointers with a pending entry in the work list;
     * for tests, never logged
     */
    int pendingPointersForTesting() {
        return workList.pointerEntryCount();
    }

    /**
     * @return the stack walks of direct adds of the field writer, array
     * writer and pool origin tables in this solve; for tests, never logged
     */
    long directOriginWalksForTesting() {
        long walks = 0;
        if (fieldWriters != null) {
            walks += fieldWriters.directWalks();
        }
        if (arrayWriters != null) {
            walks += arrayWriters.directWalks();
        }
        if (poolOrigins != null) {
            walks += poolOrigins.directWalks();
        }
        return walks;
    }

    /**
     * Replaces the progress check for tests, whose programs are far smaller
     * than one check period: the clock is read when the work list
     * iteration count has none of the bits of {@code checkMask} set, and a
     * line is logged when {@code intervalNanos} (0 means off) has passed.
     */
    void setProgressCheckForTesting(long checkMask, long intervalNanos) {
        if (checkMask < 0 || intervalNanos < 0) {
            throw new IllegalArgumentException("checkMask and intervalNanos"
                    + " must be >= 0, given: " + checkMask + ", " + intervalNanos);
        }
        progressCheckMask = checkMask;
        progressIntervalNanos = intervalNanos;
        progressCounters.setProgressCheck(this::checkProgressIfOn, checkMask);
    }

    @Override
    public PointsToSet getPointsToSetOf(Pointer pointer) {
        PointsToSet pts = pointer.getPointsToSet();
        if (pts == null) {
            pts = interner != null ? interner.holdEmpty() : ptsFactory.make();
            pointer.setPointsToSet(pts);
        }
        return pts;
    }

    /**
     * {@inheritDoc}
     * <p>
     * The caller may remove objects from the returned set in place, which
     * keeps its identity and may keep its size and storage: the kept type
     * filter results of {@link #filteredSets} are dropped.
     */
    @Override
    public PointsToSet unsharePointsToSetOf(Pointer pointer) {
        if (collapse != null) {
            // a set changed in place is not monotone, which the groups need
            throw new IllegalStateException("unsharePointsToSetOf is refused with"
                    + " pfg-cycle-collapse: " + pointer);
        }
        filteredSets.clear();
        PointsToSet pts = getPointsToSetOf(pointer);
        return interner != null ? interner.unshare(pointer) : pts;
    }

    @Override
    public PointsToSet makePointsToSet() {
        return ptsFactory.make();
    }

    @Override
    public void setPlugin(Plugin plugin) {
        this.plugin = plugin;
    }

    @Override
    public @Nullable PluginFlows getPluginFlows() {
        return pluginFlows;
    }

    // ---------- solver logic starts ----------

    /**
     * Runs pointer analysis algorithm.
     */
    @Override
    public void solve() {
        // before initialize, so that a failed start ends its pool too
        SolverPool pool = new SolverPool();
        solverPool = pool;
        try {
            setHierarchyFastPath(dispatchFastPath);
            initialize();
            analyze();
        } finally {
            pool.shutdown();
            // the world hierarchy outlives the solve; analyses after it may dispatch from several threads
            setHierarchyFastPath(false);
        }
    }

    private void setHierarchyFastPath(boolean on) {
        if (hierarchy instanceof ClassHierarchyImpl impl) {
            impl.setDispatchFastPath(on);
        }
    }

    @Override
    public boolean isStoppedByTimeLimit() {
        return stoppedByTimeLimit;
    }

    /**
     * Initializes pointer analysis.
     */
    private void initialize() {
        MapBasedCSManager.setTagCodeBits(options.getBoolean("tag-code-bits"));
        MapBasedCSManager.setArrayIndexEdgeFingerprints(
                options.getBoolean("array-index-edge-fingerprints"));
        MapBasedCSManager.setOtherEdgeTags(options.getBoolean("pfg-other-edge-tags"));
        MapBasedCSManager.setSharedArrayEdges(options.getBoolean("pfg-shared-array-edges"));
        callGraph = new CSCallGraph(csManager,
                options.getBoolean("call-edge-chunks") ? new EdgeChunks() : null,
                options.getBoolean("call-site-pages") ? new CallSitePages() : null);
        castOperandFilter = filterCastOperands ? new CastOperandFilter(this::typeFilterOf) : null;
        initializeGsonReadClosure();
        initializeServiceUses();
        initializeGsonBoundFields();
        gsonReadTargets = gsonReadTargetsOn && gsonPins != null
                ? GsonReadTargets.build(hierarchy, typeSystem, gsonPins, gsonReadClosure) : null;
        gsonWriteAccessors = gsonWriteAccessorsOn && gsonPins != null
                ? GsonWriteAccessors.build(hierarchy, gsonPins) : null;
        gsonReflectGuards = gsonReflectGuardsOn && gsonPins != null
                ? GsonReflectGuards.build(hierarchy, gsonPins) : null;
        gsonReflectGuards2 = gsonReflectGuards2On && gsonPins != null
                ? GsonReflectGuards2.build(hierarchy, gsonPins) : null;
        equalsBuilderRecursiveCall = equalsBuilderRecursiveOn
                ? EqualsBuilderRecursiveGuard.build(hierarchy) : null;
        unionVerifier = verifyTransferUnion ? new TransferUnionVerifier() : null;
        pointerFlowGraph = new PointerFlowGraph(csManager, transferUnion, unionVerifier);
        workList = newWorkList();
        solverStateReleased = false;
        reachableMethods = Sets.newSet();
        initializedClasses = Sets.newSet();
        implementedInterfaces = Sets.newSet();
        ignoredMethods = Sets.newSet();
        stmtProcessor = new StmtProcessor();
        isTimeout = false;
        snapshotCutBeforePhaseEnd = false;
        if (fieldWriters != null) {
            fieldWriters.reset();
        }
        if (arrayWriters != null) {
            arrayWriters.reset();
        }
        if (poolOrigins != null) {
            poolOrigins.reset();
        }
        if (pluginFlows != null) {
            pluginFlows.close();
        }
        boolean flowsOnDisk = options.getBoolean(PluginFlows.ON_DISK_OPTION);
        if (flowsOnDisk && !options.getBoolean(PluginFlows.OPTION)) {
            throw new ConfigException(PluginFlows.ON_DISK_OPTION + " needs " + PluginFlows.OPTION);
        }
        pluginFlows = options.getBoolean(PluginFlows.OPTION)
                ? new PluginFlows(plugin, ptsFactory,
                        interner != null ? new PointsToSetInterner(ptsFactory) : null,
                        () -> Stream.concat(csManager.pointers(), csManager.mockPointers()),
                        flowsOnDisk ? World.get().getOptions().getOutputDir().toPath() : null)
                : null;
        if (memberDoors != null) {
            memberDoors.reset();
        }
        iterations = 0;
        csCallEdges = 0;
        progressLines = 0;
        progressCounters.reset();
        addOrigin = ORIGIN_OTHER;
        Arrays.fill(addsByOrigin, 0);
        fanOutSizes.clear();
        diffSizes.clear();
        solveStartNanos = System.nanoTime();
        lastProgressNanos = solveStartNanos;
        if (fanOutTimes != null) {
            fanOutTimes.reset(solveStartNanos);
        }
        liveCensusClock = LiveCensusClock.of(options.getInt("census-interval"), solveStartNanos);
        blockProbe = CallBlockProbe.of(options.getString("call-block-probe"),
                csManager.getObjectIndexer());
        receiverRuns = receiverRunsWanted && callBatching != CallBatching.OFF
                && blockProbe == null && fieldWriters == null && arrayWriters == null
                && poolOrigins == null && memberDoors == null
                ? new ReceiverRuns(ptsFactory, this::addReceivers) : null;
        hubTable = new CallHubTable();
        hubsCreated = 0;
        hubJoins = 0;
        hubTargets = 0;
        hubEdges = 0;
        hubDirectLinks = 0;
        plainOffers = 0;
        receiverFreeOffers = 0;
        dispatches = 0;
        firstOffers = 0;
        liveCensuses = 0;
        liveCensusNanos = 0;
        lastLiveCensus = null;
        lastLiveOwners = null;
        if (timeLimit != UNLIMITED) {
            timeLimiter = new TimeLimiter(timeLimit);
            timeLimiter.countDown();
        }
        // a compile-time constant: PollOrder is loaded only if it is set
        if (System.getProperty(PollOrder.HASHES_PROPERTY) != null) {
            PollOrder.drawHashes();
        }
        plugin.onStart();
    }

    /**
     * @return the counters of the verify mode of the transfer union in the
     * last solve, or an empty string if it is off.
     */
    public String transferUnionLine() {
        return unionVerifier == null ? "" : unionVerifier.line();
    }

    private WorkList newWorkList() {
        WorkList list = new WorkList(ptsFactory, options.getBoolean("pack-pending-deltas"),
                counting, coldDeltaWindow, true, options.getBoolean("word-merges"),
                options.getBoolean("pending-merge-memo"));
        pollPriority = PollPriority.of(
                WorkListOrder.of(String.valueOf(options.get("worklist-order"))),
                new PollPriority.PointerSource() {
                    @Override
                    public int count() {
                        return csManager.getNumberOfPointers();
                    }

                    @Override
                    public @Nullable Pointer[] byIndex() {
                        return pointersByIndex();
                    }
                });
        if (pollPriority != null) {
            list.orderPolls(pollPriority);
        }
        return list;
    }

    /**
     * @return every pointer, mock pointers included, by index; null where an
     * index has none
     */
    private @Nullable Pointer[] pointersByIndex() {
        int max = Stream.concat(csManager.pointers(), csManager.mockPointers())
                .mapToInt(Pointer::getIndex).max().orElse(-1);
        @Nullable Pointer[] byIndex = new Pointer[max + 1];
        Stream.concat(csManager.pointers(), csManager.mockPointers())
                .forEach(p -> byIndex[p.getIndex()] = p);
        return byIndex;
    }

    private class TimeLimiter {

        private static final long MILLIS_FACTOR = 1000;

        private final Thread thread;

        /**
         * @param seconds the time limit.
         */
        private TimeLimiter(long seconds) {
            thread = new Thread(() -> {
                try {
                    Thread.sleep(seconds * MILLIS_FACTOR);
                } catch (InterruptedException ignored) {
                }
                isTimeout = true;
            });
        }

        /**
         * Starts count down.
         */
        private void countDown() {
            thread.start();
        }

        /**
         * Stops count down.
         */
        private void stop() {
            thread.interrupt();
        }
    }

    /**
     * Packs the sets that left the cold windows (options
     * {@code pack-cold-sets} and {@code pack-cold-deltas}). Runs only
     * between two polls: there no
     * caller iterates a points-to set or a pending delta, and no fan-out
     * is open.
     */
    private void packColdSets() {
        if (coldSoleSets != null && packColdSole != null) {
            coldSoleSets.drain(packColdSole);
        }
        workList.packColdDeltas();
    }

    /**
     * Processes work list entries until the work list is empty.
     */
    private void analyze() {
        while (!workList.isEmpty() && !isTimeout) {
            // phase starts
            while (!workList.isEmpty() && !isTimeout) {
                if ((++iterations & progressCheckMask) == 0) {
                    if (progressIntervalNanos != 0) {
                        checkProgress(iterations - 1);
                    }
                    if (liveCensusClock.isOn()) {
                        checkLiveCensus();
                    }
                }
                packColdSets();
                CycleCollapse groups = collapse;
                if (groups != null) {
                    groups.detect();
                }
                if (workList.hasCallEdge()) {
                    Object entry = workList.pollCallEdge();
                    long edgesBefore = csCallEdges;
                    processCallEntry(entry);
                    if (mergeOrigins != null) {
                        mergeOrigins.polled(entry, csCallEdges == edgesBefore);
                    }
                } else {
                    Pointer p = workList.pollPointer();
                    PointsToSet pts = workList.takePolledDelta();
                    if (fieldWriters != null) {
                        fieldWriters.polled(p);
                    }
                    if (arrayWriters != null) {
                        arrayWriters.polled(p);
                    }
                    int polledSize = counting ? pts.size() : 0;
                    int group = groups != null ? groups.groupOf(p) : 0;
                    if (groups != null && group != 0) {
                        propagateGroup(groups, groups.group(group), pts, polledSize);
                    } else {
                        PointsToSet diff = propagate(p, pts);
                        if (counting) {
                            workList.recordPropagation(polledSize, diff.size());
                        }
                        if (!diff.isEmpty() && p instanceof CSVar v) {
                            processVarRules(v, diff);
                        }
                    }
                }
            }
            if (!isTimeout) {
                plugin.onWorkListEmpty();
                if (!workList.isEmpty()) {
                    continue; // the phase goes on
                }
            }
            // work left here means the time limit ended the main loop: the
            // phase end below runs after the stop, and the outer loop exits
            if (probeSnapshotAtStop && probeSnapshotDir != null && !workList.isEmpty()) {
                writeProbeSnapshot(probeSnapshotDir, CUT_BEFORE_PHASE_END);
                snapshotCutBeforePhaseEnd = true;
            }
            plugin.onPhaseFinish();
        }
        stoppedByTimeLimit = !workList.isEmpty() && isTimeout;
        workList.dropContainments();
        workList.dropPairs();
        if (stoppedByTimeLimit && probeSnapshotDir != null && !snapshotCutBeforePhaseEnd) {
            writeProbeSnapshot(probeSnapshotDir);
        } else if (!stoppedByTimeLimit && probeSnapshotAtEnd && probeSnapshotDir != null) {
            writeProbeSnapshot(probeSnapshotDir, CUT_FIXED_POINT);
        }
        logger.info("Work list: {}", workListCountersLine());
        String sharedEdges = MapBasedCSManager.sharedEdgeCounters();
        if (sharedEdges != null) {
            logger.info("Shared array edges: {}", sharedEdges);
        }
        if (pollPriority != null) {
            logger.info("Work list order: {}", pollPriority.line());
        }
        if (collapse != null) {
            // read once from the group table, no count in the loop
            logger.info("pfg-cycle-collapse: {} groups, {} grouped pointers",
                    collapse.groupCount(), collapse.memberCount());
            logCollapseStats();
        }
        if (liveCensuses > 0) {
            logger.info("Censuses during the solve: {}, took {} ms in total"
                            + " (included in the solve time and a time limit)",
                    liveCensuses, liveCensusNanos / NANOS_PER_MS);
        }
        if (stoppedByTimeLimit) {
            logger.warn("Pointer analysis stops early as it reaches time limit ({} seconds)," +
                    " and the result may be unsound!", timeLimit);
        } else if (timeLimiter != null) { // finish normally but time limiter is still running
            timeLimiter.stop();
        }
        if (interner != null) {
            logger.info("Points-to set interner: {} shared sets, {}",
                    interner.size(), interner.counters());
            if (coldSoleSets != null) {
                logger.info("Cold sole sets: packed={} packed_sole_writes={}",
                        interner.solePacks(), interner.packedSoleWrites());
            }
        }
        if (receiverSplits != null) {
            logger.info("Receiver splits: {}", receiverSplitsLine());
            receiverSplits.clear();
        }
        // the cache counts always; one line at the end (also at a time
        // limit stop), none in the loop
        logger.info("Filtered set cache: hits={} misses={} incremental={}",
                filteredSets.hits(), filteredSets.misses(), incrementalFilteredSets);
        logger.info("Type filter runs of new edges: {}", filteredSets.runsLine());
        String verified = filteredSets.verifyLine();
        if (!verified.isEmpty()) {
            logger.info("Kept type filter results computed again: {}", verified);
        }
        if (counting) {
            logger.info("Solver counters: {}", countersLine());
            if (mergeOrigins != null) {
                logger.info("Solver counters: {}", mergeOrigins.line());
            }
            logger.info("Fan-out sizes: {}", fanOutSizes);
            logger.info("Diff sizes: {}", diffSizes);
            logger.info("Type filter guards: {}",
                    TypeFilter.guardsBlock(typeFilters.values(), true, GUARD_LINES));
        }
        if (fanOutTimes != null) {
            logger.info("Fan-out times (out-degree >= {}): {}",
                    fanOutTimeMinDegree, fanOutTimes.line());
        }
        if (blockProbe != null) {
            logger.info("Call block probe: {}", blockProbe.line());
        }
        if (callHubs) {
            logger.info("Call hubs: {}", callHubsLine());
        }
        if (castOperandFilter != null) {
            castOperandFilter.checkOutEdges(csManager.getCSVars());
            logger.info("Cast operand filter: on");
        }
        if (unionVerifier != null) {
            if (stoppedByTimeLimit) {
                logger.warn("Transfer union: NOT verified, as the solve stopped at its time limit");
            } else {
                unionVerifier.verify(Stream.concat(
                        csManager.pointers(), csManager.mockPointers()));
                logger.info("Transfer union: verified the union of the offers and the"
                        + " inclusion of what they pass: {}", unionVerifier.line());
            }
        }
        if (options.getBoolean("census")) {
            census = SolverCensus.take(csManager, callGraph);
            owners = takeOwners();
        }
        if (options.getBoolean("release-solver-state")) {
            releaseSolverState();
            plugin.onRelease();
        }
        if (serviceUses != null) {
            serviceUses.logRefused();
        }
        plugin.onFinish();
    }

    /**
     * Takes a census when {@link #liveCensusClock} says one is due: at the
     * point between two polls of the work list, where no transfer is half
     * done. The census only reads the solver state, so the solve goes on
     * with the same results and the same order (a time limit, if set,
     * also counts the time of the census).
     */
    private void checkLiveCensus() {
        long start = System.nanoTime();
        String reason = liveCensusClock.due(start);
        if (reason == null) {
            return;
        }
        logger.info("Census during the solve at {} s ({}), iteration {}",
                (start - solveStartNanos) / NANOS_PER_SECOND, reason, iterations);
        lastLiveCensus = SolverCensus.take(csManager, callGraph);
        lastLiveOwners = takeOwners();
        if (counting) {
            logger.info("Work list: {}", workList.countersLine());
            if (interner != null) {
                logger.info("Points-to set interner: {} shared sets, {}",
                        interner.size(), interner.counters());
            }
            logger.info("Solver counters: {}", countersLine());
            if (mergeOrigins != null) {
                logger.info("Solver counters: {}", mergeOrigins.line());
            }
        }
        if (blockProbe != null) {
            logger.info("Call block probe: {}", blockProbe.line());
        }
        if (callHubs) {
            logger.info("Call hubs: {}", callHubsLine());
        }
        plugin.onCensus();
        ++liveCensuses;
        long end = System.nanoTime();
        liveCensusNanos += end - start;
        liveCensusClock.taken(end);
        logger.info("Census during the solve took {} ms", (end - start) / NANOS_PER_MS);
    }

    /**
     * Takes and logs the heap owner census of the pointers' points-to sets
     * (mock pointers included), the pending work list deltas and the
     * exception sets of the reachable methods' throw results.
     */
    private HeapOwnerCensus takeOwners() {
        HeapOwnerCensus heap = new HeapOwnerCensus();
        csManager.pointers().forEach(p -> heap.addPointer(p.getPointsToSet()));
        csManager.mockPointers().forEach(p -> heap.addPointer(p.getPointsToSet()));
        workList.addPendingTo(heap);
        callGraph.reachableMethods().forEach(m -> {
            CSMethodThrowResult result = m.getThrowResult();
            if (result != null) {
                result.addTo(heap);
            }
        });
        heap.finish();
        logger.info("{}", heap);
        return heap;
    }

    /**
     * @return the counters of the work list's pointer entries, as logged at
     * the end of the solve
     */
    String workListCountersLine() {
        return workList.countersLine();
    }

    /**
     * Logs one progress line when at least the progress interval has passed
     * since the last line (or the start of the solve). Reads only O(1) sizes
     * and counters, and sums the work list's table of equal words, of a fixed
     * 256 entries.
     *
     * @param polls the work list polls made so far: the iterations before
     *              the current one at the head of an iteration, all of
     *              them within one
     */
    private void checkProgress(long polls) {
        long now = System.nanoTime();
        if (now - lastProgressNanos < progressIntervalNanos) {
            return;
        }
        lastProgressNanos = now;
        ++progressLines;
        Runtime runtime = Runtime.getRuntime();
        long heapUsedMb = (runtime.totalMemory() - runtime.freeMemory()) / BYTES_PER_MB;
        long elapsedS = (now - solveStartNanos) / NANOS_PER_SECOND;
        long extPending = progressCounters.getPendingEntries();
        long extWaves = progressCounters.getWaves();
        long extDrained = progressCounters.getEntriesDrained();
        if (extPending == 0 && extWaves == 0 && extDrained == 0) {
            logger.info(PROGRESS_FORMAT,
                    elapsedS, iterations, workList.pointerEntryCount(),
                    workList.callEdgeCount(), callGraph.getNumberOfMethods(),
                    reachableMethods.size(), csCallEdges,
                    csManager.getNumberOfPointers(), heapUsedMb);
        } else {
            logger.info(PROGRESS_EXT_FORMAT,
                    elapsedS, iterations, workList.pointerEntryCount(),
                    workList.callEdgeCount(), callGraph.getNumberOfMethods(),
                    reachableMethods.size(), csCallEdges,
                    csManager.getNumberOfPointers(), heapUsedMb,
                    extPending, extWaves, extDrained,
                    progressCounters.getEdgesVisited(),
                    progressCounters.getEmptyDiffs());
        }
        // a run that is stopped or dies keeps the counters of its last
        // interval; the text does not start with the progress line's prefix,
        // so a reader of the last progress line does not take it. Without
        // the pending walk, which is for the finish
        logger.info(PROGRESS_WORK_LIST_FORMAT, workList.countersLineWithoutWalk()
                + pollsLine(polls));
        if (counting) {
            // O(1) counters only; the pending walk and the filter sums are
            // logged at the finish
            logger.info("PTA progress counters: {} polled_bits={} diff_bits={}"
                            + " empty_diff_polls={} merges_unchanged={}",
                    addsLine(), workList.polledBits(), workList.diffBits(),
                    workList.emptyDiffPolls(), workList.mergesUnchanged());
        }
        if (blockProbe != null) {
            // reads only the probe's counters, so a run needs no census
            logger.info("Call block probe: {}", blockProbe.line());
        }
        if (callHubs) {
            logger.info("Call hubs: {}", callHubsLine());
        }
        logCollapseStats();
        if (fanOutTimes != null) {
            // a line of its own, every 10 minutes: a full run may never end
            String timesLine = fanOutTimes.dueLine(now);
            if (timesLine != null) {
                logger.info("Fan-out times (out-degree >= {}) at {} s: {}",
                        fanOutTimeMinDegree, elapsedS, timesLine);
            }
        }
    }

    /**
     * @param polls the work list polls made so far
     * @return the polls so far by kind, derived from counters kept anyway
     * (px/s118 fx1): each new work list entry is polled once, so the pointer
     * polls are the new entries less the pending ones, and the other polls
     * are call edge and hub polls
     */
    private String pollsLine(long polls) {
        long pointerPolls = workList.newEntries() - workList.pointerEntryCount();
        return " pointer_polls=" + pointerPolls
                + " call_polls=" + (polls - pointerPolls);
    }

    /**
     * @return the fan-out time histogram, null unless the property
     * {@value #FAN_OUT_TIMES_PROPERTY} is set
     */
    @Nullable FanOutTimes getFanOutTimes() {
        return fanOutTimes;
    }

    /**
     * @return the adds by origin and, when the counters are kept, the
     * counters of the work list's containment tests: in this line, so that
     * no further log call is made for them
     */
    private String addsLine() {
        StringBuilder line = new StringBuilder("adds");
        for (int i = 0; i < ORIGIN_NAMES.length; ++i) {
            line.append(' ').append(ORIGIN_NAMES[i]).append('=').append(addsByOrigin[i]);
        }
        if (counting) {
            line.append(' ').append(workList.containmentLine());
        }
        return line.toString();
    }

    /**
     * @return the measurement counters of the solver, the type filters and
     * the interner in one line.
     */
    String countersLine() {
        StringBuilder line = new StringBuilder(addsLine());
        line.append("; type filters ")
                .append(TypeFilter.statsLine(typeFilters.values(), counting));
        line.append("; plain offers ").append(plainOffers)
                .append(" receiver_free=").append(receiverFreeOffers)
                .append(" dispatches=").append(dispatches)
                .append(" first_offers=").append(firstOffers);
        line.append("; filtered set cache hits=").append(filteredSets.hits())
                .append(" misses=").append(filteredSets.misses());
        if (interner != null) {
            line.append("; interner ").append(interner.formCopiesLine());
        }
        return line.toString();
    }

    /**
     * @return the points-to work added so far from {@code origin}, one of
     * the {@code ORIGIN_} indexes; zero unless the counters are kept.
     */
    long addsFrom(int origin) {
        return addsByOrigin[origin];
    }

    /**
     * @return the cache of type filter results of new edges, for reading
     * its counters.
     */
    FilteredSetCache getFilteredSetCacheForCounters() {
        return filteredSets;
    }

    /**
     * @return the work list, for reading its measurement counters.
     */
    WorkList getWorkListForCounters() {
        return workList;
    }

    /**
     * The progress check that plugins run during their own drains
     * ({@link ProgressCounters#drainEntry(long)}): a no-op when the progress
     * line is off.
     */
    private void checkProgressIfOn() {
        if (progressIntervalNanos != 0) {
            checkProgress(iterations);
        }
    }

    /**
     * Writes the {@link ProbeSnapshot} of the solver state into {@code dir}:
     * between two polls, before the work list and the solver state are
     * released. A failed write is logged and leaves the solve as it is (the
     * snapshot is a diagnostic only).
     */
    void writeProbeSnapshot(Path dir) {
        writeProbeSnapshot(dir, null);
    }

    /**
     * Writes the {@link ProbeSnapshot} of the solver state into {@code dir},
     * as {@link #writeProbeSnapshot(Path)} does, with {@code cut} (when not
     * null) as the last summary row: a label that names when the snapshot
     * was cut, not a counter.
     */
    private void writeProbeSnapshot(Path dir, String @Nullable [] cut) {
        long start = System.nanoTime();
        Runtime runtime = Runtime.getRuntime();
        List<String[]> counters = List.of(
                new String[]{"elapsed_s",
                        Long.toString((start - solveStartNanos) / NANOS_PER_SECOND)},
                new String[]{"iterations", Long.toString(iterations)},
                new String[]{"pending_pointers", Integer.toString(workList.pointerEntryCount())},
                new String[]{"pending_call_edges", Integer.toString(workList.callEdgeCount())},
                new String[]{"cs_methods", Integer.toString(callGraph.getNumberOfMethods())},
                new String[]{"methods", Integer.toString(reachableMethods.size())},
                new String[]{"cs_call_edges", Long.toString(csCallEdges)},
                new String[]{"pointers", Integer.toString(csManager.getNumberOfPointers())},
                new String[]{"heap_used_mb", Long.toString(
                        (runtime.totalMemory() - runtime.freeMemory()) / BYTES_PER_MB)});
        List<String[]> summary = cut == null ? counters
                : Stream.concat(counters.stream(), Stream.<String[]>of(cut)).toList();
        try {
            ProbeSnapshot.write(dir, csManager, callGraph, summary, workList, selfStores);
            if (fieldWriters != null) {
                fieldWriters.write(dir);
            }
            if (arrayWriters != null) {
                arrayWriters.write(dir);
            }
            if (poolOrigins != null) {
                poolOrigins.write(dir, csManager);
            }
            if (memberDoors != null) {
                List<Pointer> largest = LargestSiteTable.largest(csManager, 1);
                memberDoors.write(dir, largest.isEmpty() ? null : largest.get(0));
            }
            if (largestSites > 0) {
                LargestSiteTable.write(dir, csManager, largestSites);
            }
            if (escapeEdgesCap > 0) {
                logger.info("Probe escape tables: {}",
                        EscapeEdgeTable.write(dir, csManager, escapeEdgesCap));
            }
            logger.info("Probe snapshot written to {} in {} ms", dir,
                    (System.nanoTime() - start) / NANOS_PER_MS);
            if (cut != null) {
                logger.info("Probe snapshot cut: {}", cut[1]);
            }
        } catch (IOException e) {
            logger.error("Probe snapshot to {} failed: {}", dir, e.toString());
        }
    }

    /**
     * Releases the state that only the solve reads, before the plugins'
     * onRelease and onFinish: the work list (empty at the fixed point;
     * after a time-limit stop its entries would never be processed either),
     * the out-edge dedup sets of all pointers, mock pointers included (new
     * edges are refused) and the type filter memos (pure caches, rebuilt by
     * a later application). New work is refused afterwards, also for
     * pointers created later, whose dedup state is live.
     * <p>
     * With the option {@code release-pointer-flow-graph} it also drops the
     * out edges of those pointers, the pointer flow graph. The points-to
     * sets and the call graph do not read it; its readers after the solve
     * are the object flow graph of the result (Zipper, the taint flow
     * graph), the taint plugin's and the reflective-args verifier's
     * onFinish, and plugins that walk out edges. Each of them then fails
     * with an {@link IllegalStateException} instead of reading an empty
     * graph. Without the option the out edges stay.
     */
    private void releaseSolverState() {
        solverStateReleased = true;
        objectGuard = null;
        // the solver refuses new work from here on: no cold window is needed
        workList = new WorkList(ptsFactory, options.getBoolean("pack-pending-deltas"),
                counting, 0);
        coldSoleSets = null;
        packColdSole = null;
        csManager.pointers().forEach(Pointer::releaseEdgeDedup);
        csManager.mockPointers().forEach(Pointer::releaseEdgeDedup);
        MapBasedCSManager.releaseSharedEdgeDedup();
        if (options.getBoolean("release-pointer-flow-graph")) {
            csManager.pointers().forEach(Pointer::releaseOutEdges);
            csManager.mockPointers().forEach(Pointer::releaseOutEdges);
        }
        typeFilters.values().forEach(TypeFilter::releaseMemo);
        TypeFilter.clearMemos();
        filteredSets.clear();
        if (collapse != null) {
            collapse.release();
        }
    }

    /**
     * Propagates pointsToSet to pt(pointer) and its PFG successors,
     * returns the difference set of pointsToSet and pt(pointer).
     */
    private PointsToSet propagate(Pointer pointer, PointsToSet pointsToSet) {
        logger.trace("Propagate {} to {}", pointsToSet, pointer);
        Set<Predicate<CSObj>> filters = pointer.getFilters();
        if (!filters.isEmpty()) {
            // apply filters (of the pointer) on pointsToSet
            pointsToSet = pointsToSet.objects()
                    .filter(o -> filters.stream().allMatch(f -> f.test(o)))
                    .collect(ptsFactory::make, PointsToSet::addObject, PointsToSet::addAll);
        }
        PointsToSetInterner sharing = interner;
        PointsToSet computed = sharing != null
                ? sharing.addAllDiff(pointer, pointsToSet)
                : getPointsToSetOf(pointer).addAllDiff(pointsToSet);
        PointsToSet diff = filters.isEmpty()
                ? sameLargeSetOr(computed, pointsToSet)
                : computed;
        if (coldSoleSets != null && sharing != null && !diff.isEmpty()
                && sharing.holdsUnpackedSole(pointer)) {
            coldSoleSets.touch(pointer);
        }
        if (!diff.isEmpty()) {
            CycleCollapse groups = collapse;
            fanOut(pointer, diff, groups == null
                    ? (edge, target, transfer) -> addFanOutPointsTo(edge, pointer, target,
                            transfer, deltaTransfers.apply(edge, transfer, diff))
                    : new GroupFanOut(groups, pointer, diff, GroupFanOut.UNGROUPED));
        }
        return diff;
    }

    /**
     * Applies the action to every out transfer of {@code pointer}, which
     * took {@code diff}, with the counters and timings of a fan-out.
     */
    private void fanOut(Pointer pointer, PointsToSet diff, Pointer.TransferAction action) {
        if (counting) {
            fanOutSizes.record(pointer.getOutDegree());
            diffSizes.record(diff.size());
        }
        FanOutTimes timing = fanOutTimes;
        int outDegree = timing != null ? pointer.getOutDegree() : 0;
        if (timing != null && !FanOutTimes.isMeasured(outDegree, fanOutTimeMinDegree)) {
            // counted, not timed: no clock is read for it
            timing.recordUntimed(outDegree);
            timing = null;
        }
        long timingStart = timing != null ? System.nanoTime() : 0;
        try {
            pointer.forEachOutTransfer(action);
            if (timing != null) {
                timing.record(outDegree, System.nanoTime() - timingStart);
            }
            if (incrementalFilteredSets) {
                deltaTransfers.advance(filteredSets, pointer, diff,
                        getPointsToSetOf(pointer));
            }
        } finally {
            workList.endFanOut();
            deltaTransfers.finish(pointer, diff);
        }
        if (collapse != null) {
            collapse.fannedOut(pointer);
        }
    }

    /**
     * The fan-out action of option {@code pfg-cycle-collapse}, one class for
     * an ungrouped pointer and for a group member, so that the action call
     * in {@link Pointer#forEachOutTransfer} sees one receiver class from the
     * solver with the option on (the cycle search walks the edges another
     * way). It passes the difference through each transfer, but skips an
     * unfiltered transfer to a member of the source's own group, which holds
     * that set already; and it offers a candidate cycle for an unfiltered
     * transfer to a target that already holds the identical set as the
     * source, which has just taken the difference.
     */
    private final class GroupFanOut implements Pointer.TransferAction {

        /** The group id of an ungrouped source; group ids start at 1. */
        static final int UNGROUPED = -1;

        private final CycleCollapse groups;

        private final Pointer source;

        private final PointsToSet diff;

        private final int group;

        /**
         * @param group the id of the source's group, {@link #UNGROUPED} if
         *              it has none
         */
        GroupFanOut(CycleCollapse groups, Pointer source, PointsToSet diff, int group) {
            this.groups = groups;
            this.source = source;
            this.diff = diff;
            this.group = group;
        }

        @Override
        public void accept(@Nullable PointerFlowEdge edge, Pointer target, Transfer transfer) {
            boolean unfiltered = groups.isUnfiltered(transfer);
            if (unfiltered && group != UNGROUPED && groups.groupOf(target) == group) {
                return;
            }
            addFanOutPointsTo(edge, source, target, transfer,
                    deltaTransfers.apply(edge, transfer, diff));
            if (unfiltered && target.getPointsToSet() == source.getPointsToSet()) {
                groups.offer(source, target);
            }
        }
    }

    /**
     * The rules of a variable whose set took {@code diff}: instance and
     * array stores and loads, calls on it and the plugins' callback.
     */
    private void processVarRules(CSVar v, PointsToSet diff) {
        processInstanceStore(v, diff);
        processInstanceLoad(v, diff);
        processArrayStore(v, diff);
        processArrayLoad(v, diff);
        if (counting) {
            addOrigin = ORIGIN_PROCESS_CALL;
            try {
                processCall(v, diff);
            } finally {
                addOrigin = ORIGIN_OTHER;
            }
        } else {
            processCall(v, diff);
        }
        plugin.onNewPointsToSet(v, diff);
    }

    /**
     * Propagates the delta polled for a member of a cycle group (option
     * {@code pfg-cycle-collapse}) to the whole group: the representative
     * takes it; then each member, in index order, takes the
     * representative's new set and passes the difference through its own
     * out edges (but the unfiltered ones to members of the group, which hold
     * that set already), its rules and the plugins' callback. A member
     * takes the new set only right before its own fan-out, so at most one
     * pointer is ahead of what it has processed, as without groups.
     */
    private void propagateGroup(CycleCollapse groups, CycleCollapse.Group group,
                                PointsToSet delta, int polledSize) {
        PointsToSetInterner sharing = Objects.requireNonNull(interner,
                "pfg-cycle-collapse needs share-points-to-sets");
        Pointer rep = group.rep();
        logger.trace("Propagate {} to the group of {}", delta, rep);
        PointsToSet diff = sameLargeSetOr(sharing.addAllDiff(rep, delta), delta);
        if (counting) {
            workList.recordPropagation(polledSize, diff.size());
        }
        if (diff.isEmpty()) {
            return;
        }
        if (coldSoleSets != null && sharing.holdsUnpackedSole(rep)) {
            coldSoleSets.touch(rep);
        }
        int id = group.id();
        // groups change only between polls, so the members stay put here
        int size = group.size();
        for (int i = 0; i < size; ++i) {
            Pointer member = group.member(i);
            if (member != rep) {
                sharing.follow(member, rep);
                if (counting) {
                    // without the group, the member would take the
                    // difference as its own polled delta
                    workList.recordPropagation(diff.size(), diff.size());
                }
            }
            fanOut(member, diff, new GroupFanOut(groups, member, diff, id));
            if (member instanceof CSVar v) {
                processVarRules(v, diff);
            }
        }
    }

    /**
     * The difference is a subset of the propagated delta, so a difference
     * of the delta's size equals the delta. When both are large sets, which
     * iterate in index order, the delta serves as the difference: the work
     * list can then pass the same set on to the successors by reference
     * (see {@link WorkList#addFanOutEntry}).
     *
     * @return {@code delta} if it equals {@code diff} and both are large,
     * else {@code diff}
     */
    private PointsToSet sameLargeSetOr(PointsToSet diff, PointsToSet delta) {
        if (diff != delta && ptsFactory.isLarge(delta) && ptsFactory.isLarge(diff)
                && diff.size() == delta.size()) {
            return delta;
        }
        return diff;
    }

    /**
     * Processes instance stores when points-to set of the base variable changes.
     *
     * @param baseVar the base variable
     * @param pts     set of new discovered objects pointed by the variable.
     */
    private void processInstanceStore(CSVar baseVar, PointsToSet pts) {
        Context context = baseVar.getContext();
        Var var = baseVar.getVar();
        for (StoreField store : var.getStoreFields()) {
            atStmt(store, var.getMethod());
            Var fromVar = store.getRValue();
            if (propTypes.isAllowed(fromVar)) {
                CSVar from = csManager.getCSVar(context, fromVar);
                JField field = store.getFieldRef().resolveNullable();
                if (field != null) {
                    Transfer tested = classTests == null ? null : classTests.transferOf(store);
                    pts.forEach(baseObj -> {
                        if (baseObj.getObject().isFunctional()) {
                            InstanceField instField = csManager.getInstanceField(baseObj, field);
                            addStoreEdge(from, instField, FlowKind.INSTANCE_STORE, tested);
                        }
                    });
                }
            }
        }
        atNoStmt();
    }

    private void addStoreEdge(CSVar from, Pointer field, FlowKind kind, @Nullable Transfer tested) {
        if (tested == null) {
            addPFGEdge(from, field, kind);
        } else {
            addPFGEdge(from, field, kind, tested);
        }
    }

    /**
     * Processes instance loads when points-to set of the base variable changes.
     *
     * @param baseVar the base variable
     * @param pts     set of new discovered objects pointed by the variable.
     */
    private void processInstanceLoad(CSVar baseVar, PointsToSet pts) {
        Context context = baseVar.getContext();
        Var var = baseVar.getVar();
        for (LoadField load : var.getLoadFields()) {
            atStmt(load, var.getMethod());
            Var toVar = load.getLValue();
            if (propTypes.isAllowed(toVar)) {
                CSVar to = csManager.getCSVar(context, toVar);
                JField field = load.getFieldRef().resolveNullable();
                if (field != null) {
                    pts.forEach(baseObj -> {
                        if (baseObj.getObject().isFunctional()) {
                            InstanceField instField = csManager.getInstanceField(baseObj, field);
                            addPFGEdge(instField, to, FlowKind.INSTANCE_LOAD);
                        }
                    });
                }
            }
        }
        atNoStmt();
    }

    /**
     * Processes array stores when points-to set of the array variable changes.
     *
     * @param arrayVar the array variable
     * @param pts      set of new discovered arrays pointed by the variable.
     */
    private void processArrayStore(CSVar arrayVar, PointsToSet pts) {
        Context context = arrayVar.getContext();
        Var var = arrayVar.getVar();
        // consecutive stores of one variable share its lookup
        @Nullable CSVar lastFrom = null;
        // a sort routine stores only into the arrays it allocates (S118-P17)
        SortOwnElements sortRule = sortOwnElements != null
                && sortOwnElements.isRoutine(var.getMethod()) ? sortOwnElements : null;
        for (StoreArray store : var.getStoreArrays()) {
            atStmt(store, var.getMethod());
            Var rvalue = store.getRValue();
            if (propTypes.isAllowed(rvalue)
                    && (selfStores == null || !selfStores.skips(store))) {
                if (lastFrom == null || lastFrom.getVar() != rvalue) {
                    lastFrom = csManager.getCSVar(context, rvalue);
                }
                CSVar from = lastFrom;
                pts.forEach(array -> {
                    if (!array.getObject().isFunctional()) {
                        return;
                    }
                    if (sortRule == null || sortRule.keeps(array.getObject())) {
                        addArrayStoreEdge(from, csManager.getArrayIndex(array));
                    } else {
                        leftOut.add(SortOwnElements.OPTION, var.getMethod(), store, array.getObject());
                    }
                });
            }
        }
        atNoStmt();
    }

    /**
     * {@link #addPFGEdge(PointerFlowEdge, Type)} for an array store edge,
     * guarded by the element type of the array as Java arrays are
     * covariant. The type filter's result on the points-to set of the
     * source is shared through {@link #filteredSets} by the new edges from
     * the source that carry the same filter while the set does not change
     * (in one {@link #processArrayStore} call it does not: new objects only
     * enter the work list), and the work list only reads the result (it
     * copies it into a new entry or adds it to a pending one).
     */
    private void addArrayStoreEdge(CSVar from, ArrayIndex arrayIndex) {
        checkAcceptsWork();
        TypeFilter filter = typeFilterOf(arrayIndex.getType());
        PointerFlowEdge edge = addToPFG(
                new PointerFlowEdge(FlowKind.ARRAY_STORE, from, arrayIndex), filter);
        if (edge != null) {
            PointsToSet targetSet = filteredSets.apply(
                    from, filter, getPointsToSetOf(from), edge);
            if (!targetSet.isEmpty()) {
                if (arrayWriters != null || poolOrigins != null) {
                    // the initial flow of the edge, not a direct add (the
                    // field writer table never records an array index)
                    if (arrayWriters != null) {
                        arrayWriters.offerEdge(edge, from, edge.target(), targetSet);
                    }
                    if (poolOrigins != null) {
                        poolOrigins.offerEdge(edge, from, edge.target(), targetSet);
                    }
                    addEntry(edge.target(), targetSet);
                } else {
                    addPointsTo(edge.target(), targetSet);
                }
            }
        }
    }

    /**
     * Processes array loads when points-to set of the array variable changes.
     * <p>
     * A load from a merged array object (option
     * {@code reflective-array-merge}) is filtered by the type of the loaded
     * variable: the object's element slot takes the elements of every array
     * it stands for, while the array a real load reads holds only elements
     * of its own component, a subtype of the variable's type (the verifier
     * types the loaded value by the static array type). Without the filter
     * an array-typed variable could get a non-array element of another
     * member, and a store into it would read the element slot of a
     * non-array object.
     *
     * @param arrayVar the array variable
     * @param pts      set of new discovered arrays pointed by the variable.
     */
    private void processArrayLoad(CSVar arrayVar, PointsToSet pts) {
        Context context = arrayVar.getContext();
        Var var = arrayVar.getVar();
        for (LoadArray load : var.getLoadArrays()) {
            atStmt(load, var.getMethod());
            Var lvalue = load.getLValue();
            if (propTypes.isAllowed(lvalue)) {
                CSVar to = csManager.getCSVar(context, lvalue);
                pts.forEach(array -> {
                    if (array.getObject().isFunctional()) {
                        ArrayIndex arrayIndex = csManager.getArrayIndex(array);
                        if (mergedArrays && MergedArrayObjs.isMerged(array.getObject())) {
                            addPFGEdge(arrayIndex, to, FlowKind.ARRAY_LOAD, lvalue.getType());
                        } else {
                            addPFGEdge(arrayIndex, to, FlowKind.ARRAY_LOAD);
                        }
                    }
                });
            }
        }
        atNoStmt();
    }

    /**
     * Processes instance calls when points-to set of the receiver variable changes.
     *
     * @param recv the receiver variable
     * @param pts  set of new discovered objects pointed by the variable.
     */
    private void processCall(CSVar recv, PointsToSet pts) {
        if (callBatching == CallBatching.OFF) {
            processCallPerObject(recv, pts);
        } else {
            processCallBatched(recv, pts);
        }
    }

    /**
     * {@link #processCall} with option {@code call-batching: batched} (or
     * {@code verify}): the same
     * steps in the same order as {@link #processCallPerObject}, leaving out
     * only repeats whose result is already known at this call site. A
     * receiver type dispatches once; a callee whose context the selector
     * reports independent of the receiver object selects its context and
     * looks up its CS callee once; a CS callee checks and adds its call edge
     * and looks up its {@code this} variable at its first offer only (a
     * repeated edge would be an equal pending edge, a no-op when polled
     * after the first). Every receiver object still makes its own
     * unresolved-call report, getter load and this-variable add, in the
     * order of {@code pts}, so the work list gets the same entries in the
     * same order.
     */
    private void processCallBatched(CSVar recv, PointsToSet pts) {
        if (inCallBatch) {
            throw new IllegalStateException("nested batched processCall at " + recv);
        }
        inCallBatch = true;
        try {
            Context context = recv.getContext();
            Var var = recv.getVar();
            if (receiverSplits != null) {
                receiverSplits.next();
            }
            for (Invoke callSite : var.getInvokes()) {
                if (callSite == equalsBuilderRecursiveCall) {
                    // option guard-equalsbuilder-recursive: this call never runs
                    leftOut.add(EqualsBuilderRecursiveGuard.OPTION, callSite, callSite.getMethodRef());
                    continue;
                }
                batchTypes.clear();
                batchLastType = null;
                batchLastCallee = null;
                batchCallees.clear();
                batchNodes.clear();
                batchLink = null;
                linkSeen.clear();
                CSCallSite[] csCallSiteOnce = new CSCallSite[1];
                lastGetter = null;
                Object[] lastThis = mergeOrigins == null ? null : new Object[1];
                CallBlockProbe probe = blockProbe;
                CallBlockProbe.Batch batch = probe == null ? null
                        : probe.begin(callSite, CallBlockProbe.EdgeClass.PLAIN);
                ReceiverRuns runs = receiverRuns;
                if (receiverSplits != null && runs != null && isSplit(callSite)) {
                    ReceiverSplits.Split split = receiverSplits.of(pts, callSite.getMethodRef(),
                            type -> CallGraphs.resolveCallee(type, callSite));
                    if (split != null) {
                        passSplit(context, callSite, split, csCallSiteOnce, batch, runs);
                        continue;
                    }
                }
                if (runs != null) {
                    runs.begin(pts);
                }
                pts.forEach(recvObj -> {
                    if (runs != null) {
                        runs.next();
                    }
                    JMethod callee = batchCallee(recvObj, callSite);
                    passReceiver(context, callSite, recvObj, callee, csCallSiteOnce, batch, lastThis);
                });
                if (runs != null) {
                    runs.end();
                }
                if (probe != null && batch != null) {
                    probe.end(batch);
                }
            }
        } finally {
            if (receiverRuns != null) {
                receiverRuns.clear();
            }
            batchTypes.clear();
            batchLastType = null;
            batchLastCallee = null;
            batchCallees.clear();
            batchNodes.clear();
            batchLink = null;
            linkSeen.clear();
            inCallBatch = false;
        }
    }

    /**
     * Passes one receiver of a batched call site to its callee.
     *
     * @param callee         null if the call does not resolve for the receiver
     * @param csCallSiteOnce the call site in the caller's context, null before the first resolved receiver
     */
    private void passReceiver(Context context, Invoke callSite, CSObj recvObj, @Nullable JMethod callee,
                              CSCallSite[] csCallSiteOnce, CallBlockProbe.@Nullable Batch batch,
                              Object @Nullable [] lastThis) {
        ReceiverRuns runs = receiverRuns;
        if (callee == null) {
            if (runs != null) {
                runs.settle();
            }
            plugin.onUnresolvedCall(recvObj, context, callSite);
            return;
        }
        CSCallSite csCallSite = csCallSiteIn(context, callSite, csCallSiteOnce);
        if ((trivialGetters && inlinesGetter(csCallSite, callee, recvObj, batch))
                || (getterInlining != GetterInlining.OFF
                    && inlinesGetterLoad(csCallSite, callee, recvObj, batch))
                || (callee == perSiteClone
                    && inlinesClone(csCallSite, callee, recvObj, batch))) {
            return;
        }
        CSMethod csCallee = batchCSCallee(csCallSite, recvObj, callee);
        Object thisVar = linkCallee(csCallSite, csCallee, recvObj, batch);
        if (mergeOrigins != null && lastThis != null) {
            if (lastThis[0] == thisVar) {
                mergeOrigins.repeatedThis();
            }
            lastThis[0] = thisVar;
        }
        if (thisVar != IGNORED_THIS) {
            addReceiver(csCallSite, (CSVar) thisVar, recvObj);
        }
    }

    private CSCallSite csCallSiteIn(Context context, Invoke callSite, CSCallSite[] csCallSiteOnce) {
        CSCallSite csCallSite = csCallSiteOnce[0];
        if (csCallSite == null) {
            csCallSite = csManager.getCSCallSite(context, callSite);
            csCallSiteOnce[0] = csCallSite;
        }
        return csCallSite;
    }

    /**
     * Links a callee of the current batched call site at its first receiver.
     *
     * @return its {@code this} variable, or {@link #IGNORED_THIS}
     */
    private Object linkCallee(CSCallSite csCallSite, CSMethod csCallee, CSObj recvObj,
                              CallBlockProbe.@Nullable Batch batch) {
        Invoke callSite = csCallSite.getCallSite();
        JMethod callee = csCallee.getMethod();
        Object thisVar = batchNodes.get(csCallee);
        if (thisVar == null) {
            if (counting) {
                ++firstOffers;
            }
            CallKind kind = CallGraphs.getCallKind(callSite);
            if (callHubs && csCallSite.isOwnPlainKind(kind)) {
                if (!csCallSite.hasPlainEdge(kind, csCallee)) {
                    linkFresh(csCallSite, csCallee);
                }
            } else {
                Edge<CSCallSite, CSMethod> edge = csCallSite.hasPlainEdge(kind, csCallee)
                        ? null : new Edge<>(kind, csCallSite, csCallee);
                if (batch != null) {
                    batch.offer(recvObj, csCallee, edge);
                }
                if (edge != null) {
                    addCallEdge(edge);
                }
            }
            thisVar = isIgnored(callee) ? IGNORED_THIS
                    : csManager.getCSVar(csCallee.getContext(),
                    callee.getIR().getThis());
            batchNodes.put(csCallee, thisVar);
        } else if (batch != null) {
            // a repeated CS callee: per-object would offer an
            // edge equal to the first offer's, still pending
            // (or none, if the call site held it), which
            // claims nothing, so the probe sees the same
            // non-fresh pair
            batch.offer(recvObj, csCallee, null);
        }
        return thisVar;
    }

    /**
     * @return the counters of option {@code perf-receiver-splits}, or {@code off}
     */
    public String receiverSplitsLine() {
        return receiverSplits == null ? "off" : receiverSplits.line();
    }

    /**
     * @throws ConfigException if the options that the splits build on are off
     */
    private ReceiverSplits receiverSplits() {
        if (!receiverRunsWanted || callBatching == CallBatching.OFF) {
            throw new ConfigException("perf-receiver-splits needs perf-receiver-runs, and"
                    + " call-batching batched or verify");
        }
        if (!(hierarchy instanceof ClassHierarchyImpl versions)) {
            throw new ConfigException("perf-receiver-splits needs a class hierarchy that tells"
                    + " when a class is added");
        }
        return new ReceiverSplits(ptsFactory, this::passesAlone, versions::getDispatchVersion);
    }

    /**
     * Whether the receivers of a batched call site may go to their callees by the split of
     * {@link #receiverSplits}: no plugin made the call, which wants to see each receiver.
     */
    private boolean isSplit(Invoke callSite) {
        return (callSite.isVirtual() || callSite.isInterface())
                && (pluginFlows == null || isOwnStmt(callSite));
    }

    /**
     * For {@link #receiverSplits}: whether a receiver cannot go to its callee together with others, as
     * the call does not resolve, is a getter or a clone that is read for each object, or as the guard
     * refuses the object ({@link #setObjectGuard}: its answer depends on the object alone).
     */
    private boolean passesAlone(CSObj recvObj, @Nullable JMethod callee) {
        if (callee == null || callee == perSiteClone) {
            return true;
        }
        if (trivialGetters || getterInlining != GetterInlining.OFF) {
            TrivialGetter.Form form = getterShapes.computeIfAbsent(callee, TrivialGetter::of).form();
            if (form == TrivialGetter.Form.INSTANCE_FIELD
                    || (trivialGetters && form != TrivialGetter.Form.NONE)) {
                return true;
            }
        }
        return objectGuard != null && !objectGuard.test(recvObj);
    }

    /**
     * Passes the receivers of a batched call site group by group. The receivers are in the order of
     * their indexes, and each group goes in the place of its first one, so the work list gets the same
     * entries in the same order as with one receiver after the other; only the receivers of a callee
     * whose context depends on them go in the place of the first of them.
     */
    private void passSplit(Context context, Invoke callSite, ReceiverSplits.Split split,
                           CSCallSite[] csCallSiteOnce, CallBlockProbe.@Nullable Batch batch,
                           ReceiverRuns runs) {
        runs.beginPart();
        CSObj[] alone = split.alone();
        JMethod[] callees = split.callees();
        int one = 0;
        for (int group = 0; group < callees.length; ++group) {
            CSObj first = split.firsts()[group];
            for (; one < alone.length && alone[one].getIndex() < first.getIndex(); ++one) {
                runs.next();
                passReceiver(context, callSite, alone[one], split.aloneCallees()[one],
                        csCallSiteOnce, batch, null);
            }
            JMethod callee = callees[group];
            CSCallSite csCallSite = csCallSiteIn(context, callSite, csCallSiteOnce);
            PointsToSet receivers = split.receivers()[group];
            if (callBatching == CallBatching.VERIFY
                    || !contextSelector.isInstanceContextReceiverFree(csCallSite, callee)) {
                receivers.forEach(recvObj -> {
                    runs.next();
                    passReceiver(context, callSite, recvObj, callee, csCallSiteOnce, batch, null);
                });
                continue;
            }
            Object thisVar = linkCallee(csCallSite, batchCSCallee(csCallSite, first, callee), first, batch);
            if (thisVar != IGNORED_THIS) {
                addReceivers((CSVar) thisVar, receivers);
            }
        }
        for (; one < alone.length; ++one) {
            runs.next();
            passReceiver(context, callSite, alone[one], split.aloneCallees()[one],
                    csCallSiteOnce, batch, null);
        }
        runs.end();
    }

    /**
     * Passes a receiver object of the current batched call site to the
     * {@code this} variable of its callee: in its run with option
     * {@code perf-receiver-runs}, else at once.
     */
    private void addReceiver(CSCallSite csCallSite, CSVar thisVar, CSObj recvObj) {
        receiverPassed(csCallSite, thisVar, recvObj);
        ReceiverRuns runs = receiverRuns;
        if (runs == null) {
            addPointsTo(thisVar, recvObj);
        } else if (objectGuard == null || objectGuard.test(recvObj)) {
            runs.add(thisVar, recvObj);
        }
    }

    /**
     * The {@link ReceiverRuns.Adder}: no writer probe is on, or there were no
     * runs.
     */
    private void addReceivers(Pointer thisVar, PointsToSet receivers) {
        checkAcceptsWork();
        if (counting) {
            ++addsByOrigin[addOrigin];
        }
        long merged = workList.mergedEntries();
        long unchanged = workList.mergesUnchanged();
        workList.addEntryObjects(entryPointer(thisVar), receivers);
        if (mergeOrigins != null) {
            recordOrigin(mergeOrigins, addOrigin, thisVar, receivers, merged, unchanged);
        }
    }

    /**
     * Adds a fresh callee node of the current batched call site to the
     * site's hub link (option {@code call-hubs}); the link is queued at its
     * first node, where that node's call edge would be queued.
     */
    private void linkFresh(CSCallSite csCallSite, CSMethod csCallee) {
        if (linkSeen.get(csCallee) != null) {
            return;
        }
        linkSeen.put(csCallee, csCallee);
        HubLink link = batchLink;
        if (link != null && link.site() != csCallSite) {
            throw new IllegalStateException("call hub link of " + link.site()
                    + " offered a node of " + csCallSite);
        }
        if (link == null) {
            checkAcceptsWork();
            link = new HubLink(csCallSite);
            batchLink = link;
            workList.addHubLink(link);
        }
        link.add(csCallee);
    }

    /**
     * Processes a polled call-edge work-list entry: a call edge or a hub
     * link.
     */
    @SuppressWarnings("unchecked")
    private void processCallEntry(Object entry) {
        if (entry instanceof HubLink link) {
            processHubLink(link);
        } else {
            processCallEdge((Edge<CSCallSite, CSMethod>) entry);
        }
    }

    /**
     * Links the nodes of {@code link} that its call site does not link yet
     * (a plugin or an earlier entry may have linked some since the batch):
     * one alone, or any when the site has {@link #HUB_REFS_MAX} hubs, as
     * stored call edges; two or more through the call hub of their set,
     * made on first use. The member's targets are announced in the hub's
     * order: per target its method is added, a new hub's relay edges into
     * and out of it are made, and the edge is announced to the plugins.
     */
    private void processHubLink(HubLink link) {
        CSCallSite site = link.site();
        Invoke invoke = site.getCallSite();
        CallKind kind = CallGraphs.getCallKind(invoke);
        CSMethod[] fresh = new CSMethod[link.size()];
        int n = 0;
        for (int i = 0; i < link.size(); ++i) {
            CSMethod node = link.node(i);
            if (!site.hasPlainEdge(kind, node)) {
                fresh[n++] = node;
            }
        }
        if (n == 0) {
            return;
        }
        if (n == 1 || site.getHubCount() >= HUB_REFS_MAX
                || (returnGate != null && returnGate.covers(invoke))) {
            hubDirectLinks += n;
            for (int i = 0; i < n; ++i) {
                processCallEdge(new Edge<>(kind, site, fresh[i]));
            }
            return;
        }
        int hash = hubTable.hash(invoke, fresh, n);
        CallHub known = hubTable.find(invoke, fresh, n, hash);
        boolean created = known == null;
        CallHub hub = known != null ? known
                : CallHub.create(invoke, n == fresh.length ? fresh : Arrays.copyOf(fresh, n), hash);
        if (created) {
            makeRelays(hub);
            hubTable.add(hub);
            ++hubsCreated;
            hubTargets += n;
        }
        ++hubJoins;
        hub.beginJoin(site);
        try {
            byRule(PluginFlows.Rule.HUB_RELAY, () -> linkMember(hub, site));
            for (int k = 0; k < hub.targetCount(); ++k) {
                CSMethod target = hub.target(k);
                addCSMethod(target);
                if (created) {
                    byRule(PluginFlows.Rule.HUB_RELAY, () -> linkTarget(hub, target));
                }
                hub.announce();
                ++csCallEdges;
                ++hubEdges;
                plugin.onNewCallEdge(new Edge<>(kind, site, target));
            }
        } finally {
            hub.endJoin();
        }
    }

    /**
     * Makes the relay pointers of a new hub, with the guards of
     * {@link #processCallEdge}: an argument relay per allowed argument when
     * some target takes the arguments, a return relay when the result is
     * allowed and some target is not ignored. With option
     * {@code identity-call-passthrough}, the targets that pass an argument
     * ({@link #passedParam}) give their argument indices to the hub, and
     * the return relay is made only when some other target is not ignored.
     */
    private void makeRelays(CallHub hub) {
        Invoke invoke = hub.getInvoke();
        InvokeExp invokeExp = invoke.getInvokeExp();
        int argCount = invokeExp.getArgCount();
        boolean takesArgs = false;
        boolean anyAnalyzed = false;
        for (int k = 0; k < hub.targetCount(); ++k) {
            JMethod callee = hub.target(k).getMethod();
            if (!isIgnored(callee)) {
                anyAnalyzed = true;
                takesArgs |= callee.getParamCount() == argCount;
            }
        }
        MockPointer[] argRelays = null;
        if (takesArgs) {
            for (int i = 0; i < argCount; ++i) {
                if (propTypes.isAllowed(invokeExp.getArg(i))) {
                    if (argRelays == null) {
                        argRelays = new MockPointer[argCount];
                    }
                    argRelays[i] = csManager.getMockPointer(HUB_RELAY_DESC,
                            new CallHub.RelaySlot(hub, i), objectType());
                }
            }
        }
        Var lhs = invoke.getResult();
        boolean resultAllowed = lhs != null && propTypes.isAllowed(lhs);
        boolean anyReturns = anyAnalyzed;
        if (passExactCalls && resultAllowed) {
            anyReturns = false;
            int[] passed = new int[argCount + 1];
            int passedCount = 0;
            CallKind kind = CallGraphs.getCallKind(invoke);
            for (int k = 0; k < hub.targetCount(); ++k) {
                JMethod callee = hub.target(k).getMethod();
                if (isIgnored(callee)) {
                    continue;
                }
                int i = passedParam(kind, invoke, callee);
                if (i == IdentityReturns.NONE) {
                    anyReturns = true;
                } else if (!contains(passed, passedCount, i)) {
                    passed[passedCount++] = i;
                }
            }
            if (passedCount != 0) {
                hub.setPassedArgs(Arrays.copyOf(passed, passedCount));
            }
        }
        MockPointer retRelay = anyReturns && resultAllowed
                ? csManager.getMockPointer(HUB_RELAY_DESC, new CallHub.RelaySlot(hub, -1),
                objectType())
                : null;
        hub.setRelays(argRelays, retRelay);
    }

    private static boolean contains(int[] values, int count, int value) {
        for (int k = 0; k < count; ++k) {
            if (values[k] == value) {
                return true;
            }
        }
        return false;
    }

    private ClassType objectType() {
        return typeSystem.getClassType(ClassNames.OBJECT);
    }

    /**
     * Makes the PFG edges of a joining member: its arguments into the
     * argument relays, the return relay into its result.
     */
    private void linkMember(CallHub hub, CSCallSite site) {
        Context callerCtx = site.getContext();
        Invoke invoke = site.getCallSite();
        InvokeExp invokeExp = invoke.getInvokeExp();
        Transfer[] filters = argumentFiltersOf(invoke);
        for (int i = 0; i < invokeExp.getArgCount(); ++i) {
            MockPointer relay = hub.argRelay(i);
            if (relay != null) {
                addArgumentEdge(invoke, i, csManager.getCSVar(callerCtx, invokeExp.getArg(i)), relay,
                        filters == null ? null : filters[i]);
            }
        }
        MockPointer retRelay = hub.retRelay();
        if (retRelay != null) {
            addPFGEdge(retRelay, csManager.getCSVar(callerCtx,
                    Objects.requireNonNull(invoke.getResult())), FlowKind.RETURN);
        }
        // the targets that return their parameter i: argument i into the
        // result, as processCallEdge passes it (passedParam)
        for (int i : hub.passedArgs()) {
            addPassedEdge(callerCtx, invoke, i,
                    csManager.getCSVar(callerCtx, Objects.requireNonNull(invoke.getResult())));
        }
    }

    /**
     * Makes the PFG edges of a target of a new hub, with the guards of
     * {@link #processCallEdge}: the argument relays into its parameters,
     * its allowed return variables into the return relay.
     */
    private void linkTarget(CallHub hub, CSMethod target) {
        JMethod callee = target.getMethod();
        if (isIgnored(callee)) {
            return;
        }
        Context calleeCtx = target.getContext();
        InvokeExp invokeExp = hub.getInvoke().getInvokeExp();
        if (invokeExp.getArgCount() == callee.getParamCount()) {
            for (int i = 0; i < invokeExp.getArgCount(); ++i) {
                MockPointer relay = hub.argRelay(i);
                if (relay != null) {
                    addPFGEdge(relay, csManager.getCSVar(calleeCtx, callee.getIR().getParam(i)),
                            FlowKind.PARAMETER_PASSING);
                }
            }
        }
        MockPointer retRelay = hub.retRelay();
        // a target that returns a parameter gives its members the argument
        // instead (makeRelays, linkMember)
        Invoke invoke = hub.getInvoke();
        if (retRelay != null && (!passExactCalls
                || passedParam(CallGraphs.getCallKind(invoke), invoke, callee) == IdentityReturns.NONE)) {
            for (Var ret : callee.getIR().getReturnVars()) {
                if (propTypes.isAllowed(ret)) {
                    addPFGEdge(csManager.getCSVar(calleeCtx, ret), retRelay, FlowKind.RETURN);
                }
            }
        }
    }

    /**
     * @return the call hub counters: hubs, member joins, stored hub targets,
     * edges announced through hubs, nodes linked as stored edges by hub
     * links, all CS call edges, and the stored call graph entries (stored
     * edges + joins + hub targets) against the CS call edges
     */
    public String callHubsLine() {
        long stored = csCallEdges - hubEdges + hubJoins + hubTargets;
        return "hubs=" + hubsCreated + " joins=" + hubJoins + " targets=" + hubTargets
                + " hub_edges=" + hubEdges + " direct_links=" + hubDirectLinks
                + " cs_edges=" + csCallEdges + " stored=" + stored;
    }

    /**
     * Replaces the hub table's hash function, before the solve makes its
     * first hub; for the key equality test only.
     */
    void setCallHubHasherForTesting(CallHubTable.Hasher hasher) {
        if (hubTable.size() != 0) {
            throw new IllegalStateException("the solve has made hubs");
        }
        hubTable = new CallHubTable(hasher);
    }

    /**
     * @return the callee of {@code callSite} for the type of
     * {@code recvObj}, dispatched once per type at the current call site;
     * null if it does not resolve.
     */
    private @Nullable JMethod batchCallee(CSObj recvObj, Invoke callSite) {
        Type type = recvObj.getObject().getType();
        Object known;
        if (dispatchFastPath && type == batchLastType) {
            known = batchLastCallee;
        } else {
            known = batchTypes.get(type);
            if (known == null) {
                if (counting) {
                    ++dispatches;
                }
                JMethod callee = CallGraphs.resolveCallee(type, callSite);
                known = callee == null ? UNRESOLVED : callee;
                batchTypes.put(type, known);
            }
            if (dispatchFastPath) {
                batchLastType = type;
                batchLastCallee = known;
            }
        }
        return known == UNRESOLVED ? null : (JMethod) known;
    }

    /**
     * @return the CS callee of {@code callee} for {@code recvObj} at
     * {@code csCallSite}: selected once per callee at the current call site
     * when the selector reports its context independent of the receiver
     * object, otherwise selected for this object.
     * @throws IllegalStateException with {@code call-batching: verify}, if
     *                               the per-object selection differs from
     *                               the context selected once
     */
    private CSMethod batchCSCallee(CSCallSite csCallSite, CSObj recvObj, JMethod callee) {
        if (counting) {
            ++plainOffers;
        }
        Object known = batchCallees.get(callee);
        if (known == null) {
            if (contextSelector.isInstanceContextReceiverFree(csCallSite, callee)) {
                CSMethod csCallee = csManager.getCSMethod(
                        contextSelector.selectContext(csCallSite, recvObj, callee), callee);
                batchCallees.put(callee, csCallee);
                if (counting) {
                    ++receiverFreeOffers;
                }
                return csCallee;
            }
            batchCallees.put(callee, RECEIVER_DEPENDENT);
        } else if (known != RECEIVER_DEPENDENT) {
            CSMethod csCallee = (CSMethod) known;
            if (callBatching == CallBatching.VERIFY) {
                Context perObject = contextSelector.selectContext(csCallSite, recvObj, callee);
                if (!perObject.equals(csCallee.getContext())) {
                    throw new IllegalStateException("call-batching verify: the selector"
                            + " reports the context of " + callee + " at " + csCallSite
                            + " independent of the receiver, but " + recvObj + " selects "
                            + perObject + " instead of " + csCallee.getContext());
                }
            }
            if (counting) {
                ++receiverFreeOffers;
            }
            return csCallee;
        }
        return csManager.getCSMethod(
                contextSelector.selectContext(csCallSite, recvObj, callee), callee);
    }

    /**
     * {@link #processCall} with option {@code call-batching: per-object}: each
     * receiver object on its own.
     */
    private void processCallPerObject(CSVar recv, PointsToSet pts) {
        Context context = recv.getContext();
        Var var = recv.getVar();
        for (Invoke callSite : var.getInvokes()) {
            if (callSite == equalsBuilderRecursiveCall) {
                // option guard-equalsbuilder-recursive: this call never runs
                leftOut.add(EqualsBuilderRecursiveGuard.OPTION, callSite, callSite.getMethodRef());
                continue;
            }
            // the CS call site, looked up once per call site and only at
            // its first resolved callee (where the lookup always happened)
            CSCallSite[] csCallSiteOnce = new CSCallSite[1];
            CallBlockProbe probe = blockProbe;
            CallBlockProbe.Batch batch = probe == null ? null
                    : probe.begin(callSite, CallBlockProbe.EdgeClass.PLAIN);
            pts.forEach(recvObj -> {
                // resolve callee
                if (counting) {
                    ++dispatches;
                }
                JMethod callee = CallGraphs.resolveCallee(
                        recvObj.getObject().getType(), callSite);
                if (callee != null) {
                    // select context
                    CSCallSite csCallSite = csCallSiteOnce[0];
                    if (csCallSite == null) {
                        csCallSite = csManager.getCSCallSite(context, callSite);
                        csCallSiteOnce[0] = csCallSite;
                    }
                    if ((trivialGetters && inlinesGetter(csCallSite, callee, recvObj, batch))
                            || (getterInlining != GetterInlining.OFF
                                && inlinesGetterLoad(csCallSite, callee, recvObj, batch))
                            || (callee == perSiteClone
                                && inlinesClone(csCallSite, callee, recvObj, batch))) {
                        return;
                    }
                    if (counting) {
                        ++plainOffers;
                        ++firstOffers;
                    }
                    Context calleeContext = contextSelector.selectContext(
                            csCallSite, recvObj, callee);
                    // build call edge
                    CSMethod csCallee = csManager.getCSMethod(calleeContext, callee);
                    CallKind kind = CallGraphs.getCallKind(callSite);
                    // an edge already in the call graph would be a no-op
                    // when polled (processCallEdge), so it is not allocated
                    Edge<CSCallSite, CSMethod> edge = csCallSite.hasPlainEdge(kind, csCallee)
                            ? null : new Edge<>(kind, csCallSite, csCallee);
                    if (batch != null) {
                        batch.offer(recvObj, csCallee, edge);
                    }
                    if (edge != null) {
                        addCallEdge(edge);
                    }
                    // pass receiver object to *this* variable
                    if (!isIgnored(callee)) {
                        CSVar thisVar = csManager.getCSVar(calleeContext, callee.getIR().getThis());
                        receiverPassed(csCallSite, thisVar, recvObj);
                        addPointsTo(thisVar, recvObj);
                    }
                } else {
                    plugin.onUnresolvedCall(recvObj, context, callSite);
                }
            });
            if (probe != null && batch != null) {
                probe.end(batch);
            }
        }
    }

    /**
     * Takes a call to a trivial getter ({@link TrivialGetter}) as a load at
     * the call site (option {@code trivial-getters}): the call site gets one
     * plain call edge to the callee in the empty context, and the callee's
     * {@code this} variable gets no receiver object, so the callee has no
     * context of a receiver. For a getter of an instance field {@code f},
     * the receiver object {@code o} adds the load {@code o.f -> lhs} with
     * the checks of the getter's own load and return. The return passing of
     * the edge is kept: a static field or {@code null} reaches the result
     * through the callee's statements in the empty context. With object
     * sensitivity whose callee context fixes the receiver object (k-obj with
     * heap contexts of length k - 1) the result is the same as the call's;
     * otherwise it is a subset of it, as the call merges the receivers of
     * one callee context.
     *
     * @param recvObj the receiver object, null for a static call
     * @param batch   the block probe's batch of the call site, null when the
     *                probe is off; it gets the getter's edge
     * @return whether the call was taken as a load; false when the callee is
     * not a trivial getter or is ignored
     */
    private boolean inlinesGetter(CSCallSite csCallSite, JMethod callee,
                                  @Nullable CSObj recvObj,
                                  CallBlockProbe.@Nullable Batch batch) {
        if (isIgnored(callee)) {
            return false;
        }
        TrivialGetter getter = getterShapes.computeIfAbsent(callee, TrivialGetter::of);
        if (getter.form() == TrivialGetter.Form.NONE) {
            return false;
        }
        Invoke callSite = csCallSite.getCallSite();
        CSMethod csCallee = csManager.getCSMethod(contextSelector.getEmptyContext(), callee);
        CallKind kind = CallGraphs.getCallKind(callSite);
        // only the batched call site's own getter offers join its link: a
        // static getter call reached from a plugin callback inside the
        // batch keeps its stored edge
        if (callHubs && inCallBatch && recvObj != null
                && (batchLink == null || batchLink.site() == csCallSite)
                && csCallSite.isOwnPlainKind(kind)) {
            if (!csCallSite.hasPlainEdge(kind, csCallee)) {
                linkFresh(csCallSite, csCallee);
            }
        } else {
            Edge<CSCallSite, CSMethod> edge = csCallSite.hasPlainEdge(kind, csCallee)
                    ? null : new Edge<>(kind, csCallSite, csCallee);
            if (batch != null) {
                batch.offer(recvObj, csCallee, edge);
            }
            if (edge != null) {
                addCallEdge(edge);
            }
        }
        if (getter.form() == TrivialGetter.Form.INSTANCE_FIELD) {
            LoadField load = Objects.requireNonNull(getter.load());
            CSObj receiver = Objects.requireNonNull(recvObj,
                    "an instance field getter is called without a receiver");
            Var lhs = callSite.getResult();
            if (lhs != null && receiver.getObject().isFunctional()
                    && propTypes.isAllowed(lhs) && propTypes.isAllowed(load.getLValue())) {
                JField field = load.getFieldRef().resolveNullable();
                if (field != null) {
                    addRuleEdge(PluginFlows.Rule.GETTER_LOAD,
                            csManager.getInstanceField(receiver, field),
                            csManager.getCSVar(csCallSite.getContext(), lhs),
                            FlowKind.INSTANCE_LOAD);
                }
            }
        }
        return true;
    }

    /**
     * Reads the field of a call of a trivial instance field getter at the
     * call site (option {@code getter-inlining}, s118 N2), in mode
     * {@code exact} where the selector reports the callee context of the
     * receiver exact ({@link ContextSelector#isInstanceContextReceiverExact}),
     * in mode {@code all} for every receiver, where the getter is not one the
     * plugins handle ({@link #isIgnored}) and the call
     * site is a statement of its method's IR (a plugin's own call, such as
     * the {@code run()} call of {@code doPrivileged}, may hand its callee on
     * to another call). For the receiver object {@code o} of
     * {@code t = this.f; return t;}:
     * <ul>
     * <li>the call site gets a call edge to the getter in the empty context,
     * which passes no return value ({@link GetterLoadEdge});</li>
     * <li>{@code o} reaches the getter's {@code this} in the empty context,
     * so the getter's own variables get, over all contexts, the objects they
     * get without the option;</li>
     * <li>{@code o.f} flows into the call's result, with the checks of the
     * getter's own load and of the return passing.</li>
     * </ul>
     * Without the option the result in the caller's context gets {@code t}
     * of the callee context {@code c} of {@code o}, the fields of every
     * object in {@code this} of {@code c}; the selector's report makes
     * {@code o} the only one, so every points-to set outside the getter (in
     * every context), every context-insensitive points-to set, call edge
     * and reachable method stays the same. The getter's CS methods, its CS
     * variables and the CS call edges into it change: one in the empty
     * context instead of one per callee context. In mode {@code all} the
     * context {@code c} may hold more receivers than {@code o}: the call's
     * result then gets only the fields of its own receivers, a subset of what
     * it gets without the option that still holds every real result
     * ({@link GetterInlining#ALL}), so points-to sets, call edges and
     * reachable methods can only shrink.
     *
     * @param recvObj the receiver object
     * @param batch   the block probe's batch of the call site, null when the
     *                probe is off; it gets the getter's edge
     * @return whether the call was taken as a load
     */
    private boolean inlinesGetterLoad(CSCallSite csCallSite, JMethod callee, CSObj recvObj,
                                      CallBlockProbe.@Nullable Batch batch) {
        if (isIgnored(callee) || !recvObj.getObject().isFunctional()) {
            return false;
        }
        TrivialGetter getter = getterShapes.computeIfAbsent(callee, TrivialGetter::of);
        if (getter.form() != TrivialGetter.Form.INSTANCE_FIELD) {
            return false;
        }
        Invoke callSite = csCallSite.getCallSite();
        if (!isOwnStmt(callSite)
                || (getterInlining == GetterInlining.EXACT
                    && !contextSelector.isInstanceContextReceiverExact(
                            csCallSite, recvObj, callee))) {
            return false;
        }
        CSMethod csCallee = csManager.getCSMethod(contextSelector.getEmptyContext(), callee);
        if (mergeOrigins != null) {
            mergeOrigins.getterOffer(lastGetterSite == csCallSite && lastGetter == csCallee);
            lastGetterSite = csCallSite;
            lastGetter = csCallee;
        }
        ReceiverRuns runs = receiverRuns;
        CSVar thisVar = runs == null ? null : runs.offeredGetter(csCallee);
        if (thisVar == null) {
            CallKind kind = CallGraphs.getCallKind(callSite);
            Edge<CSCallSite, CSMethod> edge = csCallSite.hasPlainEdge(kind, csCallee)
                    ? null : new GetterLoadEdge(kind, csCallSite, csCallee);
            if (batch != null) {
                batch.offer(recvObj, csCallee, edge);
            }
            if (edge != null) {
                addCallEdge(edge);
            }
            thisVar = csManager.getCSVar(csCallee.getContext(), callee.getIR().getThis());
            if (runs != null) {
                runs.offerGetter(csCallee, thisVar);
            }
        }
        // else the same getter's edge is linked already or still pending
        addReceiver(csCallSite, thisVar, recvObj);
        LoadField load = Objects.requireNonNull(getter.load());
        Var lhs = callSite.getResult();
        if (lhs != null && propTypes.isAllowed(lhs) && propTypes.isAllowed(load.getLValue())) {
            JField field = load.getFieldRef().resolveNullable();
            if (field != null) {
                addRuleEdge(PluginFlows.Rule.GETTER_LOAD,
                        csManager.getInstanceField(recvObj, field),
                        csManager.getCSVar(csCallSite.getContext(), lhs),
                        FlowKind.INSTANCE_LOAD);
            }
        }
        return true;
    }

    /**
     * Gives the result of a call of {@code Object.clone()} at the call site
     * (option {@code copies-per-call-site}) for a functional receiver object
     * {@code o}, where the call site is a statement of its method's IR:
     * <ul>
     * <li>the call site gets its call edge to {@code clone()} in the context
     * the selector chooses, which passes no return value
     * ({@link GetterLoadEdge}), and {@code o} reaches the callee's
     * {@code this}, so the callee's variables keep what they get without
     * the option;</li>
     * <li>for an array of references, the call's result in the caller's
     * context gets a new array of {@code o}'s type, one per call site and
     * context ({@code ArrayCloneCopy}), whose elements get every element of
     * {@code o} (JLS 10.7: the clone of an array is a new array with the same
     * elements);</li>
     * <li>for any other object, the result gets {@code o} itself, which the
     * native model of {@code clone()} returns; so does a merged array object
     * of option {@code reflective-array-merge}, which the result takes by
     * {@link MergedArrayObjs#admits} (a copy of its declared {@code Object[]}
     * would fail the casts its members pass). Option
     * {@code clone-checks-cloneable} refuses what is not {@code Cloneable}
     * ({@link CloneChecks}).</li>
     * </ul>
     * Without the option the native model returns its {@code this}, which in
     * a shared callee context holds the receivers of every call site, and a
     * store into a clone writes into the cloned array. With it a call's
     * result gets only copies of its own receivers, and a store into the copy
     * stays there: every element a real clone holds is still in the copy.
     * A {@code clone()} that the scope ignores ({@link #isIgnored}: the
     * gate's {@code analysed-libraries}, {@code only-app}) is not taken: its
     * call stays an edge through which nothing flows, as without the option
     * (px/s119 fx39: the medium gate ignores {@code java/lang/}, so taking
     * it there added flows the off mode cannot have at that scope).
     *
     * @return whether the call was taken at the call site
     */
    private boolean inlinesClone(CSCallSite csCallSite, JMethod callee, CSObj recvObj,
                                 CallBlockProbe.@Nullable Batch batch) {
        Obj obj = recvObj.getObject();
        Invoke callSite = csCallSite.getCallSite();
        if (isIgnored(callee)) {
            return false;
        }
        boolean admitted = cloneChecks == null || cloneChecks.admits(csCallSite, obj);
        if (!isOwnStmt(callSite)) {
            return false;
        }
        CSMethod csCallee = csManager.getCSMethod(
                contextSelector.selectContext(csCallSite, recvObj, callee), callee);
        CallKind kind = CallGraphs.getCallKind(callSite);
        Edge<CSCallSite, CSMethod> edge = csCallSite.hasPlainEdge(kind, csCallee)
                ? null : new GetterLoadEdge(kind, csCallSite, csCallee);
        if (batch != null) {
            batch.offer(recvObj, csCallee, edge);
        }
        if (edge != null) {
            addCallEdge(edge);
        }
        addReceiver(csCallSite,
                csManager.getCSVar(csCallee.getContext(), callee.getIR().getThis()), recvObj);
        Var lhs = callSite.getResult();
        // a merged array object (option reflective-array-merge) is checked by
        // its own rule, and its clone is itself: a copy of its declared
        // Object[] would fail the casts its members pass
        boolean merged = MergedArrayObjs.isMerged(obj);
        if (lhs == null || !propTypes.isAllowed(lhs)
                || !MergedArrayObjs.isSubtype(typeSystem, lhs.getType(), obj)
                || !admitted) {
            return true;
        }
        Context context = csCallSite.getContext();
        if (!merged && obj.isFunctional() && obj.getType() instanceof ArrayType arrayType
                && arrayType.elementType() instanceof ReferenceType) {
            Obj copy = heapModel.getMockObj(CLONE_COPY_DESC, callSite, arrayType,
                    callSite.getContainer());
            CSObj csCopy = csManager.getCSObj(context, copy);
            addRulePointsTo(PluginFlows.Rule.CLONE, csManager.getCSVar(context, lhs), csCopy);
            addRuleEdge(PluginFlows.Rule.CLONE,
                    csManager.getArrayIndex(recvObj), csManager.getArrayIndex(csCopy),
                    FlowKind.OTHER);
        } else {
            addRulePointsTo(PluginFlows.Rule.CLONE, csManager.getCSVar(context, lhs), recvObj);
        }
        return true;
    }

    /**
     * @return whether {@code invoke} is the statement of its method's IR at
     * its index
     */
    private static boolean isOwnStmt(Invoke invoke) {
        return isOwnStmt(invoke, invoke.getContainer());
    }

    /**
     * @return whether {@code stmt} is the statement of the IR of
     * {@code method} at its index
     */
    private static boolean isOwnStmt(Stmt stmt, JMethod method) {
        List<Stmt> stmts = method.getIR().getStmts();
        int index = stmt.getIndex();
        return index >= 0 && index < stmts.size() && stmts.get(index) == stmt;
    }

    // ---------- option pfg-plugin-flows: what a statement does not tell ----------

    /**
     * Until {@link #atNoStmt}, the edges added are those of {@code stmt},
     * which a reader of the bodies knows unless it stands in none.
     */
    private void atStmt(Stmt stmt, JMethod method) {
        if (pluginFlows != null) {
            pluginFlows.atStmt(stmt, isOwnStmt(stmt, method));
        }
    }

    private void atNoStmt() {
        if (pluginFlows != null) {
            pluginFlows.atNoStmt();
        }
    }

    /**
     * Keeps a receiver passed to {@code this} by a call that stands in no
     * body.
     */
    private void receiverPassed(CSCallSite csCallSite, CSVar thisVar, CSObj recvObj) {
        if (pluginFlows != null && !isOwnStmt(csCallSite.getCallSite())) {
            pluginFlows.receiverPassed(csCallSite.getCallSite(), thisVar, recvObj);
        }
    }

    /**
     * Runs {@code adds}, whose edges the solver adds by {@code rule}.
     */
    private void byRule(PluginFlows.Rule rule, Runnable adds) {
        if (pluginFlows == null) {
            adds.run();
        } else {
            pluginFlows.byRule(rule, adds);
        }
    }

    private void addRuleEdge(PluginFlows.Rule rule, Pointer source, Pointer target,
                             FlowKind kind) {
        if (pluginFlows == null) {
            addPFGEdge(source, target, kind);
        } else {
            pluginFlows.byRule(rule, () -> addPFGEdge(source, target, kind));
        }
    }

    private void addRulePointsTo(PluginFlows.Rule rule, Pointer pointer, CSObj obj) {
        if (pluginFlows != null) {
            pluginFlows.objectAdded(rule, pointer, obj);
        }
        addPointsTo(pointer, obj);
    }

    /**
     * Processes a polled {@link GetterLoadEdge} as {@link #processCallEdge}
     * does its plain edge, without the return passing: the getter takes no
     * arguments, and the call reads the field itself
     * ({@link #inlinesGetterLoad}). The call graph stores and the plugins
     * get the plain edge.
     */
    private void processGetterLoadEdge(GetterLoadEdge getterLoad) {
        Edge<CSCallSite, CSMethod> edge = getterLoad.plain();
        if (callGraph.addEdge(edge)) {
            ++csCallEdges;
            if (blockProbe != null) {
                blockProbe.edgeAdded(getterLoad);
            }
            addCSMethod(edge.getCallee());
            if (blockProbe != null) {
                blockProbe.edgePolled(getterLoad, 0, 0);
            }
            plugin.onNewCallEdge(edge);
        } else if (blockProbe != null) {
            blockProbe.edgePolled(getterLoad, 0, 0);
        }
    }

    private void processCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (edge instanceof GetterLoadEdge getterLoad) {
            processGetterLoadEdge(getterLoad);
            return;
        }
        if (callGraph.addEdge(edge)) {
            ++csCallEdges;
            if (blockProbe != null) {
                blockProbe.edgeAdded(edge);
            }
            // the PFG edges this call edge adds, for the block probe
            int argEdges = 0;
            int returnEdges = 0;
            // process new call edge
            CSMethod csCallee = edge.getCallee();
            addCSMethod(csCallee);
            if (edge.getKind() != CallKind.OTHER
                    && !isIgnored(csCallee.getMethod())) {
                Context callerCtx = edge.getCallSite().getContext();
                Invoke callSite = edge.getCallSite().getCallSite();
                atStmt(callSite, callSite.getContainer());
                Context calleeCtx = csCallee.getContext();
                JMethod callee = csCallee.getMethod();
                InvokeExp invokeExp = callSite.getInvokeExp();
                // pass arguments to parameters
                int argCount = invokeExp.getArgCount();
                int paramCount = callee.getParamCount();
                if (argCount == paramCount) {
                    Transfer[] filters = argumentFiltersOf(callSite);
                    for (int i = 0; i < argCount; ++i) {
                        Var arg = invokeExp.getArg(i);
                        if (propTypes.isAllowed(arg)) {
                            Var param = callee.getIR().getParam(i);
                            CSVar argVar = csManager.getCSVar(callerCtx, arg);
                            CSVar paramVar = csManager.getCSVar(calleeCtx, param);
                            addArgumentEdge(callSite, i, argVar, paramVar,
                                    filters == null ? null : filters[i]);
                            ++argEdges;
                        }
                    }
                } else {
                    // A call site to a signature-polymorphic method (JLS 15.12.3),
                    // e.g., MethodHandle.linkToStatic, may have more arguments
                    // than the declared parameters of the resolved method, which
                    // declares a single varargs parameter (Object...). The declared
                    // parameters are fictitious for such methods, thus we skip
                    // parameter passing for these calls.
                    logger.debug("Skip parameter passing from {} to {}:"
                            + " {} arguments vs. {} parameters",
                            callSite, callee, argCount, paramCount);
                }
                // pass results to LHS variable
                Var lhs = callSite.getResult();
                if (lhs != null && propTypes.isAllowed(lhs)
                        && !holdsReturn(edge.getCallSite(), callee)) {
                    CSVar csLHS = csManager.getCSVar(callerCtx, lhs);
                    int passed = passExactCalls
                            ? passedParam(edge.getKind(), callSite, callee) : IdentityReturns.NONE;
                    if (passed != IdentityReturns.NONE) {
                        addPassedEdge(callerCtx, callSite, passed, csLHS);
                        ++returnEdges;
                    } else {
                        for (Var ret : callee.getIR().getReturnVars()) {
                            if (propTypes.isAllowed(ret)) {
                                CSVar csRet = csManager.getCSVar(calleeCtx, ret);
                                addPFGEdge(csRet, csLHS, FlowKind.RETURN);
                                ++returnEdges;
                            }
                        }
                    }
                }
                atNoStmt();
            }
            if (blockProbe != null) {
                blockProbe.edgePolled(edge, argEdges, returnEdges);
            }
            plugin.onNewCallEdge(edge);
        } else if (blockProbe != null) {
            blockProbe.edgePolled(edge, 0, 0);
        }
    }

    /**
     * Option {@code identity-call-passthrough} (px/s118 cx2): whether a
     * regular call edge from {@code callSite} into {@code callee} passes
     * argument {@code i} at the caller's context to the call's result
     * instead of the callee's return. The edge itself, the callee's
     * analysis and the arguments into its parameters stay as they are.
     * <p>
     * Soundness: {@code callee} returns its parameter {@code i} unchanged
     * ({@link IdentityReturns#paramOf}), so an execution of this call that
     * runs {@code callee} and returns gives the value this call passed as
     * argument {@code i}. The arguments are passed by position (the counts
     * match, the edge is no {@link CallKind#OTHER} edge of a plugin), and
     * the analysis models that value by the argument's points-to set at
     * the caller's context, the same set it passes into the parameter for
     * this edge. The callee's return also holds the arguments of every
     * other call into the callee's context, none of which this call can
     * return; those are the facts the option leaves out. Each call edge is
     * taken alone, so a call site whose targets mix identities and other
     * methods gets the argument from the identities and the returns of the
     * others, and a virtual call site needs no exact target. Left as they
     * are: an argument with a filter ({@link ArgumentFilters}: the
     * parameter does not get the whole argument), an argument or parameter
     * of a type that is not propagated, and with {@code exact} the virtual
     * and interface calls.
     *
     * @return {@code i}, or {@link IdentityReturns#RECEIVER} for the
     * receiver (option {@code identity-call-receiver}), or
     * {@link IdentityReturns#NONE} when the edge passes the callee's return
     */
    private int passedParam(CallKind kind, Invoke callSite, JMethod callee) {
        boolean on = switch (kind) {
            case STATIC, SPECIAL -> passExactCalls;
            case VIRTUAL, INTERFACE -> passVirtualCalls;
            default -> false;
        };
        InvokeExp invokeExp = callSite.getInvokeExp();
        if (!on || invokeExp.getArgCount() != callee.getParamCount()) {
            return IdentityReturns.NONE;
        }
        int i = identityParams.computeIfAbsent(callee, this::identityParam);
        if (i < 0 && passReceivers && returnsReceiver(invokeExp, callSite, callee)) {
            return IdentityReturns.RECEIVER;
        }
        if (i < 0 || !propTypes.isAllowed(callee.getIR().getParam(i))
                || !propTypes.isAllowed(invokeExp.getArg(i))) {
            return IdentityReturns.NONE;
        }
        Transfer[] filters = argumentFiltersOf(callSite);
        return filters != null && filters[i] != null ? IdentityReturns.NONE : i;
    }

    /**
     * @return the parameter that {@code callee} returns unchanged, with
     * option {@code identity-call-or-null} also the one it returns unless it
     * returns null: null is no object, so the argument still stands for all
     * that the call gives back. Else {@link IdentityReturns#NONE}
     */
    private int identityParam(JMethod callee) {
        int i = IdentityReturns.paramOf(callee);
        return i == IdentityReturns.NONE && passOrNull
                ? IdentityReturns.paramOrNullOf(callee) : i;
    }

    /**
     * Option {@code identity-call-receiver}: as {@link #passedParam}, for a
     * callee that gives back its receiver. The call names {@code callee} and
     * no class overrides it, so each receiver of its class is given back.
     */
    private boolean returnsReceiver(InvokeExp invokeExp, Invoke callSite, JMethod callee) {
        return invokeExp instanceof InvokeInstanceExp instanceExp
                && callee.equals(callSite.getMethodRef().resolveNullable())
                && receiverReturns.computeIfAbsent(callee, IdentityReturns::isReceiver)
                && propTypes.isAllowed(instanceExp.getBase());
    }

    /**
     * Passes what a call gives back unchanged ({@link #passedParam}) to its
     * result {@code csLHS}: an argument, or the receiver as far as its type
     * is the callee's class.
     */
    private void addPassedEdge(Context context, Invoke invoke, int passed, CSVar csLHS) {
        InvokeExp invokeExp = invoke.getInvokeExp();
        if (passed == IdentityReturns.RECEIVER) {
            byRule(PluginFlows.Rule.PASSED_ARGUMENT, () -> addPFGEdge(
                    csManager.getCSVar(context, ((InvokeInstanceExp) invokeExp).getBase()),
                    csLHS, FlowKind.RETURN,
                    invoke.getMethodRef().resolve().getDeclaringClass().getType()));
        } else {
            addRuleEdge(PluginFlows.Rule.PASSED_ARGUMENT,
                    csManager.getCSVar(context, invokeExp.getArg(passed)),
                    csLHS, FlowKind.RETURN);
        }
    }

    @Override
    public int lambdaIdentityParam(JMethod callee) {
        return passLambdaCalls
                ? identityParams.computeIfAbsent(callee, this::identityParam)
                : IdentityReturns.NONE;
    }

    @Override
    public @Nullable JField lambdaGetterField(JMethod callee) {
        if (getterInlining != GetterInlining.ALL_LAMBDA || isIgnored(callee)) {
            return null;
        }
        TrivialGetter getter = getterShapes.computeIfAbsent(callee, TrivialGetter::of);
        if (getter.form() != TrivialGetter.Form.INSTANCE_FIELD) {
            return null;
        }
        LoadField load = Objects.requireNonNull(getter.load());
        // a loaded variable that holds no object passes nothing through the
        // getter's return either
        return propTypes.isAllowed(load.getLValue())
                ? load.getFieldRef().resolveNullable() : null;
    }

    private boolean isIgnored(JMethod method) {
        return ignoredMethods.contains(method) ||
                onlyApp && !method.isApplication();
    }

    /**
     * Processes new reachable methods.
     */
    private void processNewMethod(JMethod method) {
        if (reachableMethods.add(method)) {
            // the callbacks may lead to another new method
            JMethod before = newMethod;
            newMethod = method;
            plugin.onNewMethod(method);
            method.getIR().forEach(stmt -> plugin.onNewStmt(stmt, method));
            if (serviceUses != null) {
                method.getIR().stmts().filter(ServiceUses::mayAddUses).findAny()
                        .ifPresent(stmt -> openServiceUses(method + ": " + stmt));
            }
            newMethod = before;
        }
    }

    private class StmtProcessor {

        /**
         * Information shared by all visitors.
         */
        private final Map<NewMultiArray, Obj[]> newArrays = Maps.newMap();

        private final Map<New, Invoke> registerInvokes = Maps.newMap();

        private final JMethod finalize = Objects.requireNonNull(
                hierarchy.getJREMethod(FINALIZE));

        private final MethodRef finalizeRef = finalize.getRef();

        private final MethodRef registerRef = Objects.requireNonNull(
                hierarchy.getJREMethod(FINALIZER_REGISTER)).getRef();

        /**
         * Processes given Stmts in given CSMethod.
         */
        private void process(CSMethod csMethod, Collection<Stmt> stmts) {
            StmtVisitor<Void> visitor = new Visitor(csMethod);
            stmts.forEach(stmt -> stmt.accept(visitor));
        }

        /**
         * Visitor that contains actual processing logics.
         */
        private class Visitor implements StmtVisitor<Void> {

            private final CSMethod csMethod;

            private final Context context;

            private Visitor(CSMethod csMethod) {
                this.csMethod = csMethod;
                this.context = csMethod.getContext();
            }

            @Override
            public Void visit(New stmt) {
                // obtain context-sensitive heap object
                NewExp rvalue = stmt.getRValue();
                Obj obj = heapModel.getObj(stmt);
                Context heapContext = contextSelector.selectHeapContext(csMethod, obj);
                addVarPointsTo(context, stmt.getLValue(), heapContext, obj);
                if (rvalue instanceof NewMultiArray) {
                    processNewMultiArray(stmt, heapContext, obj);
                }
                if (isRegisteredForFinalization(rvalue)) {
                    processFinalizer(stmt);
                }
                return null;
            }

            private void processNewMultiArray(
                    New allocSite, Context arrayContext, Obj array) {
                NewMultiArray newMultiArray = (NewMultiArray) allocSite.getRValue();
                Obj[] arrays = newArrays.computeIfAbsent(newMultiArray, nma -> {
                    ArrayType type = nma.getType();
                    Obj[] newArrays = new MockObj[nma.getLengthCount() - 1];
                    for (int i = 1; i < nma.getLengthCount(); ++i) {
                        type = (ArrayType) type.elementType();
                        newArrays[i - 1] = heapModel.getMockObj(MULTI_ARRAY_DESC,
                                allocSite, type, allocSite.getContainer());
                    }
                    return newArrays;
                });
                for (Obj newArray : arrays) {
                    Context elemContext = contextSelector
                            .selectHeapContext(csMethod, newArray);
                    CSObj arrayObj = csManager.getCSObj(arrayContext, array);
                    ArrayIndex arrayIndex = csManager.getArrayIndex(arrayObj);
                    addRulePointsTo(PluginFlows.Rule.INNER_ARRAY, arrayIndex,
                            csManager.getCSObj(elemContext, newArray));
                    array = newArray;
                    arrayContext = elemContext;
                }
            }

            /**
             * HotSpot decides once per class, when it loads the class: the
             * {@code finalize()} an object of the class would run counts,
             * declared or inherited, and an empty one registers nothing, also
             * below a superclass whose own is not empty.
             */
            private boolean isRegisteredForFinalization(NewExp newExp) {
                JMethod finalizer = hierarchy.dispatch(newExp.getType(), finalizeRef);
                return !finalize.equals(finalizer)
                        && !(emptyFinalizersUnregistered && isEmpty(finalizer));
            }

            /**
             * @return true if the code of {@code method} is the one
             * instruction {@code return}. Any other instruction before it
             * makes the method not empty for HotSpot, even one that does
             * nothing, so the place of the {@code return} is asked as well; a
             * body that comes from no class file has none and is not empty.
             */
            private static boolean isEmpty(@Nullable JMethod method) {
                if (method == null || method.isAbstract() || method.isNative()) {
                    return false;
                }
                List<Stmt> stmts = method.getIR().getStmts();
                return stmts.size() == 1
                        && stmts.get(0) instanceof Return
                        && stmts.get(0).getBytecodeIndex() == 0;
            }

            /**
             * Call Finalizer.register() at allocation sites of objects
             * which override Object.finalize() method (but see
             * {@link #isRegisteredForFinalization}).
             * NOTE: finalize() has been deprecated since Java 9, and
             * will eventually be removed.
             */
            private void processFinalizer(New stmt) {
                Invoke registerInvoke = registerInvokes.computeIfAbsent(stmt, s -> {
                    InvokeStatic callSite = new InvokeStatic(registerRef,
                            Collections.singletonList(s.getLValue()));
                    Invoke invoke = new Invoke(csMethod.getMethod(), callSite);
                    invoke.setLineNumber(stmt.getLineNumber());
                    return invoke;
                });
                processInvokeStatic(registerInvoke);
            }

            private void processInvokeStatic(Invoke callSite) {
                JMethod callee = CallGraphs.resolveCallee(null, callSite);
                if (callee != null) {
                    CSCallSite csCallSite = csManager.getCSCallSite(context, callSite);
                    // a static call is no class of the block probe
                    if (trivialGetters && inlinesGetter(csCallSite, callee, null, null)) {
                        return;
                    }
                    Context calleeCtx = contextSelector.selectContext(csCallSite, callee);
                    CSMethod csCallee = csManager.getCSMethod(calleeCtx, callee);
                    addCallEdge(new Edge<>(CallKind.STATIC, csCallSite, csCallee));
                }
            }

            @Override
            public Void visit(AssignLiteral stmt) {
                Literal literal = stmt.getRValue();
                Type type = literal.getType();
                if (type instanceof ClassType) {
                    // here we only generate objects of ClassType
                    Obj obj = heapModel.getConstantObj((ReferenceLiteral) literal);
                    Context heapContext = contextSelector
                            .selectHeapContext(csMethod, obj);
                    addVarPointsTo(context, stmt.getLValue(), heapContext, obj);
                }
                return null;
            }

            @Override
            public Void visit(Copy stmt) {
                Var rvalue = stmt.getRValue();
                if (propTypes.isAllowed(rvalue)) {
                    CSVar from = csManager.getCSVar(context, rvalue);
                    CSVar to = csManager.getCSVar(context, stmt.getLValue());
                    Transfer tested = testedCopies == null ? null : testedCopies.transferOf(stmt);
                    if (tested == null) {
                        addPFGEdge(from, to, FlowKind.LOCAL_ASSIGN);
                    } else {
                        addPFGEdge(from, to, FlowKind.LOCAL_ASSIGN, tested);
                    }
                }
                return null;
            }

            @Override
            public Void visit(Phi stmt) {
                PhiExp rvalue = stmt.getRValue();
                if (propTypes.isAllowed(rvalue)) {
                    CSVar to = csManager.getCSVar(context, stmt.getLValue());
                    rvalue.getSourceAndVar().forEach(pair -> {
                        CSVar from = csManager.getCSVar(context, pair.second());
                        addPFGEdge(from, to, FlowKind.LOCAL_ASSIGN);
                    });
                }
                return null;
            }

            @Override
            public Void visit(Cast stmt) {
                CastExp cast = stmt.getRValue();
                if (propTypes.isAllowed(cast.getValue())) {
                    CSVar from = csManager.getCSVar(context, cast.getValue());
                    CSVar to = csManager.getCSVar(context, stmt.getLValue());
                    addPFGEdge(new PointerFlowEdge(
                            FlowKind.CAST, from, to),
                            cast.getType());
                }
                return null;
            }

            /**
             * Processes static load.
             */
            @Override
            public Void visit(LoadField stmt) {
                if (stmt.isStatic() && propTypes.isAllowed(stmt.getRValue())) {
                    JField field = stmt.getFieldRef().resolveNullable();
                    if (field != null) {
                        StaticField sfield = csManager.getStaticField(field);
                        CSVar to = csManager.getCSVar(context, stmt.getLValue());
                        addPFGEdge(sfield, to, FlowKind.STATIC_LOAD);
                    }
                }
                return null;
            }

            /**
             * Processes static store.
             */
            @Override
            public Void visit(StoreField stmt) {
                if (stmt.isStatic() && propTypes.isAllowed(stmt.getRValue())) {
                    JField field = stmt.getFieldRef().resolveNullable();
                    if (field != null) {
                        StaticField sfield = csManager.getStaticField(field);
                        CSVar from = csManager.getCSVar(context, stmt.getRValue());
                        addStoreEdge(from, sfield, FlowKind.STATIC_STORE,
                                classTests == null ? null : classTests.transferOf(stmt));
                    }
                }
                return null;
            }

            /**
             * Processes static invocation.
             */
            @Override
            public Void visit(Invoke stmt) {
                if (stmt.isStatic()) {
                    processInvokeStatic(stmt);
                }
                return null;
            }
        }
    }

    // ---------- solver logic ends ----------

    @Override
    public void addPointsTo(Pointer pointer, PointsToSet pts) {
        if (pluginFlows != null) {
            pluginFlows.objectsAdded(pointer, pts);
        }
        if (fieldWriters != null) {
            fieldWriters.offerDirect(pointer, pts);
        }
        if (arrayWriters != null) {
            arrayWriters.offerDirect(pointer, pts);
        }
        if (poolOrigins != null) {
            poolOrigins.offerDirect(pointer, pts);
        }
        if (memberDoors != null) {
            memberDoors.offerDirect(pointer, pts);
        }
        addEntry(pointer, pts);
    }

    /**
     * {@link #addPointsTo(Pointer, PointsToSet)} without the direct add of
     * the writer table: for the flows of an edge, which the caller offers
     * to it with the edge.
     */
    private void addEntry(Pointer pointer, PointsToSet pts) {
        checkAcceptsWork();
        if (counting) {
            ++addsByOrigin[addOrigin];
        }
        if (mergeOrigins != null) {
            long merged = workList.mergedEntries();
            long unchanged = workList.mergesUnchanged();
            workList.addEntry(entryPointer(pointer), pts);
            recordOrigin(mergeOrigins, addOrigin, pointer, pts, merged, unchanged);
            return;
        }
        workList.addEntry(entryPointer(pointer), pts);
    }

    /**
     * Counts an add in {@code origins}, given the work list's merges and
     * unchanged merges before it.
     */
    private void recordOrigin(MergeOrigins origins, int origin, Pointer pointer, PointsToSet pts,
                              long merged, long unchanged) {
        origins.record(origin, pointer.getPointsToSet(), pts,
                workList.mergedEntries() - merged, workList.mergesUnchanged() - unchanged);
    }

    @Override
    public boolean addPointsToAgain(Pointer pointer, PointsToSet pts) {
        checkAcceptsWork();
        if (fieldWriters != null) {
            fieldWriters.offerDirect(pointer, pts);
        }
        if (arrayWriters != null) {
            arrayWriters.offerDirect(pointer, pts);
        }
        if (poolOrigins != null) {
            poolOrigins.offerDirect(pointer, pts);
        }
        if (memberDoors != null) {
            memberDoors.offerDirect(pointer, pts);
        }
        if (counting) {
            ++addsByOrigin[addOrigin];
        }
        if (mergeOrigins != null) {
            long merged = workList.mergedEntries();
            long unchanged = workList.mergesUnchanged();
            boolean spared = workList.addEntryAgain(entryPointer(pointer), pts);
            recordOrigin(mergeOrigins, ORIGIN_AGAIN, pointer, pts, merged, unchanged);
            return spared;
        }
        return workList.addEntryAgain(entryPointer(pointer), pts);
    }

    /**
     * {@link #addEntry(Pointer, PointsToSet)} counted under {@code origin}
     * when the counters are kept: the flow of {@code edge} (null for an
     * edge kept without an edge object) from {@code source}, offered to the
     * writer table first.
     */
    private void addPointsToFrom(int origin, @Nullable PointerFlowEdge edge, Pointer source,
                                 Pointer pointer, PointsToSet pts) {
        if (fieldWriters != null) {
            fieldWriters.offerEdge(edge, source, pointer, pts);
        }
        if (arrayWriters != null) {
            arrayWriters.offerEdge(edge, source, pointer, pts);
        }
        if (poolOrigins != null) {
            poolOrigins.offerEdge(edge, source, pointer, pts);
        }
        if (!counting) {
            addEntry(pointer, pts);
            return;
        }
        int saved = addOrigin;
        addOrigin = origin;
        try {
            addEntry(pointer, pts);
        } finally {
            addOrigin = saved;
        }
    }

    /**
     * {@link #addPointsTo(Pointer, PointsToSet)} for one out-edge of a
     * propagation. The result of {@link Identity} (the delta) and of a
     * {@link TypeFilter} (a new set, or the delta) is not changed before
     * the propagation ends, so its new entries may share one stored
     * delta; another transfer's result might be a set it reuses.
     *
     * @param edge   the edge, null for an edge kept without an edge object
     * @param source the pointer that propagates
     */
    private void addFanOutPointsTo(@Nullable PointerFlowEdge edge, Pointer source,
                                   Pointer target, Transfer transfer, PointsToSet pts) {
        if (transfer == Identity.INSTANCE || transfer.getClass() == TypeFilter.class) {
            if (fieldWriters != null) {
                fieldWriters.offerEdge(edge, source, target, pts);
            }
            if (arrayWriters != null) {
                arrayWriters.offerEdge(edge, source, target, pts);
            }
            if (poolOrigins != null) {
                poolOrigins.offerEdge(edge, source, target, pts);
            }
            checkAcceptsWork();
            if (counting) {
                ++addsByOrigin[ORIGIN_FAN_OUT];
            }
            if (mergeOrigins != null) {
                long merged = workList.mergedEntries();
                long unchanged = workList.mergesUnchanged();
                workList.addFanOutEntry(entryPointer(target), pts);
                recordOrigin(mergeOrigins, ORIGIN_FAN_OUT, target, pts, merged, unchanged);
                return;
            }
            workList.addFanOutEntry(entryPointer(target), pts);
        } else {
            addPointsToFrom(ORIGIN_FAN_OUT, edge, source, target, pts);
        }
    }

    /**
     * @return the pointer whose work list entry takes the work of
     * {@code pointer}: with option {@code pfg-cycle-collapse} the
     * representative of its group (see {@link CycleCollapse}), else the
     * pointer itself
     */
    private Pointer entryPointer(Pointer pointer) {
        CycleCollapse groups = collapse;
        return groups == null ? pointer : groups.entryOf(pointer);
    }

    /**
     * @throws IllegalStateException if {@link #releaseSolverState()} ran:
     *                               the solver would never process new work
     */
    private void checkAcceptsWork() {
        if (solverStateReleased) {
            throw new IllegalStateException("the solver state was released"
                    + " after the fixed point; new work would never be processed");
        }
    }

    @Override
    public void setObjectGuard(Predicate<CSObj> guard) {
        if (objectGuard != null) {
            throw new IllegalStateException("the object guard is set already");
        }
        objectGuard = guard;
    }

    @Override
    public void addPointsTo(Pointer pointer, CSObj csObj) {
        checkAcceptsWork();
        if (objectGuard != null && !objectGuard.test(csObj)) {
            return;
        }
        PointsToSet pts = makePointsToSet();
        pts.addObject(csObj);
        addPointsTo(pointer, pts);
    }

    @Override
    public void addPointsTo(Pointer pointer, Context heapContext, Obj obj) {
        checkAcceptsWork();
        addPointsTo(pointer, csManager.getCSObj(heapContext, obj));
    }

    @Override
    public void addObjectsTo(Pointer pointer, Collection<CSObj> objects) {
        checkAcceptsWork();
        PointsToSet pts = makePointsToSet();
        for (CSObj csObj : objects) {
            if (objectGuard == null || objectGuard.test(csObj)) {
                pts.addObject(csObj);
            }
        }
        if (!pts.isEmpty()) {
            addPointsTo(pointer, pts);
        }
    }

    @Override
    public void addVarPointsTo(Context context, Var var, PointsToSet pts) {
        checkAcceptsWork();
        addPointsTo(csManager.getCSVar(context, var), pts);
    }

    @Override
    public void addVarPointsTo(Context context, Var var, CSObj csObj) {
        checkAcceptsWork();
        addPointsTo(csManager.getCSVar(context, var), csObj);
    }

    @Override
    public void addVarPointsTo(Context context, Var var, Context heapContext, Obj obj) {
        checkAcceptsWork();
        addPointsTo(csManager.getCSVar(context, var), heapContext, obj);
    }

    @Override
    public void addPointerFilter(Pointer pointer, Predicate<CSObj> filter) {
        // a pointer with filters never joins a group (CycleCollapse), but a
        // group member would get the objects of the others unfiltered
        if (collapse != null && collapse.groupOf(pointer) != 0) {
            throw new IllegalStateException("pfg-cycle-collapse: a pointer filter on the"
                    + " grouped pointer " + pointer);
        }
        pointer.addFilter(filter);
    }

    @Override
    public boolean isNarrowedByItsCast(Var var) {
        return castOperandFilter != null && castOperandFilter.isOperand(var);
    }

    /**
     * {@inheritDoc}
     * <p>
     * The type filter's result on the points-to set of the source is shared
     * through {@link #filteredSets} by the new edges from the source that
     * are guarded by the same type while that set does not change (one args
     * relay of a reflective call and the parameters of its many callees).
     */
    @Override
    public void addPFGEdge(PointerFlowEdge edge, Type type) {
        checkAcceptsWork();
        TypeFilter filter = typeFilterOf(type);
        // a parameter is never an operand
        if (castOperandFilter != null && edge.kind() != FlowKind.PARAMETER_PASSING) {
            // a type filter stays one
            filter = (TypeFilter) castOperandFilter.transferOf(edge, filter);
        }
        addFilteredEdge(edge, filter);
    }

    /**
     * Adds the edge with the transfer to the pointer flow graph, the one
     * way the solver adds edges and transfers to it. With the option
     * {@code pfg-cycle-collapse}, tells the groups the transfer offered to
     * the target, and that the out edges of the
     * source changed (one read of the group table) if the graph took the
     * transfer: a null result adds no entry and no transfer (at most a kind
     * or an edge object for an entry that held the same transfer).
     *
     * @return what {@link PointerFlowGraph#addEdge(PointerFlowEdge, Transfer)}
     * returns
     */
    private @Nullable PointerFlowEdge addToPFG(PointerFlowEdge edge, Transfer transfer) {
        PointerFlowEdge added = pointerFlowGraph.addEdge(edge, transfer);
        if (pluginFlows != null && added != null) {
            pluginFlows.edgeAdded(edge, transfer);
        }
        if (returnGate != null && added != null
                && (edge.target() instanceof InstanceField || edge.target() instanceof StaticField)) {
            returnGate.fieldEdgeAdded(edge);
        }
        if (fieldWriters != null && added != null) {
            fieldWriters.edgeAdded(edge);
        }
        if (arrayWriters != null && added != null) {
            arrayWriters.edgeAdded(edge);
        }
        if (poolOrigins != null && added != null) {
            poolOrigins.edgeAdded(edge);
        }
        CycleCollapse groups = collapse;
        if (groups != null) {
            groups.transferOffered(edge.target(), transfer);
            if (added != null) {
                groups.outEdgesChanged(edge.source(), added, transfer);
            }
        }
        return added;
    }

    /**
     * Adds an edge with a filter of {@link #typeFilterOf}.
     */
    private void addFilteredEdge(PointerFlowEdge edge, TypeFilter filter) {
        PointerFlowEdge added = addToPFG(edge, filter);
        if (added != null) {
            Pointer source = added.source();
            PointsToSet targetSet = filteredSets.apply(
                    source, filter, getPointsToSetOf(source), added);
            if (!targetSet.isEmpty()) {
                addPointsToFrom(ORIGIN_INITIAL_FLOW, added, source, added.target(), targetSet);
            }
        }
    }

    /**
     * @return the type filter of the guard type, created on first use
     */
    private TypeFilter typeFilterOf(Type type) {
        TypeFilter filter = typeFilters.get(type);
        if (filter == null) {
            filter = new TypeFilter(type, this);
            if (counting) {
                filter.enableStats();
            }
            typeFilters.put(type, filter);
        }
        return filter;
    }

    @Override
    public void addPFGEdge(PointerFlowEdge edge, Transfer transfer) {
        checkAcceptsWork();
        // a parameter is never an operand
        if (castOperandFilter != null && edge.kind() != FlowKind.PARAMETER_PASSING) {
            Transfer passed = castOperandFilter.transferOf(edge, transfer);
            if (passed != transfer) {
                addFilteredEdge(edge, (TypeFilter) passed);
                return;
            }
        }
        edge = addToPFG(edge, transfer);
        if (edge != null) {
            PointsToSet targetSet = transfer.apply(
                    edge, getPointsToSetOf(edge.source()));
            if (!targetSet.isEmpty()) {
                addPointsToFrom(ORIGIN_INITIAL_FLOW, edge, edge.source(), edge.target(),
                        targetSet);
            }
        }
    }

    @Override
    public void addEntryPoint(EntryPoint entryPoint) {
        checkAcceptsWork();
        Context entryCtx = contextSelector.getEmptyContext();
        JMethod entryMethod = entryPoint.method();
        CSMethod csEntryMethod = csManager.getCSMethod(entryCtx, entryMethod);
        callGraph.addEntryMethod(csEntryMethod);
        addCSMethod(csEntryMethod);
        IR ir = entryMethod.getIR();
        ParamProvider paramProvider = entryPoint.paramProvider();
        // pass this objects
        if (!entryMethod.isStatic()) {
            for (Obj thisObj : paramProvider.getThisObjs()) {
                addVarPointsTo(entryCtx, ir.getThis(), entryCtx, thisObj);
            }
        }
        // pass parameter objects
        for (int i = 0; i < entryMethod.getParamCount(); ++i) {
            Var param = ir.getParam(i);
            if (propTypes.isAllowed(param)) {
                for (Obj paramObj : paramProvider.getParamObjs(i)) {
                    addVarPointsTo(entryCtx, param, entryCtx, paramObj);
                }
            }
        }
        // pass field objects
        paramProvider.getFieldObjs().forEach((base, field, obj) -> {
            CSObj csBase = csManager.getCSObj(entryCtx, base);
            InstanceField iField = csManager.getInstanceField(csBase, field);
            addPointsTo(iField, entryCtx, obj);
        });
        // pass array objects
        paramProvider.getArrayObjs().forEach((array, elem) -> {
            CSObj csArray = csManager.getCSObj(entryCtx, array);
            ArrayIndex arrayIndex = csManager.getArrayIndex(csArray);
            addPointsTo(arrayIndex, entryCtx, elem);
        });
    }

    @Override
    public void addCallEdge(Edge<CSCallSite, CSMethod> edge) {
        checkAcceptsWork();
        if (pluginFlows != null) {
            pluginFlows.callEdgeOffered(edge);
        }
        workList.addEntry(edge);
    }

    @Override
    public void addCSMethod(CSMethod csMethod) {
        if (pluginFlows != null) {
            // the method's own statements are no flows of the plugin that
            // made it reachable
            pluginFlows.withoutPlugin(() -> addMethod(csMethod));
        } else {
            addMethod(csMethod);
        }
    }

    private void addMethod(CSMethod csMethod) {
        checkAcceptsWork();
        if (callGraph.addReachableMethod(csMethod)) {
            // process new reachable context-sensitive method
            JMethod method = csMethod.getMethod();
            if (serviceUses != null && ServiceUses.addsUses(method)) {
                // before the next check: a call of it that is no call
                // statement counts also where its body is not analysed
                addServiceUse(csMethod, method.getIR().getParams());
            }
            if (isIgnored(method)) {
                // the call starts the class (JVM Spec. 5.5), whoever analyses
                // the body; Plugin#onNewMethod does not see this method
                if (isIgnoredMethod(method) && (method.isStatic() || method.isConstructor())) {
                    initializeClass(method.getDeclaringClass());
                }
                return;
            }
            processNewMethod(method);
            if (castOperandFilter == null) {
                addStmts(csMethod, method.getIR().getStmts());
            } else {
                // not addStmts, which checks statements added besides the IR
                stmtProcessor.process(csMethod, method.getIR().getStmts());
            }
            if (serviceUses != null) {
                method.getIR().invokes(false).filter(ServiceUses::addsUses)
                        .forEach(call -> addServiceUse(csMethod, call.getInvokeExp().getArgs()));
            }
            plugin.onNewCSMethod(csMethod);
        }
    }

    @Override
    public void addStmts(CSMethod csMethod, Collection<Stmt> stmts) {
        checkAcceptsWork();
        if (pluginFlows != null) {
            pluginFlows.stmtsAdded(stmts);
        }
        if (castOperandFilter != null) {
            castOperandFilter.checkAdded(stmts);
        }
        if (selfStores != null) {
            selfStores.checkAdded(csMethod.getMethod(), stmts);
        }
        stmtProcessor.process(csMethod, stmts);
    }

    @Override
    public void addIgnoredMethod(JMethod method) {
        ignoredMethods.add(method);
    }

    @Override
    public boolean isIgnoredMethod(JMethod method) {
        return ignoredMethods.contains(method);
    }

    @Override
    public boolean hasPendingWork() {
        return !workList.isEmpty();
    }

    @Override
    public void initializeClass(JClass cls) {
        if (cls != null && pluginFlows != null
                // an initializer runs after the start of its class was asked
                // for, so that it does not cause it
                && !(newMethod != null && newMethod.isStaticInitializer()
                && startedWith(newMethod.getDeclaringClass()).contains(cls))) {
            pluginFlows.classStartAsked(startedWith(cls));
        }
        if (cls == null || initializedClasses.contains(cls)) {
            return;
        }
        checkAcceptsWork();
        if (initializeDefaultSuperinterfaces) {
            // also a class without <clinit>, so that each class is
            // walked once
            initializedClasses.add(cls);
        }
        // initialize super class
        JClass superclass = cls.getSuperClass();
        if (superclass != null) {
            initializeClass(superclass);
        }
        // the initialization of an interface initializes no superinterface
        if (initializeDefaultSuperinterfaces && !cls.isInterface()) {
            cls.getInterfaces().forEach(this::initializeImplementedInterface);
        }
        JMethod clinit = cls.getClinit();
        if (clinit != null) {
            // addCSMethod() may trigger initialization of more
            // classes. So cls must be added before addCSMethod(),
            // otherwise, infinite recursion may occur.
            initializedClasses.add(cls);
            CSMethod csMethod = csManager.getCSMethod(
                    contextSelector.getEmptyContext(), clinit);
            addCSMethod(csMethod);
        }
    }

    /**
     * @return the class and all classes that {@link #initializeClass} starts
     * with it, whether they were started before or not.
     */
    private Set<JClass> startedWith(JClass cls) {
        Set<JClass> started = new LinkedHashSet<>();
        for (JClass now = cls; now != null; now = now.getSuperClass()) {
            started.add(now);
            if (initializeDefaultSuperinterfaces && !now.isInterface()) {
                Set<JClass> interfaces = new LinkedHashSet<>();
                now.getInterfaces().forEach(iface -> addSuperinterfaces(iface, interfaces));
                interfaces.stream().filter(DefaultSolver::declaresInstanceBody)
                        .forEach(started::add);
            }
        }
        return started;
    }

    private static void addSuperinterfaces(@Nullable JClass iface, Set<JClass> interfaces) {
        if (iface != null && interfaces.add(iface)) {
            iface.getInterfaces().forEach(superinterface ->
                    addSuperinterfaces(superinterface, interfaces));
        }
    }

    @Override
    public void initializeImplementedInterface(@Nullable JClass iface) {
        if (iface == null // missing (see JClass#getInterfaces)
                || !initializeDefaultSuperinterfaces || implementedInterfaces.contains(iface)) {
            return;
        }
        checkAcceptsWork();
        // added first: an initializer may lead back to this interface
        implementedInterfaces.add(iface);
        iface.getInterfaces().forEach(this::initializeImplementedInterface);
        if (declaresInstanceBody(iface)) {
            initializeClass(iface);
        }
    }

    /**
     * @return whether {@code iface} declares a non-abstract, non-static
     * method; a private one counts, for the JVM too.
     */
    private static boolean declaresInstanceBody(JClass iface) {
        for (JMethod method : iface.getDeclaredMethods()) {
            if (!method.isAbstract() && !method.isStatic()) {
                return true;
            }
        }
        return false;
    }

    @Override
    public PointerAnalysisResult getResult() {
        if (result == null) {
            result = new PointerAnalysisResultImpl(
                    propTypes, csManager, heapModel,
                    callGraph, pointerFlowGraph);
            result.storeResult(LeftOut.KEY, leftOut);
        }
        return result;
    }
}
