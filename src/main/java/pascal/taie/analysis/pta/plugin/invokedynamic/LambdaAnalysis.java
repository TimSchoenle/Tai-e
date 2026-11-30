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
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelector;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.CallBlockProbe;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.MethodHandle;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Signatures;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.function.Function;

public class LambdaAnalysis implements Plugin {

    /**
     * Descriptor for lambda functional objects.
     */
    private static final Descriptor LAMBDA_DESC = () -> "LambdaObj";

    /**
     * Descriptor for objects created by lambda constructor.
     */
    private static final Descriptor LAMBDA_NEW_DESC = () -> "LambdaConstructedObj";

    private Solver solver;

    private HeapModel heapModel;

    private ContextSelector selector;

    private ClassHierarchy hierarchy;

    /**
     * The types of the lambda objects whose altMetafactory call adds
     * interfaces.
     */
    private LambdaClasses lambdaClasses;

    private CSManager csManager;

    /**
     * Whether the selector selects the context of an instance call without
     * its call site ({@link ContextSelector#isInstanceContextCallSiteFree}),
     * so that the invocations of one target method reference on a receiver
     * variable share one grouping ({@link #addSharedLambdaCallEdges}).
     */
    private boolean callSiteFreeContexts;

    /**
     * Option that selects the heap context of lambda functional objects:
     * {@code method} (the context of the method that created the object) or
     * {@code captured} ({@link #capturedArgsContext}: the empty context when
     * the lambda captures no variable). Under context selectors of limit 1
     * {@code captured} keeps the call graph and the points-to sets projected
     * to objects, unless a lambda object is the base of a field or array
     * access; a selector of limit 2 puts the receiver's heap context into
     * the callee context, so calls on capture-free lambda objects (default
     * methods, lambda self receivers) then have fewer callee contexts.
     */
    private static final String HEAP_CONTEXT_OPTION = "lambda-heap-context";

    /**
     * Whether the option {@link #HEAP_CONTEXT_OPTION} is {@code captured}.
     */
    private boolean capturedHeapContext;

    /**
     * Map from method to the lambda functional objects created in the method.
     * The objects of a method iterate in the order of a hybrid hash set,
     * which follows the identity hash codes of their allocation sites, or with
     * the option {@link #DETERMINISTIC_ORDER_OPTION} in insertion order; set
     * by {@link #setSolver}.
     */
    private MultiMap<JMethod, Obj> lambdaObjs = Maps.newMultiMap();

    /**
     * Map from receiver variable to the information about the related
     * instance invocation sites. When new objects reach the receiver variable,
     * this information will be used to build lambda call edges.
     */
    private final Map<CSVar, InstanceInvoInfos> invoInfos = Maps.newMap();

    /**
     * Option (default {@code false}) that makes the order of the lambda
     * objects of a method ({@link #lambdaObjs}) and of the invocations of a
     * receiver variable ({@link #invoInfos}) the order of addition instead of
     * an order that follows identity hash codes, so that the lambda facts
     * enter the work list in the same order in every run. Same facts at the
     * fixpoint; the propagation order may differ from that without the option.
     */
    private static final String DETERMINISTIC_ORDER_OPTION = "lambda-deterministic-order";

    /**
     * Creates the invocations of a receiver variable for {@link #invoInfos}:
     * insertion-ordered with the option {@link #DETERMINISTIC_ORDER_OPTION};
     * set by {@link #setSolver}, so the call does not read the option.
     */
    private Function<CSVar, InstanceInvoInfos> newInvoInfos = v -> new InstanceInvoInfos();

    /**
     * Map from each receiver variable of {@link #invoInfos} to its points-to
     * set grouped by object type, so that a lambda object reaching another
     * invocation site on that variable does not regroup the whole set.
     * Created from the variable's points-to set at its first lambda
     * invocation and extended by every new points-to set of the variable
     * ({@link #onNewPointsToSet}). The solver changes a variable's points-to
     * set only when it propagates a work-list entry, and notifies
     * {@link #onNewPointsToSet} of the difference before it takes the next
     * entry; in between it only processes the variable's own loads, stores
     * and calls. So outside that window the grouping holds exactly the
     * objects of the points-to set. Inside it (an invocation whose receiver
     * variable is the base variable being propagated) the grouping may lack
     * the difference, which the following {@link #onNewPointsToSet} then
     * hands to every invocation on the variable, including the new one;
     * a grouping created inside the window may list those objects twice,
     * which repeats facts but loses none. With the option
     * {@link #SHARED_RECEIVER_GROUPS_OPTION}, variables with one points-to
     * set object hold one grouping ({@link ReceiverGroupCache}); a grouping
     * created inside the window then holds the difference already, and the
     * following {@link #onNewPointsToSet} does not append it again.
     */
    private final Map<CSVar, ReceiverGroupCache.Entry<Type, CSObj>> recvByType =
            Maps.newMap();

    /**
     * Option to share the receiver grouping of {@link #recvByType} between
     * the variables that hold one points-to set object (with the pta option
     * {@code share-points-to-sets}, equal sets are one object), instead of
     * one grouping per variable. Same facts at the fixpoint; a variable that
     * takes over a grouping made by another variable visits its receivers in
     * that grouping's order, so the order of the facts may differ.
     */
    private static final String SHARED_RECEIVER_GROUPS_OPTION = "lambda-shared-receiver-groups";

    /**
     * The groupings of {@link #recvByType}, shared by points-to set under
     * {@link #SHARED_RECEIVER_GROUPS_OPTION}.
     */
    private ReceiverGroupCache<Type, CSObj> receiverGroups = new ReceiverGroupCache<>(false);

    /**
     * The interned sources of the lambda call edges of each invokedynamic
     * without captured variables, whose edges read no context of the lambda
     * object ({@link #lambdaSource}).
     */
    private final Map<InvokeDynamic, LambdaSource> nonCapturingSources = Maps.newMap();

    /**
     * The interned sources of the lambda call edges of each lambda object
     * whose invokedynamic captures variables ({@link #lambdaSource}).
     */
    private final Map<CSObj, LambdaSource> capturingSources = Maps.newMap();

    /**
     * The interned sources of the lambda call edges that a call site reaches
     * through a method reference whose receiver is the lambda object
     * ({@link #chainedSource}).
     */
    private final ChainedSources chainedSources = new ChainedSources();

    /**
     * The calls of the sources of {@link #chainedSources} that
     * {@link #callLambda} made.
     */
    private final ChainedCalls chainedCalls = new ChainedCalls();

    /**
     * Option (default {@code true}) that checks each lambda call edge
     * against the call graph before building it, and skips one the call
     * graph already holds, as {@link DefaultSolver} does for plain edges
     * ({@link CSCallSite#hasPlainEdge}): such an edge is a no-op when
     * polled, so the facts and their order are unchanged. {@code false}
     * builds and hands every edge to the solver, for the equivalence test.
     */
    private static final String EDGE_PREFILTER_OPTION = "lambda-edge-prefilter";

    /**
     * Whether the option {@link #EDGE_PREFILTER_OPTION} is on.
     */
    private boolean edgePrefilter;

    /**
     * Option (default {@code false}) that returns early from a call at a
     * lambda invocation of a non-capturing source whose call site and
     * source the receiver variable already has ({@link #invoInfos}): every
     * object of the receiver's points-to set was then already handed to that
     * pair, by the first call or by {@link #onNewPointsToSet}. The fixpoint
     * is the same, but the skipped this updates no longer take work-list
     * positions, so the propagation order may differ (an order change for
     * the owner's acceptance).
     */
    private static final String SKIP_REPEATED_CALL_OPTION = "lambda-skip-repeated-call";

    /**
     * Whether the option {@link #SKIP_REPEATED_CALL_OPTION} is on.
     */
    private boolean skipRepeatedCall;

    /**
     * Option (default {@code false}) that gives a lambda call edge the
     * identity (call site, callee, {@link LambdaShape}) instead of (call
     * site, callee, {@link LambdaSource}): the edges of one call site and
     * callee from sources of one shape are one edge, which adds the
     * call-site facts. The captured variables of each source are passed to
     * the callee by {@link #passCapturedArgs} when the edge is offered, once
     * per source and callee, since they do not depend on the call site.
     * Same facts at the fixpoint; the captured-variable flows enter the
     * pointer flow graph when an edge is offered instead of when the solver
     * polls it, so the propagation order may differ.
     */
    private static final String SHARED_EDGES_OPTION = "lambda-shared-edges";

    /**
     * Whether the option {@link #SHARED_EDGES_OPTION} is on.
     */
    private boolean sharedEdges;

    /**
     * The interned shapes of {@link #SHARED_EDGES_OPTION}.
     */
    private final Map<LambdaShape, LambdaShape> shapes = Maps.newMap();

    /**
     * The callees to which {@link #passCapturedArgs} passed the captured
     * variables of each capturing source: the {@link CSMethod} itself while
     * it is the only one, from the second on a hybrid set of them
     * ({@link #addPassedCallee}, the only access).
     */
    private final Map<LambdaSource, Object> capturedArgsPassed = Maps.newMap();

    /**
     * The value that {@link #addPassedCallee} maps a new source to, until it
     * replaces it by the callee.
     */
    private static final Object NO_CALLEE = new Object();

    /**
     * The fewest invocations of a receiver variable whose events drop the
     * edges they offered before ({@link LambdaEventEdges}): the events of
     * fewer invocations hold few edges. Not final for the test against the
     * path that queues every edge.
     */
    private int eventEdgesMinInvocations = 32;

    /**
     * The edges the running event offered, or null outside an event that
     * drops the edges it offered before ({@link #addEventLambdaCallEdges}).
     */
    @Nullable
    private LambdaEventEdges eventEdges;

    /**
     * The cleared edges of the last such event, or null before the first.
     */
    @Nullable
    private LambdaEventEdges spareEventEdges;

    /**
     * The calls of lambda objects that are receivers of a method reference
     * whose target their type does not dispatch, queued by
     * {@link #queueLambdaReceiverCalls}.
     */
    private final ArrayDeque<LambdaReceiverCalls> lambdaReceiverCalls = new ArrayDeque<>();

    /**
     * Whether {@link #drainLambdaReceiverCalls} runs.
     */
    private boolean drainingLambdaReceiverCalls;

    /**
     * Option (default {@code true}) by which a target that is new to a
     * receiver variable may be dispatched only on the types that
     * {@link #typeIndexes} or {@link #ownTypeIndexes} give; without it, on
     * every type of the variable. Same facts; for their order see
     * {@link ReceiverTypeIndexes}.
     */
    private static final String RECEIVER_TYPE_INDEXES_OPTION = "lambda-receiver-type-indexes";

    /**
     * Whether the option {@link #RECEIVER_TYPE_INDEXES_OPTION} is on.
     */
    private boolean receiverTypeIndexes;

    /**
     * The receiver type indexes of the running
     * {@link #drainLambdaReceiverCalls}; empty outside of it.
     */
    private ReceiverTypeIndexes typeIndexes;

    /**
     * The receiver type indexes of the call sites' own calls
     * ({@link #onUnresolvedCall}). Emptied before the groupings of
     * {@link #recvByType} change or go ({@link #onNewPointsToSet},
     * {@link #onRelease}, {@link #onFinish}), at each phase end and when an
     * event fails.
     */
    private OwnCallTypeIndexes ownTypeIndexes;

    /**
     * The fewest callees of a shared grouping that keeps their this variables
     * ({@link CalleeGrouper#thisVars}). Not final for the test against the
     * path that looks them up for each invocation.
     */
    private int thisVarsMinCallees = 8;

    /**
     * The state of {@link CalleeGrouper} for a type that does not dispatch
     * the target but may be the type of a lambda object whose functional
     * method the target is.
     */
    private static final Object LAMBDA_RECEIVER = new Object();

    /**
     * Map from each receiver variable of {@link #invoInfos} to the targets
     * of its invocations, with per target the slots of the variable's
     * grouping in {@link #recvByType} (known slots) and of the grouping of
     * the new points-to set being handled (delta slots) whose type may
     * dispatch the target. Created with the variable's grouping; a target
     * gets its known slots at the first invocation of the target on the
     * variable ({@link #groupKnownByCallee}), and the slots of each later
     * type from {@link #matchTargets}.
     */
    private final Map<CSVar, ReceiverTargets> targetsByVar = Maps.newMap();

    /**
     * The class {@code java.lang.Object}: every receiver class is its
     * subclass, so its methods are candidates for every receiver type.
     */
    private JClass objectClass;

    /**
     * Number of the new points-to set being handled by
     * {@link #onNewPointsToSet}; tags the delta slots of
     * {@link #targetsByVar}.
     */
    private long event;

    /**
     * Number of dispatches of a receiver type for a target while grouping
     * receivers by callee (the groupings' {@link ReceiverGroups.Visitor#enter}
     * calls), without those of the verify mode.
     */
    private long enterCalls;

    /**
     * Number of dispatches the same groupings would make by dispatching on
     * every receiver type of the grouping, for comparison with
     * {@link #enterCalls}.
     */
    private long enterFullScan;

    /**
     * The fewest objects of a new points-to set that {@link #deltaGroups} is
     * asked for. Not final for the test against the path that groups every
     * set.
     */
    private int deltaGroupsMinObjects = LambdaDeltaGroups.MIN_OBJECTS;

    /**
     * The grouping of the last large new points-to set ({@link #deltaByType});
     * null before {@link #setSolver}.
     */
    @Nullable
    private LambdaDeltaGroups deltaGroups;

    /**
     * System property that turns on {@link GroupingVerifier}.
     */
    private static final String VERIFY_PROPERTY = "spd.lambda.verify";

    /**
     * The verifier of {@link #addLambdaCallEdges}, or null when the verify
     * mode is off.
     */
    @Nullable
    private GroupingVerifier verifier;

    private static final Logger logger = LoggerFactory.getLogger(LambdaAnalysis.class);

    /**
     * The measurement counters, or null unless the pointer analysis keeps
     * counters ({@link DefaultSolver#countersEnabled}); logged once, at the
     * first of {@link #onRelease} and {@link #onFinish}.
     */
    @Nullable
    private LambdaCounters counters;

    /**
     * Whether {@link #counters} were logged (they are kept for a reader
     * after the finish).
     */
    private boolean countersLogged;

    /**
     * @return whether {@code obj} is a lambda functional object that this
     * analysis creates at a lambda meta factory call.
     */
    public static boolean isLambdaObj(Obj obj) {
        return obj instanceof MockObj mock && mock.getDescriptor() == LAMBDA_DESC;
    }

    /**
     * @return whether {@code jclass} is a synthetic class that this analysis
     * adds to the class hierarchy to type lambda objects by (see
     * {@link LambdaClasses}); only lambda objects have it as their type, and
     * no class loader can define or instantiate it.
     */
    public static boolean isLambdaClass(JClass jclass) {
        return LambdaClasses.isLambdaClass(jclass);
    }

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
        this.heapModel = solver.getHeapModel();
        this.selector = solver.getContextSelector();
        this.hierarchy = solver.getHierarchy();
        this.lambdaClasses = new LambdaClasses(hierarchy, solver.getTypeSystem());
        this.csManager = solver.getCSManager();
        this.callSiteFreeContexts = selector.isInstanceContextCallSiteFree();
        this.objectClass = Objects.requireNonNull(hierarchy.getJREClass(ClassNames.OBJECT),
                "no class " + ClassNames.OBJECT);
        this.capturedHeapContext = isCapturedHeapContext(
                solver.getOptions().getString(HEAP_CONTEXT_OPTION));
        this.edgePrefilter = solver.getOptions().getBoolean(EDGE_PREFILTER_OPTION);
        this.skipRepeatedCall = solver.getOptions().getBoolean(SKIP_REPEATED_CALL_OPTION);
        this.sharedEdges = solver.getOptions().getBoolean(SHARED_EDGES_OPTION);
        if (solver.getOptions().getBoolean(DETERMINISTIC_ORDER_OPTION)) {
            this.lambdaObjs = Maps.newMultiMap(Maps.newMap(), Sets::newHybridOrderedSet);
            this.newInvoInfos = v -> new InstanceInvoInfos.InsertionOrdered();
        } else {
            this.lambdaObjs = Maps.newMultiMap();
            this.newInvoInfos = v -> new InstanceInvoInfos();
        }
        boolean sharedGroups = solver.getOptions().getBoolean(SHARED_RECEIVER_GROUPS_OPTION);
        // the shared groupings rely on points-to sets that only grow; the
        // interactive taint mode removes taint objects between its runs
        if (sharedGroups && solver.getOptions().getBoolean("taint-interactive-mode")) {
            throw new AnalysisException("option " + SHARED_RECEIVER_GROUPS_OPTION
                    + " needs points-to sets that only grow: it cannot be combined"
                    + " with taint-interactive-mode");
        }
        this.receiverGroups = new ReceiverGroupCache<>(sharedGroups);
        if (Boolean.getBoolean(VERIFY_PROPERTY)) {
            boolean noTimeLimit = solver.getOptions().getInt("time-limit") < 0;
            verifier = new GroupingVerifier(noTimeLimit);
        }
        counters = DefaultSolver.countersEnabled(solver.getOptions())
                ? new LambdaCounters() : null;
        deltaGroups = new LambdaDeltaGroups(new PointsToSetFactory(
                csManager.getObjectIndexer()), LambdaAnalysis::groupByType, counters);
        countersLogged = false;
        receiverTypeIndexes = solver.getOptions().getBoolean(RECEIVER_TYPE_INDEXES_OPTION);
        typeIndexes = new ReceiverTypeIndexes(hierarchy, objectClass, counters);
        ownTypeIndexes = new OwnCallTypeIndexes(hierarchy, objectClass, counters);
    }

    /**
     * @return whether {@code option}, the value of
     * {@link #HEAP_CONTEXT_OPTION}, selects the captured-arguments context.
     * @throws IllegalArgumentException if {@code option} is neither
     *                                  {@code method} nor {@code captured}
     */
    private static boolean isCapturedHeapContext(String option) {
        return switch (option) {
            case "method" -> false;
            case "captured" -> true;
            default -> throw new IllegalArgumentException(
                    "Illegal " + HEAP_CONTEXT_OPTION + " option: " + option);
        };
    }

    @Override
    public void onNewStmt(Stmt stmt, JMethod container) {
        if (stmt instanceof Invoke invoke &&
                invoke.isDynamic() &&
                isLambdaMetaFactory(invoke)) {
            InvokeDynamic indy = (InvokeDynamic) invoke.getInvokeExp();
            // the return type, or a synthetic class (LambdaClasses)
            Type type = lambdaClasses.typeOf(indy);
            // record lambda meta factories of new reachable methods
            lambdaObjs.put(container,
                    heapModel.getMockObj(LAMBDA_DESC, invoke, type, container));
        }
    }

    static boolean isLambdaMetaFactory(Invoke invoke) {
        // Declaring class of bootstrap method reference may be phantom
        // (looks like an issue of current (soot-based) front end),
        // thus we use resolveNullable() to avoid exception.
        // TODO: change to resolve() after using new front end
        JMethod bsm = ((InvokeDynamic) invoke.getInvokeExp())
                .getBootstrapMethodRef()
                .resolveNullable();
        if (bsm != null) {
            String bsmSig = bsm.getSignature();
            return bsmSig.equals(Signatures.LAMBDA_METAFACTORY) ||
                    bsmSig.equals(Signatures.LAMBDA_ALTMETAFACTORY);
        } else {
            return false;
        }
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        JMethod method = csMethod.getMethod();
        Context context = csMethod.getContext();
        lambdaObjs.get(method).forEach(lambdaObj -> {
            // propagate lambda functional objects
            Invoke invoke = (Invoke) lambdaObj.getAllocation();
            Var ret = invoke.getResult();
            assert ret != null;
            // here we use full method context as the heap context of
            // lambda object, so that it can be directly used to obtain
            // context-sensitive captured values later. With the option
            // captured, a lambda without captured variables, which reads
            // nothing under that context, gets the empty heap context.
            Context heapContext = capturedHeapContext
                    ? capturedArgsContext((InvokeDynamic) invoke.getInvokeExp(), context)
                    : context;
            solver.addVarPointsTo(context, ret, heapContext, lambdaObj);
        });
    }

    @Override
    public void onUnresolvedCall(CSObj recv, Context context, Invoke invoke) {
        if (!CSObjs.hasDescriptor(recv, LAMBDA_DESC)) {
            return;
        }
        boolean completed = false;
        try {
            callLambda(recv, csManager.getCSCallSite(context, invoke),
                    invoke.getMethodRef().getName(), null);
            completed = true;
        } finally {
            finishEvent(completed);
        }
    }

    /**
     * Ends a plugin event that may have queued lambda receiver calls
     * ({@link #queueLambdaReceiverCalls}): makes them if the event
     * {@code completed}, otherwise drops them, so that no queued call
     * outlives the event that queued it.
     */
    private void finishEvent(boolean completed) {
        if (completed) {
            boolean drained = false;
            try {
                drainLambdaReceiverCalls();
                drained = true;
            } finally {
                if (!drained) {
                    ownTypeIndexes.clear();
                }
            }
        } else {
            lambdaReceiverCalls.clear();
            ownTypeIndexes.clear();
        }
    }

    /**
     * Adds the facts of a call at {@code csCallSite} of the method named
     * {@code methodName} on the lambda object {@code recv}, whose type does
     * not dispatch that method: the call runs the lambda's target method.
     * The call is the call site's own ({@code samArgs} null) or, when
     * {@code recv} is the receiver of a method reference whose target
     * {@code recv}'s type does not dispatch, the call of that target by the
     * method reference's lambda object ({@link #addLambdaCallEdges}) with
     * the arguments {@code samArgs} ({@link #forwardedArgs}). Such a call is
     * made once per call site and source ({@link #chainedCalls}).
     */
    private void callLambda(CSObj recv, CSCallSite csCallSite, String methodName,
                            @Nullable List<CSVar> samArgs) {
        MockObj lambdaObj = (MockObj) recv.getObject();
        Invoke indyInvoke = (Invoke) lambdaObj.getAllocation();
        InvokeDynamic indy = (InvokeDynamic) indyInvoke.getInvokeExp();
        if (!indy.getMethodName().equals(methodName)) {
            // Use method name to filter out mismatched (caused by imprecision
            // of pointer analysis) lambda objects and actual invocation sites.
            // TODO: use more information to filter out mismatches?
            return;
        }
        LambdaSource source;
        if (samArgs == null) {
            // a call site's own call is one event; a call through a method
            // reference belongs to the event that queued it
            if (counters != null) {
                counters.startEvent();
            }
            source = lambdaSource(recv, indy);
        } else {
            if (!hasReceiver(indy, samArgs)) {
                return;
            }
            source = chainedSource(recv, indy, samArgs);
            if (!chainedCalls.add(csCallSite, source)) {
                return;
            }
        }
        Invoke invoke = csCallSite.getCallSite();
        Context context = csCallSite.getContext();
        MethodHandle mh = getMethodHandle(indy);
        final MethodRef targetRef = mh.getMethodRef();

        switch (mh.getKind()) {
            case REF_newInvokeSpecial -> { // targetRef is constructor
                ClassType type = targetRef.getDeclaringClass().getType();
                // Create mock object (if absent) which represents
                // the newly-allocated object. Note that here we use the
                // *invokedynamic* to represent the *allocation site*,
                // instead of the actual invocation site of the constructor.
                Obj newObj = heapModel.getMockObj(LAMBDA_NEW_DESC,
                        indyInvoke, type, indyInvoke.getContainer());
                // pass the mock object to result variable (if present)
                // TODO: double-check if the heap context is proper
                CSObj csNewObj = csManager.getCSObj(context, newObj);
                Var result = invoke.getResult();
                if (result != null) {
                    solver.addVarPointsTo(context, result, csNewObj);
                }
                // add call edge to constructor
                addLambdaCallEdge(csCallSite, csNewObj, targetRef, source);
            }
            case REF_invokeInterface, REF_invokeVirtual, REF_invokeSpecial -> {
                // targetRef is instance method
                List<Var> capturedArgs = indy.getArgs();
                // Obtain receiver variable and context
                CSVar csRecvVar;
                if (!capturedArgs.isEmpty()) {
                    // if captured arguments are not empty, then the first one
                    // must be the receiver object for targetRef
                    csRecvVar = csManager.getCSVar(source.getContext(), capturedArgs.get(0));
                } else if (samArgs == null) {
                    // otherwise, the first actual argument is the receiver
                    csRecvVar = csManager.getCSVar(context,
                            invoke.getInvokeExp().getArgs().get(0));
                } else {
                    // or the first argument the method reference passes,
                    // present by hasReceiver
                    csRecvVar = samArgs.get(0);
                }
                if (repeatedCall(csRecvVar, csCallSite, source)) {
                    return;
                }
                PointsToSet recvObjs = solver.getPointsToSetOf(csRecvVar);
                ReceiverGroups<Type, CSObj> recvObjsByType = recvByType.computeIfAbsent(
                        csRecvVar, v -> receiverGroups.attach(recvObjs, recvObjs.size(),
                                () -> groupByType(recvObjs))).groups();
                ReceiverTargets targets = targetsByVar.computeIfAbsent(
                        csRecvVar, v -> new ReceiverTargets());
                if (verifier != null) {
                    // a call through a method reference runs while the call
                    // site's base variable or another one may be propagated
                    verifier.setPartial(csRecvVar == baseVarOf(context, invoke)
                            || samArgs != null);
                }
                addLambdaCallEdges(csCallSite, source, recvObjs, groupKnownByCallee(
                        csCallSite, targetRef, recvObjsByType, targets),
                        LambdaCounters.PATH_CALL);
                // New objects may reach csRecvVar later, thus we store it
                // together with information about the related Lambda invocation.
                invoInfos.computeIfAbsent(csRecvVar, newInvoInfos)
                        .add(csCallSite, source);
            }
            case REF_invokeStatic -> // targetRef is static method
                    addLambdaCallEdge(csCallSite, null, targetRef, source);
            default -> throw new AnalysisException(mh.getKind() + " is not supported");
        }
    }

    /**
     * Counts a call at a lambda invocation whose call site and source the
     * receiver variable {@code csRecvVar} already has, and with the option
     * {@link #SKIP_REPEATED_CALL_OPTION} decides to skip it if its source is
     * non-capturing and direct (no arguments of a method reference).
     *
     * @return whether the call is skipped
     */
    private boolean repeatedCall(CSVar csRecvVar, CSCallSite csCallSite, LambdaSource source) {
        if (counters == null && !skipRepeatedCall) {
            return false;
        }
        InstanceInvoInfos infos = invoInfos.get(csRecvVar);
        if (infos == null || !infos.contains(csCallSite, source)) {
            return false;
        }
        if (counters != null) {
            counters.repeatedSiteSourceCall();
        }
        if (!skipRepeatedCall || source.isChained()
                || !source.getIndy().getArgs().isEmpty()) {
            return false;
        }
        // the add of a present pair still runs: at the small set's limit it
        // moves the set into its hashed form, which sets the iteration order
        infos.add(csCallSite, source);
        if (counters != null) {
            counters.skippedSiteSourceCall();
        }
        return true;
    }

    /**
     * @return the context under which the lambda call edges of {@code indy}
     * read its captured variables: the lambda object's heap context
     * {@code lambdaObjCtx} (the context of the method that created it), or
     * the empty context when {@code indy} captures no variable. The captured
     * variables are the only facts read under this context
     * ({@link #onNewCallEdge}), and it is part of a lambda call edge's
     * identity, so without captures the edges of one call site and callee
     * no longer differ per context of the creating method.
     */
    private Context capturedArgsContext(InvokeDynamic indy, Context lambdaObjCtx) {
        return indy.getArgs().isEmpty() ? selector.getEmptyContext() : lambdaObjCtx;
    }

    /**
     * @return the interned source of the lambda call edges on
     * {@code lambdaObj}, created by {@code indy}: its invokedynamic and
     * {@link #capturedArgsContext}. Equal sources are the same object, one
     * per invokedynamic without captured variables and one per lambda
     * object otherwise (an invokedynamic creates one lambda object per
     * heap context), so the call edges share them.
     */
    private LambdaSource lambdaSource(CSObj lambdaObj, InvokeDynamic indy) {
        if (indy.getArgs().isEmpty()) {
            return nonCapturingSources.computeIfAbsent(indy, i -> new LambdaSource(
                    i, capturedArgsContext(i, lambdaObj.getContext())));
        }
        return capturingSources.computeIfAbsent(lambdaObj, o -> new LambdaSource(
                indy, capturedArgsContext(indy, o.getContext())));
    }

    /**
     * @return the interned source of the lambda call edges on
     * {@code lambdaObj}, created by {@code indy}, whose functional method a
     * method reference calls with the arguments {@code samArgs}
     * ({@link LambdaSource#getSamArgs}). The arguments of such calls are as
     * many as the method reference's target has parameters, so a cycle of
     * method references in the points-to sets yields finitely many sources.
     */
    private LambdaSource chainedSource(CSObj lambdaObj, InvokeDynamic indy,
                                       List<CSVar> samArgs) {
        LambdaSource base = lambdaSource(lambdaObj, indy);
        // equal (base, samArgs) give equal (indy, base context, samArgs): a
        // base fixes its invokedynamic and context and has no arguments; a
        // new source keeps its own copy, not a view of a caller's scratch list
        return chainedSources.intern(indy, base.getContext(), samArgs);
    }

    /**
     * @return whether a call of the lambda objects of {@code indy} with the
     * arguments {@code samArgs} has the receiver their target method needs:
     * a static method or constructor needs none, an instance method takes
     * the first captured variable or, without captures, the first argument.
     */
    private static boolean hasReceiver(InvokeDynamic indy, List<CSVar> samArgs) {
        return switch (getMethodHandle(indy).getKind()) {
            case REF_invokeInterface, REF_invokeVirtual, REF_invokeSpecial ->
                    !indy.getArgs().isEmpty() || !samArgs.isEmpty();
            default -> true;
        };
    }

    /**
     * @return the arguments besides the receiver that the method
     * reference's lambda objects of {@code outer}, called at
     * {@code csCallSite}, pass to their target method: their captured
     * variables but the first (the receiver) followed by the arguments they
     * receive ({@link #samArgs}), or without captures the arguments they
     * receive but the first (the receiver).
     */
    private List<CSVar> forwardedArgs(CSCallSite csCallSite, LambdaSource outer) {
        List<CSVar> received = samArgs(csCallSite, outer);
        List<Var> captured = outer.getIndy().getArgs();
        if (captured.isEmpty()) {
            return received.isEmpty() ? received : received.subList(1, received.size());
        }
        List<CSVar> args = new ArrayList<>(captured.size() - 1 + received.size());
        for (int i = 1; i < captured.size(); ++i) {
            args.add(csManager.getCSVar(outer.getContext(), captured.get(i)));
        }
        args.addAll(received);
        return args;
    }

    /**
     * @return the arguments of the call of the functional method of the
     * lambda objects of {@code source} at {@code csCallSite}: those of the
     * call site, or for a call by a method reference the ones it passes
     * ({@link LambdaSource#getSamArgs}).
     */
    private List<CSVar> samArgs(CSCallSite csCallSite, LambdaSource source) {
        List<CSVar> samArgs = source.getSamArgs();
        if (samArgs != null) {
            return samArgs;
        }
        Context context = csCallSite.getContext();
        List<Var> args = csCallSite.getCallSite().getInvokeExp().getArgs();
        List<CSVar> csArgs = new ArrayList<>(args.size());
        for (Var arg : args) {
            csArgs.add(csManager.getCSVar(context, arg));
        }
        return csArgs;
    }

    /**
     * @return the number of arguments the call of the lambda objects of
     * {@code source} at {@code csCallSite} passes to their functional
     * method ({@link #samArgs}).
     */
    private static int samArgCount(CSCallSite csCallSite, LambdaSource source) {
        return source.isChained()
                ? source.samArgCount()
                : csCallSite.getCallSite().getInvokeExp().getArgCount();
    }

    /**
     * Queues the calls of {@code grouping}'s lambda receivers by the method
     * reference's lambda objects of {@code source} at {@code csCallSite}
     * ({@link #callLambda}); {@link #drainLambdaReceiverCalls} makes them
     * once the plugin event that found them has added its own facts, so that
     * they do not change the invocation sets that event iterates. The
     * grouping is complete, so its list of lambda receivers is final.
     */
    private void queueLambdaReceiverCalls(CSCallSite csCallSite, LambdaSource source,
                                          CalleeGrouper grouping) {
        if (!grouping.lambdaReceivers.isEmpty()) {
            // of exact size and immutable; one copy for all invocations that
            // share the grouping (an immutable list is its own copy)
            grouping.lambdaReceivers = List.copyOf(grouping.lambdaReceivers);
            lambdaReceiverCalls.addLast(new LambdaReceiverCalls(
                    grouping.lambdaReceivers, csCallSite, source));
        }
    }

    /**
     * Makes the queued calls of {@link #queueLambdaReceiverCalls}, and the
     * calls they queue in turn; if one of them throws, the rest are dropped
     * with it.
     */
    private void drainLambdaReceiverCalls() {
        if (drainingLambdaReceiverCalls) {
            return;
        }
        drainingLambdaReceiverCalls = true;
        try {
            LambdaReceiverCalls calls;
            while ((calls = lambdaReceiverCalls.pollFirst()) != null) {
                MethodRef targetRef = targetRefOf(calls.outer());
                List<CSVar> args = forwardedArgs(calls.csCallSite(), calls.outer());
                // a call of the target passes as many arguments as it has
                // parameters; others pair objects only the points-to sets do
                if (args.size() == targetRef.getParameterTypes().size()) {
                    for (CSObj recv : calls.recvs()) {
                        callLambda(recv, calls.csCallSite(), targetRef.getName(), args);
                    }
                }
            }
        } finally {
            drainingLambdaReceiverCalls = false;
            lambdaReceiverCalls.clear();
            typeIndexes.clear();
        }
    }

    /**
     * The queued calls of the lambda objects {@code recvs}, in their order,
     * the receivers of the method reference's lambda objects of source
     * {@code outer} called at {@code csCallSite}. {@code recvs} is the
     * immutable list of a complete {@link CalleeGrouper}.
     */
    record LambdaReceiverCalls(List<CSObj> recvs, CSCallSite csCallSite,
                               LambdaSource outer) {
    }

    /**
     * @return the MethodHandle to the target method from invokedynamic.
     */
    private static MethodHandle getMethodHandle(InvokeDynamic indy) {
        return (MethodHandle) indy.getBootstrapArgs().get(1);
    }

    /**
     * @return the context-sensitive base variable of {@code invoke}, or null
     * if {@code invoke} is not an instance invocation. Used by the verify
     * mode only.
     */
    @Nullable
    private CSVar baseVarOf(Context context, Invoke invoke) {
        return invoke.getInvokeExp() instanceof InvokeInstanceExp exp
                ? csManager.getCSVar(context, exp.getBase())
                : null;
    }

    /**
     * Whether the arguments transferred by this edge fit into {@code callee}'s
     * parameters, using the same shifts as {@link #onNewCallEdge}.
     */
    private boolean fitsParameterCount(
            CSCallSite csCallSite, LambdaSource source, JMethod callee) {
        return fitsParameterCount(callee, argsToStatic(csCallSite, source),
                argsToInstance(csCallSite, source));
    }

    /**
     * {@link #fitsParameterCount(CSCallSite, LambdaSource, JMethod)} with
     * the transferred argument counts of the edge's call site and source
     * computed in advance.
     */
    private static boolean fitsParameterCount(
            JMethod callee, int argsToStatic, int argsToInstance) {
        if (callee.isAbstract()) {
            return false;
        }
        int transferred = callee.isStatic() || callee.isConstructor()
                ? argsToStatic : argsToInstance;
        return transferred <= callee.getParamCount();
    }

    /**
     * @return the number of arguments an edge transfers into the parameters
     * of a static method or constructor: with no receiver, every captured
     * variable and actual argument is a parameter. The actual arguments are
     * those of the functional method's call ({@link #samArgCount}).
     */
    private int argsToStatic(CSCallSite csCallSite, LambdaSource source) {
        return source.getIndy().getArgs().size() + samArgCount(csCallSite, source);
    }

    /**
     * @return the number of arguments an edge transfers into the parameters
     * of an instance method: all but the receiver, which is the first
     * captured variable or, without captures, the first actual argument.
     */
    private int argsToInstance(CSCallSite csCallSite, LambdaSource source) {
        int captured = source.getIndy().getArgs().size();
        int actual = samArgCount(csCallSite, source);
        return captured == 0 ? Math.max(0, actual - 1) : (captured - 1) + actual;
    }

    private void addLambdaCallEdge(
            CSCallSite csCallSite, @Nullable CSObj recvObj, MethodRef targetRef,
            LambdaSource source) {
        JMethod callee;
        Context calleeCtx;
        if (recvObj != null) {
            // recvObj is not null, meaning that callee is instance method
            callee = hierarchy.dispatch(recvObj.getObject().getType(), targetRef);
            if (callee == null) {
                return;
            }
            calleeCtx = selector.selectContext(csCallSite, recvObj, callee);
            // pass receiver object to 'this' variable of callee
            solver.addVarPointsTo(calleeCtx, callee.getIR().getThis(), recvObj);
            if (counters != null) {
                counters.thisUpdate(calleeCtx, callee);
            }
        } else { // otherwise, callee is static method
            callee = targetRef.resolveNullable();
            if (callee == null) {
                // this may happen in special cases, e.g.,
                // when the declaring class of targetRef is phantom class
                return;
            }
            calleeCtx = selector.selectContext(csCallSite, callee);
        }
        if (!fitsParameterCount(csCallSite, source, callee)) {
            // A lambda object can reach a call site that only shares its method
            // name; such a pairing cannot be called, so drop the edge.
            return;
        }
        CSMethod csCallee = csManager.getCSMethod(calleeCtx, callee);
        if (counters != null) {
            counters.edgeOffered();
        }
        CallBlockProbe probe = solver.getCallBlockProbe();
        if (probe != null) {
            CallBlockProbe.Batch batch = probe.begin(csCallSite.getCallSite(),
                    LambdaCallEdge.probeClass(source, callee));
            LambdaCallEdge callEdge = new LambdaCallEdge(csCallSite, csCallee,
                    handedSource(source));
            batch.offer(recvObj, csCallee,
                    csCallSite.getEdges().contains(callEdge) ? null : callEdge);
            probe.end(batch);
        }
        offerLambdaCallEdge(csCallSite, csCallee, source, LambdaCounters.EDGE_PATH_SINGLE);
    }

    /**
     * @return whether {@code pts} contains every object of {@code objs}.
     */
    private static boolean containsAll(PointsToSet pts, PointsToSet objs) {
        for (CSObj obj : objs) {
            if (!pts.contains(obj)) {
                return false;
            }
        }
        return true;
    }

    /**
     * Hands the lambda call edge from {@code csCallSite} to {@code csCallee}
     * of {@code source} to the solver, unless the prefilter
     * ({@link #EDGE_PREFILTER_OPTION}) finds it already in the call graph:
     * the solver would poll it as a no-op, so it is not built. The same holds
     * for an edge the running event offered before ({@link LambdaEventEdges}).
     * <p>
     * The captured variables are passed before both checks, and that order
     * is needed: an edge equal to a stored or offered one may come from
     * another source, whose captured variables reach the callee by no other
     * way ({@code LambdaEventReuseTest#repeatedEdgesPassTheirCapturedVariables}
     * and {@code #capturedVariablesOfAnyReceiver}).
     *
     * @param path the edge path for the counters
     */
    private void offerLambdaCallEdge(CSCallSite csCallSite, CSMethod csCallee,
                                     LambdaSource lambdaSource, int path) {
        if (sharedEdges) {
            passCapturedArgs(lambdaSource, csCallee);
        }
        LambdaEdgeSource source = handedSource(lambdaSource);
        if (eventEdges != null && eventEdges.offer(csCallSite, source, csCallee)) {
            if (counters != null) {
                counters.edgeRepeatedInEvent();
            }
            return;
        }
        if ((edgePrefilter || counters != null)
                && csCallSite.hasSourcedEdge(source, csCallee)) {
            if (counters != null) {
                counters.edgeRedundant(path);
            }
            if (edgePrefilter) {
                return;
            }
        }
        if (counters != null) {
            counters.edgeHanded();
        }
        solver.addCallEdge(new LambdaCallEdge(csCallSite, csCallee, source));
    }

    /**
     * @return the source the lambda call edges of {@code source} carry when
     * handed to the solver: its shape under {@link #SHARED_EDGES_OPTION},
     * else {@code source} itself. The block probe claims the edge of this
     * source, as the solver polls that edge.
     */
    private LambdaEdgeSource handedSource(LambdaSource source) {
        return sharedEdges ? shapeOf(source) : source;
    }

    /**
     * @return the interned {@link LambdaShape} of {@code source}
     * ({@link #SHARED_EDGES_OPTION}).
     */
    private LambdaShape shapeOf(LambdaSource source) {
        LambdaShape known = source.getShape();
        if (known != null) {
            return known;
        }
        LambdaShape shape = new LambdaShape(source.capturedCount(), source.getSamArgs());
        LambdaShape interned = shapes.putIfAbsent(shape, shape);
        LambdaShape result = interned == null ? shape : interned;
        source.setShape(result);
        return result;
    }

    /**
     * Passes the captured variables of {@code source} to the parameters of
     * {@code csCallee} ({@link #addCapturedArgFlows}) the first time a lambda
     * call edge of {@code source} to {@code csCallee} is offered under
     * {@link #SHARED_EDGES_OPTION}. Done here and not when the solver polls
     * the edge: an edge of the same call site, callee and shape from another
     * source may already be queued, and the solver drops the equal edge
     * without calling {@link #onNewCallEdge}.
     */
    private void passCapturedArgs(LambdaSource source, CSMethod csCallee) {
        int count = source.capturedCount();
        if (count - capturedShift(count, csCallee.getMethod()) == 0) {
            // no captured variable goes to a parameter (none, or only the
            // receiver, which goes to this)
            return;
        }
        if (addPassedCallee(capturedArgsPassed, source, csCallee)) {
            if (counters != null) {
                counters.capturedArgsPassed();
            }
            addCapturedArgFlows(source, csCallee);
        }
    }

    /**
     * Adds {@code csCallee} to the callees of {@code source}, as
     * {@code passed.computeIfAbsent(source, s -> Sets.newHybridSet())
     * .add(csCallee)} does, with the same draws of identity hash codes at
     * the same moments:
     * <ul>
     * <li>The map sees the same {@code computeIfAbsent} calls, so it hashes
     * the source first, and resizes and makes tree bins (whose ties draw
     * identity hash codes of the sources) at the same calls; a
     * {@code putIfAbsent} would add at the other end of a bin and make the
     * tree bin one source later. The mapping function draws none.
     * {@code replace} hashes the source again, whose parts have all drawn by
     * then, and only finds its present entry.
     * <li>First and second callee: {@link CSMethod} has identity equality,
     * and a hybrid set compares but does not hash up to its threshold of
     * eight elements; here the same comparison is made without the set.
     * <li>From the second callee on the value is the hybrid set, made by the
     * adds of the same callees in the same order. The ninth callee (or the
     * next add of a present one at eight) moves it into its hashed form,
     * which draws the eight in that order, then the added one.
     * </ul>
     *
     * @return whether {@code csCallee} is new for {@code source}
     */
    static boolean addPassedCallee(Map<LambdaSource, Object> passed,
                                   LambdaSource source, CSMethod csCallee) {
        Object callees = passed.computeIfAbsent(source, s -> NO_CALLEE);
        // after the map call, as the set's null check was; the sentinel then
        // stays in the map as the empty set did, and the next add replaces it
        Objects.requireNonNull(csCallee);
        if (callees == NO_CALLEE) {
            passed.replace(source, csCallee);
            return true;
        }
        if (callees instanceof CSMethod first) {
            if (first == csCallee) {
                return false;
            }
            Set<CSMethod> both = Sets.newHybridSet();
            both.add(first);
            both.add(csCallee);
            passed.replace(source, both);
            return true;
        }
        @SuppressWarnings("unchecked")
        Set<CSMethod> set = (Set<CSMethod>) callees;
        return set.add(csCallee);
    }

    /**
     * Adds the flows of the captured variables of {@code source}, read under
     * its context, to the leading parameters of {@code csCallee}; a captured
     * receiver of an instance method is passed to {@code this} instead, when
     * the edge is offered ({@link #addLambdaCallEdge}).
     */
    private void addCapturedArgFlows(LambdaSource source, CSMethod csCallee) {
        List<Var> capturedArgs = source.getIndy().getArgs();
        Context lambdaContext = source.getContext();
        Context calleeContext = csCallee.getContext();
        JMethod target = csCallee.getMethod();
        List<Var> targetParams = target.getIR().getParams();
        int shiftC = capturedShift(source.capturedCount(), target);
        for (int i = shiftC, j = 0; i < capturedArgs.size(); ++i, ++j) {
            solver.addPFGEdge(new PointerFlowEdge(
                    FlowKind.PARAMETER_PASSING,
                    csManager.getCSVar(lambdaContext, capturedArgs.get(i)),
                    csManager.getCSVar(calleeContext, targetParams.get(j))),
                    // filter spurious objects caused by imprecise lambda objects
                    targetParams.get(j).getType());
        }
    }

    /**
     * @return the number of leading captured variables not passed to
     * parameters: 1 if {@code target} is an instance method and the lambda
     * captured variables (the first is the receiver, passed to
     * {@code this}), otherwise 0.
     */
    private static int capturedShift(int capturedCount, JMethod target) {
        return capturedCount == 0 || target.isStatic() || target.isConstructor() ? 0 : 1;
    }

    /**
     * @return the objects of {@code objs} grouped by their type, in
     * first-seen order, packed ({@link ReceiverGroups#group}).
     */
    private static ReceiverGroups<Type, CSObj> groupByType(PointsToSet objs) {
        return ReceiverGroups.group(objs, obj -> obj.getObject().getType());
    }

    /**
     * Groups receivers by their context-sensitive callee for a target at a
     * call site, callees in first-seen order: a receiver whose type does not
     * dispatch the target is left out. {@link #addLambdaCallEdges} then adds
     * the same facts as {@link #addLambdaCallEdge} for each receiver object:
     * per callee, one points-to update of the callee's this variable with
     * the whole group, and (if the arguments fit) one call edge, instead of
     * one update and one equal edge per receiver object. The work list
     * merges updates of one pointer and the call graph keeps equal edges
     * once, so the points-to facts and call edges added are the same sets.
     * What may differ is the order of work-list entries and, when a pending
     * work-list entry merges a group with objects it already holds, the
     * internal representation (small set or bit set, hence the iteration
     * order) of the callee's this points-to set, and with the propagation
     * order the order in which objects get their indices. Neither changes
     * the solver's fixpoint, which does not depend on propagation order as
     * long as the plugins are monotone and the time limit is not hit.
     * <p>
     * Dispatch depends only on the receiver's type and the target, so the
     * receivers come grouped by type ({@link ReceiverGroups}) and each type
     * is dispatched once ({@link #enter}). A grouping over some slots of the
     * types sees the same receivers in the same order as one over every
     * type, as long as the slots left out are of types that do not dispatch
     * the target.
     * <p>
     * A lambda object whose type does not dispatch the target (its
     * functional method, abstract in its type) is a receiver of a method
     * reference to that method, such as {@code r1::run} on the lambda object
     * {@code r1}: the grouping lists it in {@link #lambdaReceivers}, and
     * {@link #addLambdaCallEdges} calls it as a call of its functional
     * method would ({@link #callLambda}). Its type is one that may dispatch
     * the target, so slots are kept for it as for a dispatching type.
     */
    private final class CalleeGrouper
            implements ReceiverGroups.Visitor<Type, CSObj, Object> {

        private final CSCallSite csCallSite;

        private final MethodRef targetRef;

        /**
         * Receives as known slots the slot of each visited type that
         * dispatches the target or may be the type of a lambda object
         * whose functional method it is, when the target is new to the
         * variable; otherwise null.
         */
        private final ReceiverTargets.@Nullable Target hits;

        /**
         * If {@link #hits} is not null: the slots visited, in order, or null
         * if every slot is.
         */
        private final int @Nullable [] visitedSlots;

        /**
         * Whether the dispatches count in {@link #enterCalls} and in the
         * {@link LambdaCounters} (not in the verify mode).
         */
        private final boolean counted;

        /**
         * The caller of the grouping for the {@link LambdaCounters}, one of
         * their {@code PATH_} constants.
         */
        private final int path;

        private final Map<CSMethod, PointsToSet> receiversByCallee = new LinkedHashMap<>();

        /**
         * The lambda objects whose type does not dispatch the target, in
         * grouping order; an immutable empty list until the first one.
         */
        private List<CSObj> lambdaReceivers = List.of();

        /**
         * If {@link #hits} is not null: the number of types visited.
         */
        private int visited;

        /**
         * The this variables of the callees of {@link #receiversByCallee} in
         * the map's order, to which {@link #addLambdaCallEdges} has added
         * their receivers in this event; null before that, or if the grouping
         * has few callees or is not shared. Goes with the grouping at the end
         * of the event.
         */
        private CSVar @Nullable [] thisVars;

        private CalleeGrouper(CSCallSite csCallSite, MethodRef targetRef,
                              ReceiverTargets.@Nullable Target hits,
                              int @Nullable [] visitedSlots, boolean counted, int path) {
            this.csCallSite = csCallSite;
            this.targetRef = targetRef;
            this.hits = hits;
            this.visitedSlots = visitedSlots;
            this.counted = counted;
            this.path = path;
        }

        /**
         * @return the method {@code type} dispatches for the target,
         * {@link #LAMBDA_RECEIVER} if it dispatches none but may be the type
         * of a lambda object whose functional method the target is
         * ({@link #mayBeLambdaReceiverType}), otherwise null.
         */
        @Override
        @Nullable
        public Object enter(Type type) {
            JMethod callee = hierarchy.dispatch(type, targetRef);
            if (counted) {
                ++enterCalls;
                if (counters != null) {
                    counters.enter(path, callee != null);
                }
            }
            Object state = callee != null ? callee
                    : mayBeLambdaReceiverType(type, targetRef) ? LAMBDA_RECEIVER : null;
            if (hits != null) {
                if (state != null) {
                    hits.addKnown(visitedSlots == null ? visited : visitedSlots[visited]);
                }
                ++visited;
            }
            return state;
        }

        @Override
        public void accept(Object state, CSObj recvObj) {
            if (state == LAMBDA_RECEIVER) {
                if (isLambdaObj(recvObj.getObject())) {
                    if (lambdaReceivers.isEmpty()) {
                        lambdaReceivers = new ArrayList<>();
                    }
                    lambdaReceivers.add(recvObj);
                }
                return;
            }
            JMethod callee = (JMethod) state;
            Context calleeCtx = selector.selectContext(csCallSite, recvObj, callee);
            receiversByCallee.computeIfAbsent(csManager.getCSMethod(calleeCtx, callee),
                    m -> solver.makePointsToSet()).addObject(recvObj);
        }
    }

    /**
     * @return whether {@code type}, which does not dispatch {@code targetRef},
     * may be the type of a lambda object whose functional method
     * {@code targetRef} is: an interface (the functional interface of a
     * lambda object) or a synthetic lambda class ({@link LambdaClasses}),
     * which is a subtype of the declaring class of {@code targetRef}, as
     * a type that dispatches it would be.
     */
    private boolean mayBeLambdaReceiverType(Type type, MethodRef targetRef) {
        if (!(type instanceof ClassType classType)) {
            return false;
        }
        JClass jclass = classType.getJClass();
        return (jclass.isInterface() || LambdaClasses.isLambdaClass(jclass))
                && hierarchy.isSubclass(targetRef.getDeclaringClass(), jclass);
    }

    /**
     * @return the receivers of {@code recvByType} (the grouping of a receiver
     * variable's whole points-to set, {@link #recvByType}) grouped by their
     * context-sensitive callee for {@code targetRef} at {@code csCallSite}
     * ({@link CalleeGrouper}). For a target the variable already has, only
     * the target's known slots are dispatched; otherwise every type is, or
     * the types that may dispatch it by their supertypes (during a drain
     * {@link ReceiverTypeIndexes}, else {@link OwnCallTypeIndexes}), and
     * the slots of the types that dispatch it or may be lambda receivers
     * become its known slots. The dispatches made count in the
     * {@link LambdaCounters} under {@link LambdaCounters#PATH_CALL}.
     */
    private CalleeGrouper groupKnownByCallee(
            CSCallSite csCallSite, MethodRef targetRef,
            ReceiverGroups<Type, CSObj> recvByType, ReceiverTargets targets) {
        enterFullScan += recvByType.keyCount();
        ReceiverTargets.Target target = targets.get(targetRef);
        CalleeGrouper grouper;
        if (target == null) {
            // before the target is added: if this throws, it is absent
            ReceiverTypeIndexes.Slots slots = !receiverTypeIndexes ? null
                    : drainingLambdaReceiverCalls
                    ? typeIndexes.slotsFor(recvByType, targetRef.getDeclaringClass())
                    : ownTypeIndexes.slotsFor(recvByType, targetRef.getDeclaringClass());
            target = targets.add(targetRef);
            grouper = new CalleeGrouper(csCallSite, targetRef, target,
                    slots == null ? null : slots.slots(), true, LambdaCounters.PATH_CALL);
            if (slots == null) {
                recvByType.forEachGroup(grouper);
            } else {
                recvByType.forEachGroup(slots.slots(), slots.count(), grouper);
            }
        } else {
            grouper = new CalleeGrouper(csCallSite, targetRef, null, null, true,
                    LambdaCounters.PATH_CALL);
            recvByType.forEachGroup(target.knownSlots(), target.knownCount(), grouper);
        }
        if (verifier != null) {
            verifier.checkInversion(csCallSite, targetRef, recvByType, grouper);
        }
        return grouper;
    }

    /**
     * @return the receivers of {@code ptsByType} (the grouping of the new
     * points-to set of {@link #event}) grouped by their context-sensitive
     * callee for {@code target} at {@code csCallSite}
     * ({@link CalleeGrouper}), dispatching only the target's delta slots
     * ({@link #matchTargets}). {@code path} names the caller for the
     * {@link LambdaCounters}.
     */
    private CalleeGrouper groupDeltaByCallee(
            CSCallSite csCallSite, ReceiverTargets.Target target,
            ReceiverGroups<Type, CSObj> ptsByType, int path) {
        enterFullScan += ptsByType.keyCount();
        CalleeGrouper grouper = new CalleeGrouper(
                csCallSite, target.ref(), null, null, true, path);
        ptsByType.forEachGroup(target.deltaSlots(), target.deltaCount(event), grouper);
        if (verifier != null) {
            verifier.checkInversion(csCallSite, target.ref(), ptsByType, grouper);
        }
        return grouper;
    }

    /**
     * Gives each target of {@code targets} its delta slots of {@link #event}
     * in {@code ptsByType}, and its known slots of the types new to the
     * variable's grouping {@code known} (those at {@code knownSize} or
     * later, where {@code ptsByType} was appended): per type, in slot order,
     * the targets declared in the type's class, its superclasses, their
     * superinterfaces or {@code java.lang.Object}, the only declaring
     * classes for which {@link ClassHierarchy#dispatch} may find a method
     * (it requires the receiver class to be a subclass of the target's
     * declaring class).
     * If {@code before} is not null, {@code known} is not an extension of the
     * variable's old grouping {@code before} but another grouping
     * ({@link ReceiverGroupCache.Advance#slotsKept}): the new types are those
     * absent from {@code before}, their known slots are those of
     * {@code known}, added unordered after {@link ReceiverTargets#remapKnown}.
     */
    private void matchTargets(ReceiverTargets targets, ReceiverGroups<Type, CSObj> ptsByType,
                              ReceiverGroups<Type, CSObj> known, int knownSize,
                              @Nullable ReceiverGroups<Type, CSObj> before) {
        for (int slot = 0; slot < ptsByType.keyCount(); ++slot) {
            Type type = ptsByType.keyAt(slot);
            int newKnownSlot;
            if (before == null) {
                int knownSlot = known.slotOf(type);
                // the known slots of a target cover the types the variable had
                newKnownSlot = knownSlot >= knownSize ? knownSlot : -1;
            } else {
                newKnownSlot = before.slotOf(type) < 0 ? requireSlot(known, type) : -1;
            }
            JClass receiverClass = type instanceof ClassType classType
                    ? classType.getJClass()
                    : type instanceof ArrayType ? objectClass : null;
            for (JClass c = receiverClass; c != null; c = c.getSuperClass()) {
                matchDeclaringClass(targets, c, slot, newKnownSlot);
                for (JClass iface : c.getInterfaces()) {
                    matchInterface(targets, iface, slot, newKnownSlot);
                }
            }
            matchDeclaringClass(targets, objectClass, slot, newKnownSlot);
        }
    }

    private void matchInterface(ReceiverTargets targets, JClass iface,
                                int slot, int newKnownSlot) {
        matchDeclaringClass(targets, iface, slot, newKnownSlot);
        for (JClass superIface : iface.getInterfaces()) {
            matchInterface(targets, superIface, slot, newKnownSlot);
        }
    }

    private void matchDeclaringClass(ReceiverTargets targets, JClass declaringClass,
                                     int slot, int newKnownSlot) {
        for (ReceiverTargets.Target target = targets.declaredIn(declaringClass);
                target != null; target = target.nextInClass()) {
            target.addDelta(event, slot);
            if (newKnownSlot >= 0) {
                target.addKnown(newKnownSlot);
            }
        }
    }

    /**
     * Adds the facts of {@code receiversByCallee} (a {@link CalleeGrouper}
     * grouping for the call site and target of the instance invocation at
     * {@code csCallSite} on the lambda objects of {@code source})
     * for that invocation: per callee, in the map's order, the points-to update
     * of the callee's this variable and, if the arguments fit, the call edge.
     * The map and its sets are only read, so one grouping may serve several
     * invocations whose grouping it equals. The grouping's lambda receivers
     * are queued for {@link #callLambda} ({@link #queueLambdaReceiverCalls}).
     * {@code path} is the edge path for the counters.
     */
    private void addLambdaCallEdges(
            CSCallSite csCallSite, LambdaSource source, PointsToSet recvObjs,
            CalleeGrouper grouping, int path) {
        Map<CSMethod, PointsToSet> receiversByCallee = grouping.receiversByCallee;
        if (verifier != null) {
            verifier.checkGrouping(csCallSite, recvObjs, targetRefOf(source), source,
                    receiversByCallee);
        }
        int argsToStatic = argsToStatic(csCallSite, source);
        int argsToInstance = argsToInstance(csCallSite, source);
        queueLambdaReceiverCalls(csCallSite, source, grouping);
        // the block probe sees the grouping as one batch: its targets are
        // instance methods, so its class is that of the source
        CallBlockProbe probe = solver.getCallBlockProbe();
        CallBlockProbe.Batch batch = probe == null || receiversByCallee.isEmpty() ? null
                : probe.begin(csCallSite.getCallSite(), LambdaCallEdge.probeClass(source,
                        receiversByCallee.keySet().iterator().next().getMethod()));
        CSVar[] knownThisVars = grouping.thisVars;
        CSVar[] newThisVars = knownThisVars == null && path == LambdaCounters.PATH_SHARED
                && receiversByCallee.size() >= thisVarsMinCallees
                ? new CSVar[receiversByCallee.size()] : null;
        int calleeIndex = 0;
        for (Map.Entry<CSMethod, PointsToSet> entry : receiversByCallee.entrySet()) {
            CSMethod csCallee = entry.getKey();
            PointsToSet receivers = entry.getValue();
            JMethod callee = csCallee.getMethod();
            if (counters != null) {
                // read before the update, without creating a points-to set;
                // getCSVar creates the variable the update would create
                // next, so the counters change no order
                PointsToSet thisPts = csManager.getCSVar(csCallee.getContext(),
                        callee.getIR().getThis()).getPointsToSet();
                if (thisPts != null && containsAll(thisPts, receivers)) {
                    counters.redundantThisUpdate();
                }
            }
            // pass receiver objects to 'this' variable of callee
            if (knownThisVars != null) {
                boolean spared = solver.addPointsToAgain(knownThisVars[calleeIndex], receivers);
                if (counters != null) {
                    counters.thisUpdateAgain(spared);
                }
            } else {
                CSVar thisVar = csManager.getCSVar(csCallee.getContext(),
                        callee.getIR().getThis());
                if (newThisVars != null) {
                    newThisVars[calleeIndex] = thisVar;
                }
                solver.addPointsTo(thisVar, receivers);
            }
            ++calleeIndex;
            if (counters != null) {
                counters.thisUpdate(csCallee.getContext(), callee);
            }
            if (fitsParameterCount(callee, argsToStatic, argsToInstance)) {
                if (counters != null) {
                    counters.edgeOffered();
                }
                if (batch != null) {
                    LambdaCallEdge callEdge = new LambdaCallEdge(csCallSite, csCallee,
                            handedSource(source));
                    LambdaCallEdge unlinked = csCallSite.getEdges().contains(callEdge)
                            ? null : callEdge;
                    receivers.forEach(recvObj -> batch.offer(recvObj, csCallee, unlinked));
                }
                offerLambdaCallEdge(csCallSite, csCallee, source, path);
            }
        }
        if (newThisVars != null) {
            grouping.thisVars = newThisVars;
        }
        if (probe != null && batch != null) {
            probe.end(batch);
        }
    }

    /**
     * @return the objects of the new points-to set {@code pts} grouped by
     * type ({@link #groupByType}); only read, as another event with an equal
     * set may get the same grouping ({@link LambdaDeltaGroups})
     */
    private ReceiverGroups<Type, CSObj> deltaByType(PointsToSet pts) {
        LambdaDeltaGroups cache = deltaGroups;
        if (cache == null || pts.size() < deltaGroupsMinObjects) {
            return groupByType(pts);
        }
        ReceiverGroups<Type, CSObj> kept = cache.find(pts);
        if (counters != null) {
            counters.largeDelta(kept != null, pts.size());
        }
        if (kept != null && verifier != null) {
            verifier.checkKeptGrouping(kept, pts);
        }
        return kept != null ? kept : cache.group(pts);
    }

    private void clearDeltaGroups() {
        if (deltaGroups != null) {
            deltaGroups.clear();
        }
    }

    @Override
    public void onPhaseFinish() {
        ownTypeIndexes.clear();
        clearDeltaGroups();
        if (verifier != null) {
            verifier.checkState("phase end");
        }
    }

    /**
     * Drops the caches that only serve the solve ({@link #lambdaObjs},
     * {@link #invoInfos}, {@link #recvByType}, {@link #targetsByVar} and the
     * interning maps of the edge sources; the edges keep their sources): after
     * the release the solver refuses new methods, points-to sets and call
     * edges, so none of them is read again. The verify mode's finish check,
     * which reads the solver state and the size of {@link #recvByType}, runs
     * first.
     */
    @Override
    public void onRelease() {
        ownTypeIndexes.clear();
        checkFinish();
        logCounters();
        clearDeltaGroups();
        lambdaObjs.clear();
        invoInfos.clear();
        recvByType.clear();
        receiverGroups.clear();
        nonCapturingSources.clear();
        capturingSources.clear();
        chainedSources.clear();
        chainedCalls.clear();
        targetsByVar.clear();
    }

    @Override
    public void onFinish() {
        ownTypeIndexes.clear();
        checkFinish();
        logCounters();
        recvByType.clear();
        receiverGroups.clear();
        targetsByVar.clear();
    }

    /**
     * Logs the counters once, at the first of {@link #onRelease} and
     * {@link #onFinish}, while {@link #invoInfos} still holds the receiver
     * variables.
     */
    private void logCounters() {
        LambdaCounters c = counters;
        if (c != null && !countersLogged) {
            logger.info("Lambda counters: {}", countersLine(c));
            // keep only the counts: drop the last event's callees
            c.startEvent();
            countersLogged = true;
        }
    }

    /**
     * Logs the counters so far at a census during the solve; reads only.
     */
    @Override
    public void onCensus() {
        LambdaCounters c = counters;
        if (c != null && !countersLogged) {
            logger.info("Lambda counters at the census: {}", countersLine(c));
        }
    }

    /**
     * @return the line of {@code c} with the receiver variables that
     * {@link #invoInfos} holds now.
     */
    private String countersLine(LambdaCounters c) {
        List<Integer> infoCounts = new ArrayList<>();
        invoInfos.values().forEach(infos -> infoCounts.add(infos.size()));
        long[] dups = sourceDupEdges();
        return c.line(infoCounts) + " source_dup_edges=" + (dups[0] + dups[1])
                + " source_dup_capturing=" + dups[0] + " source_dup_noncapturing=" + dups[1]
                + (receiverGroups.isShared() ? " " + receiverGroups.countsLine() : "");
    }

    /**
     * Counts the lambda call edges of the call graph whose call site,
     * callee and {@link LambdaShape} an earlier edge of the same call site
     * has with another source: the edges the option
     * {@link #SHARED_EDGES_OPTION} does not store. One read-only walk over
     * the call graph, for the counters only.
     *
     * @return the counts of capturing and of non-capturing such edges
     */
    private long[] sourceDupEdges() {
        long[] dups = new long[2];
        // per callee over its stored in-edges: creates no call site
        Set<LambdaCallEdge> seen = new HashSet<>();
        CallGraph<CSCallSite, CSMethod> callGraph = solver.getCallGraph();
        callGraph.reachableMethods().forEach(csMethod -> {
            seen.clear();
            for (Edge<CSCallSite, CSMethod> edge : csMethod.getEdges()) {
                if (edge instanceof LambdaCallEdge lambdaEdge) {
                    LambdaEdgeSource source = lambdaEdge.getSource();
                    LambdaShape shape = new LambdaShape(
                            source.capturedCount(), source.getSamArgs());
                    if (!seen.add(new LambdaCallEdge(edge.getCallSite(), csMethod, shape))) {
                        ++dups[source.capturedCount() > 0 ? 0 : 1];
                    }
                }
            }
        });
        return dups;
    }

    /**
     * Runs the verify mode's finish check once, at the first of
     * {@link #onRelease} and {@link #onFinish}.
     */
    private void checkFinish() {
        if (verifier != null) {
            verifier.checkChainedPairs("finish");
            verifier.checkState("finish");
            verifier = null;
        }
    }

    /**
     * Verify mode of {@link #addLambdaCallEdges} (-Dspd.lambda.verify=true).
     * Beside each grouped call, the per-object path of
     * {@link #addLambdaCallEdge} is replayed without side effects: per
     * receiver object it dispatches, selects the callee context and records
     * the fact "receiver in this of the callee" and, if the arguments fit,
     * the edge "call site to callee". (a) Per call, the facts and edges of
     * the per-object path must equal those of the grouped path. (b) Every
     * recorded fact and edge must hold in the solver state whenever the work
     * list is empty (each phase end and the finish), unless a time limit is
     * set (the solver may then stop with a non-empty work list). Any
     * difference throws.
     */
    private final class GroupingVerifier {

        private record ThisFact(CSMethod callee, CSObj recv) {
        }

        private record CallFact(CSCallSite callSite, CSMethod callee) {
        }

        private final boolean stateChecks;

        private final Set<ThisFact> pendingThis = new HashSet<>();

        private final Set<CallFact> pendingCalls = new HashSet<>();

        private long calls;

        private long facts;

        private long checkedFacts;

        /**
         * Whether the next grouped call may lack the difference of the
         * points-to set being propagated (see {@link #recvByType}): its
         * facts must then be a subset of the per-object ones; the missing
         * ones are covered by the state checks. Set right before that call
         * and reset by {@link #checkGrouping}.
         */
        private boolean partial;

        private long partialCalls;

        private long partialMissing;

        private long inversionChecks;

        private long receiverCallChecks;

        private long keptGroupingChecks;

        /**
         * The chained pairs that {@link #checkChainedPairs(String)} visited,
         * over all its calls.
         */
        private long chainedPairChecks;

        private GroupingVerifier(boolean stateChecks) {
            this.stateChecks = stateChecks;
        }

        private void setPartial(boolean partial) {
            this.partial = partial;
        }

        private void checkGrouping(
                CSCallSite csCallSite, PointsToSet recvObjs, MethodRef targetRef,
                LambdaSource source, Map<CSMethod, PointsToSet> receiversByCallee) {
            Set<ThisFact> original = new HashSet<>();
            Set<CallFact> originalEdges = new HashSet<>();
            for (CSObj recvObj : recvObjs) {
                JMethod callee = hierarchy.dispatch(recvObj.getObject().getType(), targetRef);
                if (callee == null) {
                    continue;
                }
                Context calleeCtx = selector.selectContext(csCallSite, recvObj, callee);
                CSMethod csCallee = csManager.getCSMethod(calleeCtx, callee);
                original.add(new ThisFact(csCallee, recvObj));
                if (fitsParameterCount(csCallSite, source, callee)) {
                    originalEdges.add(new CallFact(csCallSite, csCallee));
                }
            }
            Set<ThisFact> grouped = new HashSet<>();
            Set<CallFact> groupedEdges = new HashSet<>();
            receiversByCallee.forEach((csCallee, receivers) -> {
                if (fitsParameterCount(csCallSite, source, csCallee.getMethod())) {
                    groupedEdges.add(new CallFact(csCallSite, csCallee));
                }
                receivers.forEach(recv -> grouped.add(new ThisFact(csCallee, recv)));
            });
            boolean same = partial
                    ? original.containsAll(grouped) && originalEdges.containsAll(groupedEdges)
                    : original.equals(grouped) && originalEdges.equals(groupedEdges);
            if (!same) {
                throw new AnalysisException("[spd] lambda verify: grouped facts differ at "
                        + csCallSite + " (partial=" + partial + "): per-object "
                        + original.size() + "/" + originalEdges.size() + ", grouped "
                        + grouped.size() + "/" + groupedEdges.size());
            }
            if (partial) {
                ++partialCalls;
                partialMissing += original.size() - grouped.size()
                        + originalEdges.size() - groupedEdges.size();
                partial = false;
            }
            ++calls;
            facts += original.size() + originalEdges.size();
            if (stateChecks) {
                pendingThis.addAll(original);
                pendingCalls.addAll(originalEdges);
            }
            if (Long.bitCount(calls) == 1 && calls >= 1024) {
                System.out.println("[spd] lambda verify progress " + counts());
            }
        }

        /**
         * (c) A grouping that dispatched only some slots of {@code groups}
         * must equal, callees, receivers and lambda receivers in the same
         * order, the grouping that dispatches every type of {@code groups}.
         */
        private void checkInversion(
                CSCallSite csCallSite, MethodRef targetRef, ReceiverGroups<Type, CSObj> groups,
                CalleeGrouper grouping) {
            CalleeGrouper everyType = new CalleeGrouper(csCallSite, targetRef, null, null, false,
                    LambdaCounters.PATH_CALL);
            groups.forEachGroup(everyType);
            if (!orderOf(everyType.receiversByCallee).equals(orderOf(grouping.receiversByCallee))
                    || !everyType.lambdaReceivers.equals(grouping.lambdaReceivers)) {
                throw new AnalysisException("[spd] lambda verify: grouping of " + targetRef
                        + " at " + csCallSite + " differs from the one over every type: "
                        + everyType.receiversByCallee + " " + everyType.lambdaReceivers
                        + " vs " + grouping.receiversByCallee + " " + grouping.lambdaReceivers);
            }
            ++inversionChecks;
        }

        /**
         * (e) The kept grouping that an event takes for its new points-to
         * set {@code pts} must equal, types and objects in the same order, a
         * new grouping of that set.
         */
        private void checkKeptGrouping(ReceiverGroups<Type, CSObj> kept, PointsToSet pts) {
            if (!orderOf(kept).equals(orderOf(groupByType(pts)))) {
                throw new AnalysisException("[spd] lambda verify: the kept grouping differs"
                        + " from that of the new points-to set of " + pts.size() + " objects");
            }
            ++keptGroupingChecks;
        }

        /**
         * @return the types and objects of {@code groups}, each type followed
         * by its objects.
         */
        private static List<Object> orderOf(ReceiverGroups<Type, CSObj> groups) {
            List<Object> order = new ArrayList<>();
            groups.forEachGroup(new ReceiverGroups.Visitor<Type, CSObj, Type>() {
                @Override
                public Type enter(Type key) {
                    order.add(key);
                    return key;
                }

                @Override
                public void accept(Type state, CSObj obj) {
                    order.add(obj);
                }
            });
            return order;
        }

        /**
         * @return per callee in order, the callee followed by its receivers
         * in iteration order.
         */
        private static List<List<Object>> orderOf(Map<CSMethod, PointsToSet> receiversByCallee) {
            List<List<Object>> order = new ArrayList<>(receiversByCallee.size());
            receiversByCallee.forEach((callee, receivers) -> {
                List<Object> entry = new ArrayList<>(1 + receivers.size());
                entry.add(callee);
                receivers.forEach(entry::add);
                order.add(entry);
            });
            return order;
        }

        private void checkState(String when) {
            for (ThisFact f : pendingThis) {
                CSVar thisVar = csManager.getCSVar(f.callee().getContext(),
                        f.callee().getMethod().getIR().getThis());
                if (!solver.getPointsToSetOf(thisVar).contains(f.recv())) {
                    throw new AnalysisException("[spd] lambda verify: " + when + ": "
                            + f.recv() + " missing in this of " + f.callee());
                }
            }
            for (CallFact f : pendingCalls) {
                if (!solver.getCallGraph().getCalleesOf(f.callSite()).contains(f.callee())) {
                    throw new AnalysisException("[spd] lambda verify: " + when + ": edge "
                            + f.callSite() + " -> " + f.callee() + " missing");
                }
            }
            checkedFacts += pendingThis.size() + pendingCalls.size();
            pendingThis.clear();
            pendingCalls.clear();
            if (stateChecks) {
                checkLambdaReceiverCalls(when);
            }
            System.out.println("[spd] lambda verify " + when + " OK " + counts());
        }

        /**
         * (f) No pair of a call site and a chained source is twice in the
         * invocations of a receiver variable ({@link #invoInfos}), which
         * {@link InstanceInvoInfos.InsertionOrdered} relies on. Pairs of two
         * variables need no comparison: {@link #callLambda} derives the
         * receiver variable of a chained call from its source alone (the
         * first captured variable under the source's context, or the first
         * argument), so equal pairs are of one variable. Independent of
         * {@link #chainedCalls}: compares the pairs themselves, those of one
         * {@link #chainedPairKey}. Draws no identity hash code apart from
         * class loading at its first call: the keys and their map hash
         * numbers only, pairs are compared by equals, and there is no lambda
         * or record, whose linkage would draw some.
         */
        private void checkChainedPairs(String when) {
            for (InstanceInvoInfos infos : invoInfos.values()) {
                if (infos.size() >= 2) {
                    checkChainedPairs(when, infos);
                }
            }
        }

        /**
         * {@link #checkChainedPairs(String)} for the invocations of one
         * receiver variable.
         */
        private void checkChainedPairs(String when, InstanceInvoInfos infos) {
            // per key its pairs: call site, source, call site, source, ...
            Map<Long, List<Object>> pairsByKey = new HashMap<>();
            HashOrderPairSet.Visitor<CSCallSite, LambdaSource> visitor =
                    new HashOrderPairSet.Visitor<>() {
                @Override
                public void visit(CSCallSite csCallSite, LambdaSource source) {
                    if (source.isChained()) {
                        Long key = chainedPairKey(csCallSite, source);
                        List<Object> pairs = pairsByKey.get(key);
                        if (pairs == null) {
                            pairs = new ArrayList<>(2);
                            pairsByKey.put(key, pairs);
                        }
                        for (int i = 0; i < pairs.size(); i += 2) {
                            if (csCallSite.equals(pairs.get(i))
                                    && source.equals(pairs.get(i + 1))) {
                                throw new AnalysisException("[spd] lambda verify: " + when
                                        + ": chained pair twice: " + csCallSite + ", " + source);
                            }
                        }
                        pairs.add(csCallSite);
                        pairs.add(source);
                        ++chainedPairChecks;
                    }
                }
            };
            infos.forEach(visitor);
        }

        /**
         * @return a number equal for equal pairs, made of indexes and of
         * hash codes of strings only.
         */
        private static long chainedPairKey(CSCallSite csCallSite, LambdaSource source) {
            Invoke invoke = csCallSite.getCallSite();
            long key = invoke.getContainer().getSignature().hashCode();
            key = key * 0x9E3779B97F4A7C15L + invoke.getIndex();
            key = key * 0x9E3779B97F4A7C15L
                    + getMethodHandle(source.getIndy()).getMethodRef().getName().hashCode();
            for (int i = 0; i < source.samArgCount(); ++i) {
                key = key * 0x9E3779B97F4A7C15L + source.samArg(i).getIndex();
            }
            return key;
        }

        /**
         * (d) No lambda receiver call is left queued, and every one is
         * made: per invocation of {@link #invoInfos}, each lambda object of
         * the receiver variable's points-to set whose type does not dispatch
         * the target ({@link CalleeGrouper}) and that passes the filters of
         * {@link #drainLambdaReceiverCalls} and {@link #callLambda} must have
         * its call in {@link #chainedCalls}.
         */
        private void checkLambdaReceiverCalls(String when) {
            if (!lambdaReceiverCalls.isEmpty()) {
                throw new AnalysisException("[spd] lambda verify: " + when + ": "
                        + lambdaReceiverCalls.stream().mapToInt(c -> c.recvs().size()).sum()
                        + " lambda receiver calls left queued");
            }
            invoInfos.forEach((csRecvVar, infos) -> {
                PointsToSet pts = solver.getPointsToSetOf(csRecvVar);
                infos.forEach((csCallSite, outer) -> {
                    MethodRef targetRef = targetRefOf(outer);
                    for (CSObj recv : pts) {
                        checkLambdaReceiverCall(when, recv, csCallSite, outer, targetRef);
                    }
                });
            });
        }

        private void checkLambdaReceiverCall(String when, CSObj recv, CSCallSite csCallSite,
                                             LambdaSource outer, MethodRef targetRef) {
            Type type = recv.getObject().getType();
            if (!isLambdaObj(recv.getObject()) || hierarchy.dispatch(type, targetRef) != null
                    || !mayBeLambdaReceiverType(type, targetRef)) {
                return;
            }
            List<CSVar> args = forwardedArgs(csCallSite, outer);
            InvokeDynamic indy = (InvokeDynamic) ((Invoke) ((MockObj) recv.getObject())
                    .getAllocation()).getInvokeExp();
            if (args.size() != targetRef.getParameterTypes().size()
                    || !indy.getMethodName().equals(targetRef.getName())
                    || !hasReceiver(indy, args)) {
                return;
            }
            LambdaSource expected = chainedSources.find(indy,
                    capturedArgsContext(indy, recv.getContext()), args);
            if (expected == null || !chainedCalls.contains(csCallSite, expected)) {
                throw new AnalysisException("[spd] lambda verify: " + when
                        + ": lambda receiver call of " + recv + " at " + csCallSite
                        + " by " + outer + " missing");
            }
            ++receiverCallChecks;
        }

        private String counts() {
            long cachedObjs = 0;
            long cachedTypes = 0;
            // a grouping shared by several variables counts once
            Set<ReceiverGroups<Type, CSObj>> seen = Collections.newSetFromMap(
                    new IdentityHashMap<>());
            for (ReceiverGroupCache.Entry<Type, CSObj> entry : recvByType.values()) {
                ReceiverGroups<Type, CSObj> byType = entry.groups();
                if (seen.add(byType)) {
                    cachedTypes += byType.keyCount();
                    cachedObjs += byType.objectCount();
                }
            }
            return "calls=" + calls + " facts=" + facts + " partialCalls=" + partialCalls
                    + " partialMissing=" + partialMissing + " stateChecks=" + stateChecks
                    + " checkedFacts=" + checkedFacts + " cachedVars=" + recvByType.size()
                    + " cachedTypes=" + cachedTypes + " cachedObjs=" + cachedObjs
                    + " inversionChecks=" + inversionChecks
                    + " receiverCallChecks=" + receiverCallChecks
                    + " keptGroupingChecks=" + keptGroupingChecks + " enterCalls=" + enterCalls
                    + " enterFullScan=" + enterFullScan;
        }
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (edge instanceof LambdaCallEdge lambdaCallEdge) {
            if (counters != null) {
                counters.edgeNew();
            }
            CSCallSite csCallSite = lambdaCallEdge.getCallSite();
            CSMethod csCallee = lambdaCallEdge.getCallee();
            Context calleeContext = csCallee.getContext();
            LambdaEdgeSource source = lambdaCallEdge.getSource();
            int capturedCount = source.capturedCount();
            JMethod target = csCallee.getMethod();
            // pass arguments captured at invokedynamic; under the option
            // lambda-shared-edges the edge carries only its shape, and the
            // offer passed them (passCapturedArgs)
            if (source instanceof LambdaSource lambdaSource) {
                addCapturedArgFlows(lambdaSource, csCallee);
            }
            List<Var> targetParams = target.getIR().getParams();
            // the actual arguments follow the captured ones passed to parameters
            int j = capturedCount - capturedShift(capturedCount, target);
            // pass arguments from actual invocation site
            int shiftA; // shift of actual arguments
            if (capturedCount == 0 &&
                    !target.isStatic() && !target.isConstructor()) {
                // target is instance method and there is no any captured arguments,
                // then the first argument at actual invocation site must be
                // the receiver object, which has been passed to target's
                // this variable when adding call edge. So we can also skip it.
                shiftA = 1;
            } else {
                shiftA = 0;
            }
            Invoke invoke = csCallSite.getCallSite();
            Context callerContext = csCallSite.getContext();
            LambdaSource chained = source instanceof LambdaSource s && s.isChained()
                    ? s : null;
            List<CSVar> forwarded = chained == null ? source.getSamArgs() : null;
            if (chained != null) {
                // a call through a method reference: pass the arguments the
                // method reference passes to the lambda's functional method,
                // read from the source without making a list
                for (int i = shiftA; i < chained.samArgCount(); ++i, ++j) {
                    solver.addPFGEdge(new PointerFlowEdge(
                            FlowKind.PARAMETER_PASSING,
                            chained.samArg(i),
                            csManager.getCSVar(calleeContext, targetParams.get(j))),
                            // filter spurious objects caused by imprecise lambda objects
                            targetParams.get(j).getType());
                }
            } else if (forwarded == null) {
                List<Var> actualArgs = invoke.getInvokeExp().getArgs();
                for (int i = shiftA; i < actualArgs.size(); ++i, ++j) {
                    solver.addPFGEdge(new PointerFlowEdge(
                            FlowKind.PARAMETER_PASSING,
                            csManager.getCSVar(callerContext, actualArgs.get(i)),
                            csManager.getCSVar(calleeContext, targetParams.get(j))),
                            // filter spurious objects caused by imprecise lambda objects
                             targetParams.get(j).getType());
                }
            } else {
                // a call through a method reference, of an edge that holds
                // its shape: pass the arguments the method reference passes
                // to the lambda's functional method
                for (int i = shiftA; i < forwarded.size(); ++i, ++j) {
                    solver.addPFGEdge(new PointerFlowEdge(
                            FlowKind.PARAMETER_PASSING,
                            forwarded.get(i),
                            csManager.getCSVar(calleeContext, targetParams.get(j))),
                            // filter spurious objects caused by imprecise lambda objects
                            targetParams.get(j).getType());
                }
            }
            // pass return value
            Var result = invoke.getResult();
            if (result != null) {
                CSVar csResult = csManager.getCSVar(callerContext, result);
                target.getIR().getReturnVars().forEach(ret -> {
                    CSVar csRet = csManager.getCSVar(calleeContext, ret);
                    solver.addPFGEdge(new PointerFlowEdge(
                            FlowKind.RETURN, csRet, csResult),
                            // filter spurious objects caused by imprecise lambda objects
                            result.getType());
                });
            }
        }
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        InstanceInvoInfos infos = invoInfos.get(csVar);
        if (infos == null) {
            return;
        }
        ownTypeIndexes.clear();
        if (counters != null) {
            counters.startEvent();
        }
        boolean completed = false;
        try {
            addNewReceiverFacts(csVar, pts, infos);
            completed = true;
        } finally {
            finishEvent(completed);
        }
    }

    /**
     * The facts of {@link #onNewPointsToSet} for the new points-to set
     * {@code pts} of the lambda receiver variable {@code csVar}, whose
     * invocations are {@code infos}.
     */
    private void addNewReceiverFacts(CSVar csVar, PointsToSet pts, InstanceInvoInfos infos) {
        // grouped once per new points-to set, shared by every lambda
        // invocation on this receiver variable, and appended to the
        // variable's cached grouping (present since its first invocation)
        ReceiverGroups<Type, CSObj> ptsByType = deltaByType(pts);
        ReceiverGroupCache.Entry<Type, CSObj> held = Objects.requireNonNull(
                recvByType.get(csVar), "no receiver grouping for a lambda receiver variable");
        ReceiverTargets targets = Objects.requireNonNull(targetsByVar.get(csVar),
                "no targets for a lambda receiver variable");
        ReceiverGroups<Type, CSObj> before = held.groups();
        int knownSize = before.keyCount();
        long thisEvent;
        if (!receiverGroups.isShared()) {
            before.appendAll(ptsByType);
            thisEvent = ++event;
            matchTargets(targets, ptsByType, before, knownSize, null);
        } else {
            PointsToSet varPts = solver.getPointsToSetOf(csVar);
            ReceiverGroupCache.Advance<Type, CSObj> advance = receiverGroups.advance(
                    held, varPts, varPts.size(), ptsByType, pts.size(),
                    () -> groupByType(varPts));
            ReceiverGroups<Type, CSObj> cached = advance.entry().groups();
            if (advance.entry() != held) {
                recvByType.put(csVar, advance.entry());
            }
            thisEvent = ++event;
            if (advance.slotsKept()) {
                matchTargets(targets, ptsByType, cached, knownSize, null);
            } else {
                // the grouping of another variable or a new one: the types
                // of before and those of the difference, in other slots
                targets.remapKnown(before, cached);
                matchTargets(targets, ptsByType, cached, knownSize, before);
                targets.sortKnown();
            }
        }
        // handle the case of that new objects reach base variable
        // of lambda invocation
        if (callSiteFreeContexts && infos.size() > 1) {
            addEventLambdaCallEdges(infos, pts, ptsByType, targets);
        } else {
            infos.forEach((csCallSite, source) -> addLambdaCallEdges(
                    csCallSite, source, pts, groupDeltaByCallee(
                            csCallSite, targetOf(targets, targetRefOf(source)), ptsByType,
                            LambdaCounters.PATH_NEW_PTS), LambdaCounters.PATH_NEW_PTS));
        }
        targets.dropDeltas();
        // the delta slots belong to one event at a time: a nested event
        // would have replaced them before the groupings above read them
        if (event != thisEvent) {
            throw new IllegalStateException("lambda receiver event " + thisEvent
                    + " interrupted by event " + event);
        }
    }

    /**
     * @return the slot of {@code type} in {@code groups}, which holds the
     * content of a receiver variable's points-to set
     * @throws IllegalStateException if the type is absent: the variable's
     *                               targets would lose receivers
     */
    private static int requireSlot(ReceiverGroups<Type, CSObj> groups, Type type) {
        int slot = groups.slotOf(type);
        if (slot < 0) {
            throw new IllegalStateException("receiver type " + type
                    + " missing from the shared receiver grouping");
        }
        return slot;
    }

    /**
     * @return the target method reference of the instance invocations on
     * the lambda objects of {@code source}: that of the method handle of
     * its invokedynamic.
     */
    private static MethodRef targetRefOf(LambdaSource source) {
        return getMethodHandle(source.getIndy()).getMethodRef();
    }

    /**
     * @return the target of {@code targetRef} among {@code targets}, the
     * targets of a receiver variable, which got it with the first invocation
     * of {@code targetRef} on the variable.
     */
    private static ReceiverTargets.Target targetOf(
            ReceiverTargets targets, MethodRef targetRef) {
        return Objects.requireNonNull(targets.get(targetRef),
                "no target for a lambda invocation");
    }

    /**
     * {@link #addSharedLambdaCallEdges}; an event of at least
     * {@link #eventEdgesMinInvocations} invocations does not queue an edge
     * again that {@link LambdaEventEdges} knows: an equal edge is queued again
     * if the event offered edges of another call site in between, if its
     * shape is beyond the shapes kept of the call site, or if the table is at
     * its bound. Two invocations with different sources offer equal edges
     * only under {@link #SHARED_EDGES_OPTION}. Without
     * {@link #EDGE_PREFILTER_OPTION} every edge is queued, and with the block
     * probe, which counts the polled edges, too.
     */
    private void addEventLambdaCallEdges(
            InstanceInvoInfos infos, PointsToSet pts,
            ReceiverGroups<Type, CSObj> ptsByType, ReceiverTargets targets) {
        if (infos.size() < eventEdgesMinInvocations || !sharedEdges || !edgePrefilter
                || solver.getCallBlockProbe() != null) {
            addSharedLambdaCallEdges(infos, pts, ptsByType, targets);
            return;
        }
        LambdaEventEdges edges = spareEventEdges == null
                ? new LambdaEventEdges() : spareEventEdges;
        spareEventEdges = null;
        eventEdges = edges;
        try {
            addSharedLambdaCallEdges(infos, pts, ptsByType, targets);
        } finally {
            eventEdges = null;
            edges.clear();
            spareEventEdges = edges;
        }
    }

    /**
     * The same facts, in the same order, as {@link #addLambdaCallEdges} with
     * a {@link #groupDeltaByCallee} grouping for each of {@code infos} in
     * turn, with one grouping per target method reference instead of one
     * per invocation. A grouping reads the call site
     * only through the callee context, which the selector selects without the
     * call site ({@link #callSiteFreeContexts}), and the dispatch of the
     * target; so the invocations of one target have equal groupings, in equal
     * order. Between two invocations the solver state the grouping reads does
     * not change: the facts of an invocation only enter the work list, and
     * its context-sensitive callees were created by the first grouping.
     */
    private void addSharedLambdaCallEdges(
            InstanceInvoInfos infos, PointsToSet pts,
            ReceiverGroups<Type, CSObj> ptsByType, ReceiverTargets targets) {
        Map<MethodRef, CalleeGrouper> groupingByTarget = new HashMap<>();
        infos.forEach((csCallSite, source) -> {
            CalleeGrouper receiversByCallee = groupingByTarget.computeIfAbsent(
                    targetRefOf(source),
                    targetRef -> groupDeltaByCallee(csCallSite,
                            targetOf(targets, targetRef), ptsByType,
                            LambdaCounters.PATH_SHARED));
            addLambdaCallEdges(csCallSite, source, pts, receiversByCallee,
                    LambdaCounters.PATH_SHARED);
        });
    }
}
