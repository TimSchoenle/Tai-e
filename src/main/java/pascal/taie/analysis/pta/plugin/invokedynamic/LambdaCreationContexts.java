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
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelector;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.natives.DoPriviledgedModel;
import pascal.taie.analysis.pta.plugin.reflection.LazyMembers;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.List;
import java.util.Map;

/**
 * The contexts of lambda bodies by their creation (pta option
 * {@code lambda-creation-contexts}). A static lambda body whose parameters
 * are all captured variables gets the same values from every call, so the
 * calls through the lambda objects of one creation enter it under one
 * context, the {@link LambdaCreation}'s, instead of under one per caller.
 * <p>
 * The facts under a creation context are those that hold under each of the
 * contexts that it replaces, except for an object whose heap context is the
 * context of the method that makes it (the object of a constructor
 * reference, of a reflective creation, ...) or that stands for what a call
 * site makes in a context (a lazy member placeholder): there is one such object per
 * replaced context, and one object for all of them would merge what the
 * callers store into it. So no such object of a creation context is added
 * to a pointer; instead the creation context is <i>demoted</i>: each call of
 * the body, earlier or later, also enters the body as it would without the
 * option, and these contexts make the objects. The result does not depend on
 * when that happens. Lambda objects, which have no fields, are added.
 * <p>
 * With the value {@code all-static} ({@link Rule#ALL_STATIC}) every static
 * body gets its creation context, also one with parameters that are not
 * captured (free parameters). Each call of the creation passes its own
 * arguments to them, and the body's return value goes to each call's result,
 * so the free parameters hold the union of the arguments of all calls of the
 * creation, and each call gets the return values of all of them. That adds
 * facts (a precision trade, not a cut), and loses none: a context is only a
 * choice of which calls share the body's pointers, the calls still pass their
 * arguments and get the results by their own edges, and a demoted body's
 * replaced edges pass the same arguments ({@link #sourceOf}).
 * <p>
 * A lambda whose captured variables are read under a creation context has
 * none of its own, so there are finitely many. With the option
 * {@code lambda-creation-nesting} N > 0 ({@link #nestingOf}) it has one if
 * that context holds at most N creations, one inside the other (a lambda
 * created by a lambda body, or by a static method that inherits the body's
 * context): its creation then holds at most N + 1, and as there are finitely
 * many invokedynamics, there are still finitely many creation contexts. The
 * argument for each creation context is the same as for one whose captured
 * variables are read under another context: the body reads its captured
 * variables under the creation's context, and the edges of the calls pass
 * them from there.
 * <p>
 * With the option {@code lambda-creation-nesting-direct} ({@link #directOf})
 * a nested creation keeps its own creation context only if its invokedynamic
 * lies in the body method of the outer creation itself; one made by a static
 * method that inherits the body's context is refused as with nesting 0, and
 * its body is entered under its callers' contexts (or its root context, see
 * below). That is again only a
 * choice of contexts, so no fact is lost.
 * <p>
 * With the option {@code lambda-creation-root-context} ({@link #rootOf}) the
 * static body of a creation refused as nested is entered, if the selector
 * has creation contexts for that body, under the <i>root context</i> of the
 * creation instead of under the context of each caller: the context of the
 * captured variables of the outermost creation in the creation context of its
 * own captured variables, the empty one if that creation captures none
 * ({@link #rootContext}). A lambda object pooled with many others
 * reaches many dispatching call sites, and under the callers' contexts its
 * body had one context per dispatching caller context; under the root
 * context it has one per lambda object at most, as each lambda object has
 * one creation context, so one root context. That is only a choice of
 * contexts: every call still has its edge, which passes the call's
 * arguments to the body under the root context and the body's return values
 * to the call's result, and the captured variables are passed from the
 * creation context they are read under; the calls merely share the body's
 * pointers (adds facts, loses none, as for {@link Rule#ALL_STATIC}). A root
 * context is no creation context, so the body's objects are all admitted
 * ({@link #admits}) and no body is demoted by them; the lambdas that the
 * body creates get their own creation contexts, made under the root context.
 * <p>
 * With the option {@code perf-guard-cache} the object guard keeps per object
 * (by its index) whether it is an object of a creation context, which its
 * heap context and abstract object fix, and asks only such objects again;
 * each refusal is counted and demotes as without the option.
 */
final class LambdaCreationContexts {

    static final String DROPPED = "function-context-dropped";

    /**
     * The option value of {@link Rule#ALL_STATIC}. {@code true} keeps its
     * meaning ({@link Rule#ALL_CAPTURED}), so existing configurations stay as
     * they are; the name says that the rule takes every static body.
     */
    static final String ALL_STATIC_VALUE = "all-static";

    /**
     * Which static lambda bodies get their creation context.
     */
    enum Rule {
        /**
         * Bodies whose parameters are all captured variables (option value
         * {@code true}): such a body gets the same values from every call.
         */
        ALL_CAPTURED,
        /**
         * Every static body (option value {@code all-static}).
         */
        ALL_STATIC
    }

    /**
     * System property that turns on {@link #verify}.
     */
    private static final String VERIFY_PROPERTY = "spd.lambda.creation.verify";

    private final Solver solver;

    private final ContextSelector selector;

    private final CSManager csManager;

    private final ChainedSources chainedSources;

    private final Rule rule;

    /**
     * How many creations the context of a creation's captured variables may
     * hold for the creation to get a creation context ({@link #nestingOf}).
     */
    private final int maxNesting;

    /**
     * Whether a nested creation needs its invokedynamic in the body method
     * of the outer creation ({@link #directOf}).
     */
    private final boolean directNesting;

    /**
     * Whether the body of a creation refused as nested is entered under the
     * root context of the creation ({@link #rootOf}).
     */
    private final boolean rootContexts;

    private final boolean verify = Boolean.getBoolean(VERIFY_PROPERTY);

    /**
     * The bodies by their creation context.
     */
    private final Map<Context, Body> bodyOf = Maps.newMap();

    /**
     * Creations whose body has no creation context because the captured
     * variables of the lambda are read under one that holds more creations
     * than {@link #maxNesting} (any, if that is 0) or, with
     * {@link #directNesting}, under one whose body method is not the method
     * of the creation, and because the selector has none.
     */
    private long nestedCreations;

    private long refusedCreations;

    /**
     * Creations refused as nested whose body is entered under their root
     * context ({@link #rootContexts}).
     */
    private long rootCreations;

    private long demotedBodies;

    /**
     * Objects not added, one per attempt.
     */
    private long refusedObjects;

    /**
     * With {@code perf-guard-cache}: the indexes of the objects whose kind
     * ({@link #contextOfContextObject} null or not) is known.
     */
    private final BitSet decidedObjects = new BitSet();

    /**
     * With {@code perf-guard-cache}: the indexes of the known objects of a
     * creation context.
     */
    private final BitSet contextObjects = new BitSet();

    /**
     * @param chainedSources the interned chained sources of the lambda calls
     * @param rule           the bodies that get their creation context
     * @param maxNesting     the value of {@link #nestingOf}
     * @param directNesting  the value of {@link #directOf}
     * @param rootContexts   the value of {@link #rootOf}
     * @param guardCache     the value of {@code perf-guard-cache}
     */
    LambdaCreationContexts(Solver solver, ChainedSources chainedSources, Rule rule,
                           int maxNesting, boolean directNesting, boolean rootContexts,
                           boolean guardCache) {
        this.solver = solver;
        this.chainedSources = chainedSources;
        this.rule = rule;
        this.maxNesting = maxNesting;
        this.directNesting = directNesting;
        this.rootContexts = rootContexts;
        this.selector = solver.getContextSelector();
        this.csManager = solver.getCSManager();
        solver.setObjectGuard(guardCache ? this::admitsCached : this::admits);
    }

    /**
     * @param option the name of the option of this class
     * @param value  its value
     * @return the rule of {@code value}, or null if the option is off
     * ({@code false})
     * @throws AnalysisException if {@code value} is none of {@code false},
     *                           {@code true} and {@value #ALL_STATIC_VALUE}
     */
    @Nullable
    static Rule ruleOf(String option, @Nullable Object value) {
        if (Boolean.FALSE.equals(value)) {
            return null;
        }
        if (Boolean.TRUE.equals(value)) {
            return Rule.ALL_CAPTURED;
        }
        if (ALL_STATIC_VALUE.equals(value)) {
            return Rule.ALL_STATIC;
        }
        throw new AnalysisException("option " + option + " is false, true or "
                + ALL_STATIC_VALUE + ", not " + value);
    }

    /**
     * @param option        the name of the option of the nesting limit
     * @param value         its value
     * @param contextOption the name of the option of this class
     * @param contextsOn    whether that option is on
     * @return how many creations, one inside the other, the context of a
     * creation's captured variables may hold for the creation to get its own
     * creation context: 0 (the default) for none
     * @throws AnalysisException if {@code value} is no integer of at least 0,
     *                           or above 0 while the option of this class is off
     */
    static int nestingOf(String option, @Nullable Object value, String contextOption,
                         boolean contextsOn) {
        if (!(value instanceof Integer nesting) || nesting < 0) {
            throw new AnalysisException("option " + option
                    + " is at least 0, not " + value);
        }
        if (nesting > 0 && !contextsOn) {
            throw new AnalysisException("option " + option + " needs " + contextOption);
        }
        return nesting;
    }

    /**
     * @param option        the name of the option of the direct mode
     * @param value         its value
     * @param nestingOption the name of the option of the nesting limit
     * @param nesting       the value of {@link #nestingOf}
     * @return whether a nested creation keeps its own creation context only
     * if its invokedynamic lies in the body method of the outer creation
     * @throws AnalysisException if {@code value} is true while the nesting
     *                           limit is 0
     */
    static boolean directOf(String option, boolean value, String nestingOption, int nesting) {
        if (value && nesting == 0) {
            throw new AnalysisException("option " + option + " needs " + nestingOption);
        }
        return value;
    }

    /**
     * @param option        the name of the option of the root contexts
     * @param value         its value
     * @param contextOption the name of the option of this class
     * @param contextsOn    whether that option is on
     * @return whether the body of a creation refused as nested is entered
     * under the root context of the creation
     * @throws AnalysisException if {@code value} is true while the option of
     *                           this class is off
     */
    static boolean rootOf(String option, boolean value, String contextOption,
                          boolean contextsOn) {
        if (value && !contextsOn) {
            throw new AnalysisException("option " + option + " needs " + contextOption);
        }
        return value;
    }

    /**
     * @return the context of the captured variables of the outermost
     * creation of {@code context} (the empty one if that creation captures
     * none): {@code context} itself if it is no creation context. It is no
     * creation context.
     */
    private static Context rootContext(Context context) {
        Context c = context;
        while (LambdaCreation.isContext(c)) {
            c = ((LambdaCreation) c.getElementAt(0)).context();
        }
        return c;
    }

    /**
     * @return how many creations {@code context} holds, one inside the
     * other: 0 if it is no creation context
     */
    private static int nesting(Context context) {
        int nesting = 0;
        for (Context c = context; LambdaCreation.isContext(c);
             c = ((LambdaCreation) c.getElementAt(0)).context()) {
            ++nesting;
        }
        return nesting;
    }

    /**
     * @param option the name of the option of this class, which is on
     * @throws AnalysisException if the analysis cannot have it on
     */
    static void checkOptions(String option, AnalysisOptions options, boolean androidMode) {
        if (options.getBoolean("taint-interactive-mode")) {
            throw new AnalysisException("option " + option
                    + " cannot be combined with taint-interactive-mode, which solves"
                    + " again after the finish");
        }
        if (androidMode) {
            throw new AnalysisException("option " + option
                    + " cannot be combined with the Android mode, whose plugins were not"
                    + " examined for it");
        }
        if ("solar".equals(options.getString("reflection-inference"))) {
            throw new AnalysisException("option " + option
                    + " cannot be combined with reflection-inference: solar, whose objects"
                    + " of unknown classes hold the context of their call site");
        }
    }

    /**
     * The body of a creation under its creation context.
     */
    static final class Body {

        private final CSMethod csMethod;

        /**
         * The source of the calls of the creation that are the call sites'
         * own ones.
         */
        private final LambdaSource source;

        private boolean demoted;

        private Body(CSMethod csMethod, LambdaSource source) {
            this.csMethod = csMethod;
            this.source = source;
        }
    }

    /**
     * @return the source of the edge that replaces {@code edge}, an edge into
     * {@code body}: the direct source for a call site's own call, which
     * passes the call site's arguments; for a call through a method
     * reference, the interned source with the arguments that the method
     * reference passes, which made {@code edge}. Under
     * {@link Rule#ALL_CAPTURED} these are none (the functional method has no
     * parameter); under {@link Rule#ALL_STATIC} they go to the free
     * parameters, so the replaced edge must pass them too.
     */
    private LambdaSource sourceOf(Body body, LambdaCallEdge edge) {
        LambdaSource direct = body.source;
        List<CSVar> samArgs = edge.getSource().getSamArgs();
        return samArgs == null ? direct
                : chainedSources.intern(direct.getIndy(), direct.getContext(), samArgs);
    }

    /**
     * @param source the source of the lambda objects
     * @param callee the static method their handle names
     * @return the creation context of {@code callee} for these lambda
     * objects, or their root context if the creation was refused as nested
     * ({@link #rootContexts}), or null if the call has the context of a
     * static call
     */
    @Nullable
    Context contextOf(LambdaSource.OfCreation source, JMethod callee) {
        if (!source.isBodyKnown()) {
            source.setBody(newBody(source, callee));
        }
        return knownContextOf(source);
    }

    /**
     * @return the body of {@code source} under its creation context, or null
     * if it has none; for a creation refused as nested, also sets the root
     * context of {@code source} ({@link #rootContexts}). Called once per
     * source, by {@link #contextOf}.
     */
    @Nullable
    private Body newBody(LambdaSource.OfCreation source, JMethod callee) {
        if (!callee.isStatic() || (rule == Rule.ALL_CAPTURED
                && callee.getParamCount() != source.capturedCount())) {
            return null;
        }
        if (LambdaCreation.isContext(source.getContext())
                && (maxNesting == 0 || nesting(source.getContext()) > maxNesting
                || (directNesting && !inOuterBody(source)))) {
            ++nestedCreations;
            if (rootContexts && hasCreationContexts(source, callee)) {
                source.setRootContext(rootContext(source.getContext()));
                ++rootCreations;
            }
            return null;
        }
        LambdaCreation creation = new LambdaCreation(source.getSite(), source.getContext());
        Context context = selector.selectLambdaBodyContext(creation, callee);
        if (context == null) {
            ++refusedCreations;
            return null;
        }
        if (!LambdaCreation.isContext(context)
                || !context.getElementAt(0).equals(creation)) {
            throw new AnalysisException("the selector gives " + callee + " the context "
                    + context + " for " + creation);
        }
        Body body = new Body(csManager.getCSMethod(context, callee), source);
        if (bodyOf.put(context, body) != null) {
            throw new AnalysisException("two sources of " + creation);
        }
        return body;
    }

    /**
     * @param source a source whose captured variables are read under a
     *               creation context
     * @return whether the selector has creation contexts for {@code callee},
     * the body of {@code source} (for one outside of its context-sensitive
     * methods it has none). It is asked with the outer creation, whose context
     * exists already, so that no context is made; a selector that also reads
     * the container of the creation's site (the map-compute sites) sees the
     * outer site, which as the creation is refused makes no context either
     */
    private boolean hasCreationContexts(LambdaSource.OfCreation source, JMethod callee) {
        LambdaCreation outer = (LambdaCreation) source.getContext().getElementAt(0);
        return selector.selectLambdaBodyContext(outer, callee) != null;
    }

    /**
     * @param source a source whose captured variables are read under a
     *               creation context
     * @return whether the invokedynamic of {@code source} lies in the body
     * method of that creation, not in a static method that inherits its
     * context
     */
    private boolean inOuterBody(LambdaSource.OfCreation source) {
        Body outer = bodyOf.get(source.getContext());
        if (outer == null) {
            throw new AnalysisException("no body for the creation context of "
                    + source.getSite());
        }
        return source.getSite().getContainer().equals(outer.csMethod.getMethod());
    }

    /**
     * Makes the call of {@code edge} also without the option if it enters a
     * demoted body.
     */
    void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        CSMethod csCallee = edge.getCallee();
        if (!LambdaCreation.isContext(csCallee.getContext())) {
            return;
        }
        Body body = bodyOf.get(csCallee.getContext());
        if (body != null && body.demoted && body.csMethod == csCallee) {
            addReplacedEdge(body, edge);
        }
    }

    /**
     * Whether {@code csObj} may be added to a pointer. An object that may
     * not demotes its context.
     */
    private boolean admits(CSObj csObj) {
        Context context = contextOfContextObject(csObj);
        if (context == null) {
            return true;
        }
        ++refusedObjects;
        Body body = bodyOf.get(context);
        if (body == null) {
            throw new AnalysisException("no body for the context of " + csObj);
        }
        if (!body.demoted) {
            body.demoted = true;
            ++demotedBodies;
            // edges are only queued, so the view does not change
            for (Edge<CSCallSite, CSMethod> edge : body.csMethod.getEdges()) {
                addReplacedEdge(body, edge);
            }
        }
        return false;
    }

    /**
     * {@link #admits} with the kind of each object kept by its index: an
     * object of no creation context is admitted without asking again, any
     * other goes to {@link #admits}, which counts and demotes.
     */
    private boolean admitsCached(CSObj csObj) {
        int index = csObj.getIndex();
        if (decidedObjects.get(index)) {
            if (!contextObjects.get(index)) {
                return true;
            }
        } else {
            decidedObjects.set(index);
            if (contextOfContextObject(csObj) == null) {
                return true;
            }
            contextObjects.set(index);
        }
        return admits(csObj);
    }

    /**
     * @return the creation context of {@code csObj} if that is an object that
     * differs per context of the method that makes it, made under a creation
     * context, or else null. Such an object has that heap context, or is a
     * lazy member placeholder, whose allocation holds it.
     */
    @Nullable
    private static Context contextOfContextObject(CSObj csObj) {
        Context heapContext = csObj.getContext();
        Obj obj = csObj.getObject();
        if (LambdaCreation.isContext(heapContext)) {
            return LambdaAnalysis.isLambdaObj(obj) ? null : heapContext;
        }
        return placeholderContext(obj);
    }

    /**
     * @return the creation context of {@code obj} if that is a lazy member
     * placeholder of one, or else null.
     */
    @Nullable
    private static Context placeholderContext(Obj obj) {
        if (!LazyMembers.isPlaceholder(obj)) {
            return null;
        }
        Context context = LazyMembers.context(obj);
        return LambdaCreation.isContext(context) ? context : null;
    }

    /**
     * Queues the edge that the call of {@code edge}, an edge into
     * {@code body}, has without the option. It passes the captured variables
     * when it is polled, whatever the option {@code lambda-shared-edges}, as
     * it holds its {@link LambdaSource}. Only queues an edge, so any event
     * may call it. A call from the creation context itself (a static
     * recursion) is none of the creation's, or is made again by the body
     * under a replaced context.
     */
    private void addReplacedEdge(Body body, Edge<CSCallSite, CSMethod> edge) {
        LambdaCallEdge call = callOf(body, edge);
        if (call != null) {
            LambdaCallEdge replaced = replacedEdge(body, call);
            if (!isStored(replaced)) {
                solver.addCallEdge(replaced);
            }
        }
    }

    /**
     * @return {@code edge}, an edge into {@code body}, if it is a call of the
     * creation, or null if it has no replaced edge: it comes from the
     * creation context itself, or the model of doPrivileged(...) added it
     * beside a call of the creation. That model adds another one beside the
     * call's replaced edge.
     * @throws AnalysisException for any other edge, which no code adds: every
     * other plugin selects the context of its callee itself
     */
    @Nullable
    private static LambdaCallEdge callOf(Body body, Edge<CSCallSite, CSMethod> edge) {
        if (edge.getCallSite().getContext() == body.csMethod.getContext()
                || DoPriviledgedModel.isDoPrivilegedEdge(edge)) {
            return null;
        }
        if (edge instanceof LambdaCallEdge call) {
            return call;
        }
        throw failure(edge + " enters a creation context");
    }

    /**
     * @return the edge that the call of {@code edge}, an edge into
     * {@code body}, has without the option: one for the call site's own call
     * and one for its call through a method reference.
     */
    private LambdaCallEdge replacedEdge(Body body, LambdaCallEdge edge) {
        CSCallSite csCallSite = edge.getCallSite();
        JMethod callee = body.csMethod.getMethod();
        return new LambdaCallEdge(csCallSite,
                csManager.getCSMethod(selector.selectContext(csCallSite, callee), callee),
                sourceOf(body, edge));
    }

    private static boolean isStored(LambdaCallEdge edge) {
        return edge.getCallSite().hasSourcedEdge(edge.getSource(), edge.getCallee());
    }

    /**
     * @return the creations whose body lost its creation context, as an
     * object of that context reached a pointer
     */
    List<Decisions.Decision> decisions() {
        List<Decisions.Decision> decisions = new ArrayList<>();
        bodyOf.forEach((context, body) -> {
            if (body.demoted) {
                LambdaCreation creation = (LambdaCreation) context.getElementAt(0);
                decisions.add(new Decisions.Decision(DROPPED, creation.site(), creation.context(),
                        body.csMethod.getMethod().toString()));
            }
        });
        return decisions;
    }

    /**
     * Checks at the finish, if the verify mode is on, what the proof of the
     * option assumes.
     *
     * @throws AnalysisException if it does not hold
     */
    void finish() {
        if (verify && !solver.isStoppedByTimeLimit()) {
            csManager.pointers().forEach(LambdaCreationContexts::checkPointer);
            csManager.getInstanceFields().forEach(
                    field -> checkBase(field.getBase(), field));
            csManager.getArrayIndexes().forEach(
                    index -> checkBase(index.getArray(), index));
            solver.getCallGraph().reachableMethods().forEach(
                    csMethod -> checkContext(csMethod.getContext()));
            bodyOf.values().forEach(this::checkBody);
        }
    }

    /**
     * No points-to set holds an object that {@link #admits} refuses: only a
     * plugin that makes it into a set itself could add it.
     */
    private static void checkPointer(Pointer pointer) {
        PointsToSet pts = pointer.getPointsToSet();
        if (pts == null) {
            return;
        }
        for (CSObj csObj : pts) {
            if (contextOfContextObject(csObj) != null) {
                throw failure(pointer + " holds " + csObj);
            }
        }
    }

    /**
     * Lambda objects of creation contexts have no contents: contents would
     * be merged over the contexts that the creation context replaces.
     */
    private static void checkBase(CSObj base, Pointer content) {
        PointsToSet pts = content.getPointsToSet();
        if (LambdaCreation.isContext(base.getContext())
                && LambdaAnalysis.isLambdaObj(base.getObject())
                && pts != null && !pts.isEmpty()) {
            throw failure(content + " of a lambda object of a creation context has contents");
        }
    }

    /**
     * A context with a creation has no other element, and no element is an
     * object that differs per context of the method that makes it.
     */
    private static void checkContext(Context context) {
        for (int i = 0; i < context.getLength(); ++i) {
            Object element = context.getElementAt(i);
            if (element instanceof LambdaCreation && context.getLength() != 1) {
                throw failure("a creation is one of the elements of " + context);
            }
            if (element instanceof Obj obj && placeholderContext(obj) != null) {
                throw failure("a member placeholder of a creation context is an element of "
                        + context);
            }
        }
    }

    /**
     * Only the edges that {@link #callOf} knows enter a body, and each call
     * among them has its replaced edge if the body is demoted.
     */
    private void checkBody(Body body) {
        for (Edge<CSCallSite, CSMethod> edge : body.csMethod.getEdges()) {
            LambdaCallEdge call = callOf(body, edge);
            if (call != null && body.demoted && !isStored(replacedEdge(body, call))) {
                throw failure(edge + " enters a demoted body alone");
            }
        }
    }

    private static AnalysisException failure(String text) {
        return new AnalysisException("[spd] lambda creation verify: " + text);
    }

    /**
     * @param source a source whose body is known
     * @return what {@link #contextOf} answers for it, or null. Makes nothing.
     */
    @Nullable
    Context knownContextOf(LambdaSource.OfCreation source) {
        Body body = source.getBody();
        return body == null ? source.getRootContext() : body.csMethod.getContext();
    }

    /**
     * @return whether {@code context} is a creation context whose body is
     * demoted.
     */
    boolean isDemoted(Context context) {
        Body body = bodyOf.get(context);
        return body != null && body.demoted;
    }

    /**
     * @return the counters, for the log.
     */
    String countsLine() {
        return "bodies=" + bodyOf.size() + " demoted=" + demotedBodies
                + " refused_objects=" + refusedObjects + " nested=" + nestedCreations
                + " refused=" + refusedCreations
                + (rootContexts ? " root=" + rootCreations : "");
    }

    long demotedBodies() {
        return demotedBodies;
    }
}
