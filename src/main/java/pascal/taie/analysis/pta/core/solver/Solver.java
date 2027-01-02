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
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelector;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.MergedArrayClasses;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.gson.GsonBoundFields;
import pascal.taie.analysis.pta.gson.GsonReadClosure;
import pascal.taie.analysis.pta.gson.GsonReadTargets;
import pascal.taie.analysis.pta.gson.GsonWriteAccessors;
import pascal.taie.analysis.pta.gson.GuavaInvokableDoor;
import pascal.taie.analysis.pta.gson.GsonReflectGuards;
import pascal.taie.analysis.pta.gson.GsonReflectGuards2;
import pascal.taie.analysis.pta.plugin.reflection.TestedClasses;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;

import java.util.Collection;
import java.util.function.Predicate;

public interface Solver {

    AnalysisOptions getOptions();

    ClassHierarchy getHierarchy();

    TypeSystem getTypeSystem();

    HeapModel getHeapModel();

    CSManager getCSManager();

    ContextSelector getContextSelector();

    CallGraph<CSCallSite, CSMethod> getCallGraph();

    /**
     * @return the progress counters that plugins may bump; the solver's
     * progress line (option {@code progress-interval}) reports them.
     * This default, for solvers without a progress line, returns a new
     * holder on each call: what plugins set there is never read.
     */
    default ProgressCounters getProgressCounters() {
        return new ProgressCounters();
    }

    /**
     * @return where the rules tell what they refused. This default, for
     * solvers that nobody asks for it, returns a new one that nobody reads.
     */
    default LeftOut getLeftOut() {
        return new LeftOut();
    }

    /**
     * @return the worker threads of the current solve, for read-only
     * data-parallel steps that a plugin starts from the solver thread and
     * waits for; shut down when the solve ends. Null for a solver without
     * one (the default): the plugin then does the step on its own thread.
     */
    default @Nullable SolverPool getSolverPool() {
        return null;
    }

    /**
     * @return the gson read closure of the current solve (option
     * {@code gson-read-closure}), present from the start of the solve
     * ({@link Plugin#onStart}); null when the option is off or the solver
     * has none. Its {@link GsonReadClosure#isActive()} is false when the
     * option stood down.
     */
    default @Nullable GsonReadClosure getGsonReadClosure() {
        return null;
    }

    /**
     * @return the rule of option {@code gson-bound-fields-instance-only} of
     * the current solve, present from the start of the solve
     * ({@link Plugin#onStart}); null when the option is off, stood down, or
     * the solver has none.
     */
    default @Nullable GsonBoundFields getGsonBoundFields() {
        return null;
    }

    /**
     * @return the rule of option {@code gson-read-targets-kept} of the
     * current solve, present from the start of the solve
     * ({@link Plugin#onStart}); null when the option is off, stood down, or
     * the solver has none.
     */
    default @Nullable GsonReadTargets getGsonReadTargets() {
        return null;
    }

    /**
     * A plugin found that a {@code Method.invoke} may call {@code target},
     * which need not become an edge of the call graph (no known receiver).
     *
     * @param caller the class that calls {@code Method.invoke}
     */
    default void onReflectiveTarget(JMethod target, JClass caller) {
    }

    /**
     * @return the rule of option {@code gson-write-accessor-record} of the
     * current solve, present from the start of the solve
     * ({@link Plugin#onStart}); null when the option is off, stood down, or
     * the solver has none.
     */
    default @Nullable GsonWriteAccessors getGsonWriteAccessors() {
        return null;
    }

    /**
     * @return the rule of option {@code guava-invokable-no-reflective},
     * present from when the solver is made; null when the option is off,
     * stood down, or the solver has none.
     */
    default @Nullable GuavaInvokableDoor getGuavaInvokableDoor() {
        return null;
    }

    /**
     * @return the guards of option {@code gson-reflect-guards} of the
     * current solve, present from the start of the solve
     * ({@link Plugin#onStart}); null when the option is off, every guard
     * stood down, or the solver has none.
     */
    default @Nullable GsonReflectGuards getGsonReflectGuards() {
        return null;
    }

    /**
     * @return the guards of option {@code gson-reflect-guards-2} of the
     * current solve, present from the start of the solve
     * ({@link Plugin#onStart}); null when the option is off, every guard
     * stood down, or the solver has none.
     */
    default @Nullable GsonReflectGuards2 getGsonReflectGuards2() {
        return null;
    }

    /**
     * @return the class objects of option
     * {@code reflective-array-merge-classes}, or null when it is off
     */
    default @Nullable MergedArrayClasses getMergedArrayClasses() {
        return null;
    }

    /**
     * @return the filters of option {@code class-tests}, or null when it is
     * off
     */
    default @Nullable TestedClasses getTestedClasses() {
        return null;
    }

    /**
     * Option {@code identity-call-passthrough} value {@code lambda} (px/s118
     * cx9): the parameter a lambda call edge's callee returns unchanged, for
     * the plugin that makes the edge to pass the value of that parameter to
     * the call's result instead of the callee's return.
     *
     * @return {@code i} when the option has the value {@code lambda} and
     * {@code callee} returns its parameter {@code i} unchanged (read from
     * its IR: every return returns parameter {@code i}, with option
     * {@code identity-call-or-null} or null, no statement assigns it), else
     * -1
     */
    default int lambdaIdentityParam(JMethod callee) {
        return -1;
    }

    /**
     * Option {@code getter-inlining} value {@code all-lambda} (px/s118
     * cx15): the field that a lambda call edge's callee, a trivial instance
     * field getter ({@code t = this.f; return t;}), returns, for the plugin
     * that makes the edge to put the callee in the empty context and pass
     * {@code o.f} of each receiver {@code o} of the edge to the call's result
     * instead of the callee's return.
     *
     * @return the resolved field when the option has the value
     * {@code all-lambda}, {@code callee} is such a getter that no plugin
     * handles and the getter's loaded variable may hold objects, else null
     */
    default @Nullable JField lambdaGetterField(JMethod callee) {
        return null;
    }

    /**
     * @return the block-sharing probe (option {@code call-block-probe}),
     * present from the start of the solve ({@link Plugin#onStart}) when the
     * option asks for it; null when it is off or the solver has none
     */
    default @Nullable CallBlockProbe getCallBlockProbe() {
        return null;
    }

    /**
     * Installs a return gate ({@link ReturnGate}), before the solve starts:
     * a call edge leaves the return out while one of the gates holds it.
     *
     * @throws UnsupportedOperationException if the solver has no return gate
     */
    default void setReturnGate(ReturnGate gate) {
        throw new UnsupportedOperationException("this solver has no return gate");
    }

    /**
     * Connects the returns of the call edges of {@code site} that the
     * return gate held back; the gate must answer false for {@code site}
     * from now on ({@link ReturnGate}).
     *
     * @throws UnsupportedOperationException if the solver has no return gate
     */
    default void releaseReturns(CSCallSite site) {
        throw new UnsupportedOperationException("this solver has no return gate");
    }

    /**
     * @return whether a return gate ({@link ReturnGate}) holds back the
     * return of the call edge from {@code site} into {@code callee} now;
     * after the solve, whether the result of the call is without it
     */
    default boolean holdsReturn(CSCallSite site, JMethod callee) {
        return false;
    }

    /**
     * Returns the points-to set of given pointer. If the pointer has not
     * been associated with a points-to set, this method will create a
     * new set and associate it with the pointer.
     * <p>
     * With the pta option {@code share-points-to-sets}, the returned set is
     * an immutable snapshot shared with other pointers: it does not follow
     * later changes of the pointer's points-to set, and its mutators throw
     * {@link IllegalStateException}.
     */
    PointsToSet getPointsToSetOf(Pointer pointer);

    /**
     * Gives the pointer a points-to set that only it holds, so that the
     * caller may change it in place, and returns that set. With the pta
     * option {@code share-points-to-sets}, a shared set the pointer held is
     * replaced by a mutable copy and the pointer's hold on it is released;
     * otherwise this is {@link #getPointsToSetOf(Pointer)}. Changes other
     * than additions (removals) must be made before the solver does further
     * work: the solver may keep results computed on the set from then on.
     */
    PointsToSet unsharePointsToSetOf(Pointer pointer);

    /**
     * Creates a new empty points-to set.
     */
    PointsToSet makePointsToSet();

    /**
     * Sets plugin to this solver.
     */
    void setPlugin(Plugin plugin);

    /**
     * Starts this solver.
     */
    void solve();

    /**
     * @return whether the last {@link #solve()} stopped at its time limit
     * with work left, so its result may be incomplete.
     */
    boolean isStoppedByTimeLimit();

    // ---------- side-effect APIs (begin) ----------
    // These side-effect APIs could be used by Plugins to update
    // points-to information.

    /**
     * Adds the points-to relation to the work list.
     *
     * @throws IllegalStateException with the pta option
     *                               {@code release-solver-state}, after the
     *                               fixed point (in {@code onFinish}): the
     *                               work would never be processed. The same
     *                               holds for the other side-effect APIs that
     *                               add work: the addPointsTo and
     *                               addVarPointsTo overloads, addPFGEdge,
     *                               {@link #addEntryPoint}, {@link #addCallEdge},
     *                               {@link #addCSMethod}, {@link #addStmts} and
     *                               {@link #initializeClass} of a class not
     *                               yet initialized.
     */
    void addPointsTo(Pointer pointer, PointsToSet pts);

    /**
     * {@link #addPointsTo(Pointer, PointsToSet)} of a set that the same
     * plugin callback added to the pointer before by that method and has not
     * changed since: the same work list, for less work.
     *
     * @return whether the set was not compared with the pending one, for the
     * counters of the caller
     */
    default boolean addPointsToAgain(Pointer pointer, PointsToSet pts) {
        addPointsTo(pointer, pts);
        return false;
    }

    void addPointsTo(Pointer pointer, CSObj csObj);

    void addPointsTo(Pointer pointer, Context heapContext, Obj obj);

    /**
     * {@link #addPointsTo(Pointer, CSObj)} of each of the objects, which the
     * work list gets as one set: the guard of {@link #setObjectGuard} is
     * asked for every one of them.
     */
    void addObjectsTo(Pointer pointer, Collection<CSObj> objects);

    /**
     * Convenient API to add points-to relation for object
     * with empty heap context.
     */
    default void addPointsTo(Pointer pointer, Obj obj) {
        addPointsTo(pointer, getContextSelector().getEmptyContext(), obj);
    }

    // convenient APIs for adding var-points-to relations
    void addVarPointsTo(Context context, Var var, PointsToSet pts);

    void addVarPointsTo(Context context, Var var, CSObj csObj);

    void addVarPointsTo(Context context, Var var, Context heapContext, Obj obj);

    /**
     * Convenient API to add var points-to relation for object
     * with empty heap context.
     */
    default void addVarPointsTo(Context context, Var var, Obj obj) {
        addVarPointsTo(context, var, getContextSelector().getEmptyContext(), obj);
    }

    /**
     * Adds an object filter to given pointer.
     * Note that the filter works only after it is added to the pointer,
     * and it cannot filter out the objects pointed to by the pointer
     * before it is added.
     */
    void addPointerFilter(Pointer pointer, Predicate<CSObj> filter);

    /**
     * Sets the guard that every object added to a pointer by itself (the
     * overloads of addPointsTo and addVarPointsTo that take an object, and
     * {@link #addObjectsTo}) must
     * pass; an object that does not is not added. Set at most once, before
     * the solver adds any object. Sets of objects are not asked: every object
     * in them was added by itself before, unless a plugin made it into the set.
     * The solver drops the guard when it releases its state.
     *
     * @throws UnsupportedOperationException if this solver cannot guard
     */
    default void setObjectGuard(Predicate<CSObj> guard) {
        throw new UnsupportedOperationException(
                getClass().getName() + " cannot guard the objects added");
    }

    /**
     * Adds an edge "source -> target" to the PFG.
     */
    default void addPFGEdge(Pointer source, Pointer target, FlowKind kind) {
        addPFGEdge(new PointerFlowEdge(kind, source, target));
    }

    /**
     * Adds an edge "source -> target" to the PFG.
     * For the objects pointed to by "source", only the ones whose types
     * are subtypes of given type are propagated to "target".
     * @deprecated Use {@link #addPFGEdge(PointerFlowEdge, Type)} instead.
     */
    @Deprecated
    default void addPFGEdge(Pointer source, Pointer target, FlowKind kind, Type type) {
        addPFGEdge(new PointerFlowEdge(kind, source, target), type);
    }

    /**
     * Adds an edge "source -> target" (with edge transfer) to the PFG.
     * @deprecated Use {@link #addPFGEdge(PointerFlowEdge, Transfer)} instead.
     */
    @Deprecated
    default void addPFGEdge(Pointer source, Pointer target, FlowKind kind, Transfer transfer) {
        addPFGEdge(new PointerFlowEdge(kind, source, target), transfer);
    }

    /**
     * Adds a pointer flow edge to the PFG.
     */
    default void addPFGEdge(PointerFlowEdge edge) {
        addPFGEdge(edge, Identity.get());
    }

    /**
     * Adds a pointer flow edge (with type filer) to the PFG.
     * For the objects pointed to by {@code edge.source()},
     * only the ones whose types are subtypes of {@code type}
     * can be propagated to {@code edge.target()}.
     */
    default void addPFGEdge(PointerFlowEdge edge, Type type) {
        addPFGEdge(edge, new TypeFilter(type, this));
    }

    /**
     * Adds a pointer flow edge (with edge transfer) to the PFG.
     * The edge must not be changed after this call: the PFG may keep it
     * without the edge object (see
     * {@link Pointer#addEdge(PointerFlowEdge, Transfer)}).
     */
    void addPFGEdge(PointerFlowEdge edge, Transfer transfer);

    /**
     * Adds an entry point.
     * Notes that the method in entry point will be set as an entry in {@link CallGraph}
     */
    void addEntryPoint(EntryPoint entryPoint);

    /**
     * Adds a call edge.
     *
     * @param edge the added edge.
     */
    void addCallEdge(Edge<CSCallSite, CSMethod> edge);

    /**
     * Adds a context-sensitive method.
     *
     * @param csMethod the added context-sensitive method.
     */
    void addCSMethod(CSMethod csMethod);

    /**
     * Adds stmts to the analyzed program. Solver will process given stmts.
     *
     * @param csMethod the container method of the stmts
     * @param stmts    the added stmts
     */
    void addStmts(CSMethod csMethod, Collection<Stmt> stmts);

    /**
     * If a plugin takes over the analysis of a method, and wants this solver
     * to ignore the method (for precision and/or efficiency reasons),
     * then it could call this API with the method.
     * After that, this solver will not process the method body. A call of a
     * static method or constructor still initializes its class.
     * <p>
     * Typically, this API should be called at the initial stage of
     * pointer analysis, i.e., in {@link Plugin#onStart()}.
     *
     * @param method the method to be ignored.
     */
    void addIgnoredMethod(JMethod method);

    /**
     * @return whether {@link #addIgnoredMethod} was called for {@code method}.
     * A body that the solver skips for another reason (option
     * {@code only-app}) is not one of these.
     */
    boolean isIgnoredMethod(JMethod method);

    /**
     * @return whether work waits in the work list. When a plugin finds some
     * in its {@link Plugin#onPhaseFinish()}, another phase follows, unless
     * the time limit ends the analysis.
     */
    boolean hasPendingWork();

    /**
     * Analyzes the static initializer (i.e., &lt;clinit&gt;) of given class.
     *
     * @param cls the class to be initialized.
     */
    void initializeClass(JClass cls);

    /**
     * Initializes what the initialization of a class that directly implements
     * given interface initializes of it (JVM Spec. 5.5, step 7): the interface
     * and its superinterfaces, each if it declares a non-abstract, non-static
     * method. Does nothing unless the option
     * {@code initialize-default-superinterfaces} is on.
     *
     * @param iface the implemented interface.
     */
    void initializeImplementedInterface(@Nullable JClass iface);
    // ---------- side-effect APIs (end) ----------

    /**
     * @return the flows plugins added, or null if they are not kept (option
     * {@code pfg-plugin-flows}).
     */
    default @Nullable PluginFlows getPluginFlows() {
        return null;
    }

    /**
     * @return whether the points-to set of the variable holds only what the
     * one cast that uses it passes, and not all that arrives there (option
     * {@code cast-operand-filter}). Such a set cannot answer whether the cast
     * may fail.
     */
    default boolean isNarrowedByItsCast(Var var) {
        return false;
    }

    /**
     * @return pointer analysis result.
     */
    PointerAnalysisResult getResult();
}
