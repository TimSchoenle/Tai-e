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

package pascal.taie.analysis.pta.plugin.reflection;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.MergedArrayObjs;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * Option {@code reflection-get-class-uses}: {@code Object.getClass()} (for
 * {@link OthersModel}, which hears of its receivers) and
 * {@code Enum.getDeclaringClass()} are answered on every receiver, in
 * application and library code alike, where the program does more with the
 * class than to compare, name or test it ({@link ClassUses}). A call that is
 * not needed yet is answered once it is.
 */
public class ClassesByUse extends AnalysisModelPlugin {

    static final String OPTION = "reflection-get-class-uses";

    /**
     * The most dimensions of a reflectively made array whose class is given:
     * {@code Array.newInstance(array.getClass(), n)} has one more, and in a
     * loop that would not end. An array of more gives the unknown class that
     * names the call ({@link MetaObjHelper#getUnknownClassOf}).
     */
    static final int MOST_DIMENSIONS = 3;

    private static final Logger logger = LoggerFactory.getLogger(ClassesByUse.class);

    private final MetaObjHelper helper;

    /**
     * The hold of option {@code reflection-getters-model-return}, told every
     * class given, or {@code null} when the option is off.
     */
    private final @Nullable GetterReturnHold returnHold;

    /**
     * The merge of option {@code reflective-array-merge}, or {@code null}
     * when it is off.
     */
    private final @Nullable ReflectiveArrayMerge arrayMerge;

    /**
     * The calls that this model does not answer in full, or {@code null}
     * when they are not kept.
     */
    private final @Nullable UnresolvedReflection unresolved;

    private final ClassUses uses;

    /**
     * The call sites of each method that may return a class.
     */
    private final MultiMap<JMethod, Invoke> callers = Maps.newMultiMap();

    /**
     * {@code Enum.getDeclaringClass()}, answered at its calls.
     */
    private final JMethod declaringClass;

    /**
     * {@code Object.getClass()}, answered at its calls.
     */
    private final JMethod getClass;

    /**
     * The calls that run {@link #getClass} without naming it (a function
     * object, reflection), by the context it runs in.
     */
    private final MultiMap<Context, CSCallSite> classResults = Maps.newMultiMap();

    /**
     * The results of the calls that run {@link #declaringClass} without
     * naming it (a function object, reflection), by the context it runs in.
     */
    private final MultiMap<Context, CSVar> declaringResults = Maps.newMultiMap();

    /**
     * The array types that an answered call left out, by call.
     */
    private final MultiMap<Invoke, ArrayType> leftOut = Maps.newMultiMap();

    /**
     * The calls that got a receiver whose class they do not give.
     */
    private final Set<Invoke> unanswered = Sets.newSet();

    /**
     * The calls that give the object that names them.
     */
    private final Set<Invoke> marked = Sets.newSet();

    private final JClass objectClass;

    ClassesByUse(Solver solver, MetaObjHelper helper, @Nullable GetterReturnHold returnHold,
                 @Nullable ReflectiveArrayMerge arrayMerge,
                 @Nullable UnresolvedReflection unresolved) {
        super(solver);
        this.helper = helper;
        this.returnHold = returnHold;
        this.arrayMerge = arrayMerge;
        this.unresolved = unresolved;
        boolean onlyApp = solver.getOptions().getBoolean("only-app");
        uses = new ClassUses(hierarchy, callers::get, this::calleesOf,
                method -> solver.isIgnoredMethod(method) || onlyApp && !method.isApplication(),
                this::hasReceiver, this::open);
        objectClass = hierarchy.getJREClass(ClassNames.OBJECT);
        getClass = hierarchy.getJREMethod("<java.lang.Object: java.lang.Class getClass()>");
        declaringClass = hierarchy.getJREMethod(
                "<java.lang.Enum: java.lang.Class getDeclaringClass()>");
    }

    private Collection<JMethod> calleesOf(Invoke call) {
        Set<JMethod> callees = Sets.newLinkedSet();
        for (CSVar base : csManager.getCSVarsOf(baseOf(call))) {
            solver.getCallGraph().edgesOutOf(csManager.getCSCallSite(base.getContext(), call))
                    .map(edge -> edge.getCallee().getMethod()).forEach(callees::add);
        }
        return callees;
    }

    private boolean hasReceiver(Invoke call) {
        return csManager.getCSVarsOf(baseOf(call)).stream()
                .anyMatch(base -> !solver.getPointsToSetOf(base).isEmpty());
    }

    private static Var baseOf(Invoke call) {
        return InvokeUtils.getVar(call, BASE);
    }

    /**
     * To be called for each field that a reflective call reads.
     */
    void onReflectiveRead(JField field) {
        uses.onReflectiveRead(field);
    }

    /**
     * A call left without its classes gives one object that names it, for
     * every receiver it has: the calls on the class and their texts stay in
     * the result, and so does the place. All calls that are unanswered when
     * the solver has nothing left to do are marked together, so the order of
     * the work does not matter; a marked call stays marked.
     */
    @Override
    public void onPhaseFinish() {
        uses.onPhaseFinish();
        if (solver.hasPendingWork()) {
            return;
        }
        for (Invoke invoke : unanswered.stream().sorted().toList()) {
            if (marked.add(invoke)) {
                for (CSVar base : List.copyOf(csManager.getCSVarsOf(baseOf(invoke)))) {
                    if (!solver.getPointsToSetOf(base).isEmpty()) {
                        mark(base.getContext(), invoke);
                    }
                }
            }
        }
    }

    private void mark(Context context, Invoke invoke) {
        solver.addVarPointsTo(context, invoke.getResult(), helper.getClassNotGiven(invoke));
    }

    /**
     * The object of a call without its classes stands for the classes
     * related to them, too.
     */
    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.Class getComponentType()>",
            "<java.lang.Class: java.lang.Class componentType()>",
            "<java.lang.Class: java.lang.Class getSuperclass()>",
            "<java.lang.Class: java.lang.Class getDeclaringClass()>",
            "<java.lang.Class: java.lang.Class getEnclosingClass()>",
            "<java.lang.Class: java.lang.Class getNestHost()>"}, argIndexes = {BASE})
    public void relatedClass(Context context, Invoke invoke, PointsToSet classes) {
        if (invoke.getResult() != null) {
            for (CSObj given : classes) {
                if (MetaObjHelper.isClassNotGiven(given.getObject())) {
                    solver.addVarPointsTo(context, invoke.getResult(), given.getObject());
                }
            }
        }
    }

    /**
     * @param typedCopy whether the call's arrays are answered already
     */
    void getClass(Context context, Invoke invoke, Var result, PointsToSet recvObjs,
                  boolean typedCopy) {
        if (invoke.getContainer().equals(declaringClass)) {
            declaringResults.get(context).forEach(asked -> addDeclaringClasses(
                    asked.getContext(), asked.getVar(), invoke, recvObjs));
            return;
        }
        if (marked.contains(invoke)) {
            mark(context, invoke);
        }
        if (!uses.isNeeded(invoke)) {
            if (!typedCopy) {
                unanswered.add(invoke);
            }
            return;
        }
        addClasses(context, invoke, result, recvObjs, typedCopy);
    }

    private void addClasses(Context context, Invoke invoke, Var result, PointsToSet recvObjs,
                            boolean typedCopy) {
        for (CSObj recv : recvObjs) {
            Obj obj = recv.getObject();
            if (obj.getType() instanceof ClassType type) {
                giveClass(context, result, obj, type.getJClass());
            } else if (obj.getType() instanceof ArrayType type && !typedCopy) {
                if (arrayMerge != null && MergedArrayObjs.isMerged(obj)) {
                    arrayMerge.onGetClass(context, result, obj,
                            member -> isGiven(context, invoke, obj, member));
                } else if (isGiven(context, invoke, obj, type)) {
                    solver.addVarPointsTo(context, result, helper.getMetaObj(type));
                }
            }
        }
    }

    private void giveClass(Context context, Var result, Obj recv, JClass jclass) {
        if (returnHold != null) {
            returnHold.gotClass(recv, jclass);
        }
        solver.addVarPointsTo(context, result, helper.getMetaObj(jclass));
        if (jclass.isInterface()) {
            // an object known by an interface only, as in OthersModel#getClass
            solver.addVarPointsTo(context, result, helper.getMetaObj(objectClass));
        }
    }

    /**
     * The arrays that the code makes itself are finitely many types. A type
     * left out stands as the unknown class in the call's result, so that a
     * later call that would get it is reported as well.
     */
    private boolean isGiven(Context context, Invoke invoke, Obj array, ArrayType type) {
        if (type.dimensions() <= MOST_DIMENSIONS || array instanceof NewObj) {
            return true;
        }
        leftOut.put(invoke, type);
        solver.addVarPointsTo(context, invoke.getResult(), helper.getUnknownClassOf(invoke));
        report(invoke);
        return false;
    }

    private void report(Invoke invoke) {
        if (unresolved != null) {
            unresolved.add(invoke);
        }
    }

    /**
     * {@code Enum.getDeclaringClass()} at each of its calls, by the
     * receivers of that call: the superclass of the receiver's class, or
     * the class itself where the superclass is {@code Enum}. Its body would
     * give the classes of all enums to every caller, so it gives none. As
     * for {@code getClass}, in library code only where the class is needed.
     */
    @InvokeHandler(signature = "<java.lang.Enum: java.lang.Class getDeclaringClass()>", argIndexes = {BASE})
    public void getDeclaringClass(Context context, Invoke invoke, PointsToSet recvObjs) {
        Var result = invoke.getResult();
        if (result == null || recvObjs.isEmpty()) {
            return;
        }
        if (marked.contains(invoke)) {
            mark(context, invoke);
        }
        if (!invoke.getContainer().isApplication() && !uses.isNeeded(invoke)) {
            unanswered.add(invoke);
            return;
        }
        addDeclaringClasses(context, result, invoke, recvObjs);
    }

    private void addDeclaringClasses(Context context, Var result, Invoke invoke,
                                     PointsToSet recvObjs) {
        for (CSObj recv : recvObjs) {
            Obj obj = recv.getObject();
            if (obj.getType() instanceof ClassType type) {
                JClass jclass = type.getJClass();
                JClass above = jclass.getSuperClass();
                if (above == null) { // a missing class, or Object itself
                    report(invoke);
                } else {
                    giveClass(context, result, obj,
                            above.equals(declaringClass.getDeclaringClass()) ? jclass : above);
                }
            }
        }
    }

    /**
     * Answers a call that turned out to be needed, for all receivers it has.
     */
    private void open(Invoke invoke) {
        if (!unanswered.remove(invoke)) {
            return; // no receiver yet
        }
        boolean ofEnum = invoke.getMethodRef().resolve().equals(declaringClass);
        for (CSVar csBase : List.copyOf(csManager.getCSVarsOf(baseOf(invoke)))) {
            PointsToSet recvObjs = solver.getPointsToSetOf(csBase);
            if (ofEnum) {
                getDeclaringClass(csBase.getContext(), invoke, recvObjs);
            } else {
                getClass(csBase.getContext(), invoke, invoke.getResult(), recvObjs, false);
            }
        }
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        JMethod callee = edge.getCallee().getMethod();
        Invoke call = edge.getCallSite().getCallSite();
        if (call.getResult() == null || !uses.mayHoldClass(callee.getReturnType())) {
            uses.onNewEdge(call, callee);
            return;
        }
        if (callee.equals(declaringClass) || callee.equals(getClass)) {
            if (call.isDynamic() || !callee.equals(call.getMethodRef().resolveNullable())) {
                if (callee.equals(getClass)) {
                    addClassResult(edge, call);
                } else {
                    addDeclaringResult(edge, call);
                }
            } // else answered at the call
            return;
        }
        callers.put(callee, call);
        uses.onNewEdge(call, callee);
    }

    /**
     * {@code Object::getClass} and a reflective call of it: every receiver
     * that the function object or the call gives has its class given.
     */
    private void addClassResult(Edge<CSCallSite, CSMethod> edge, Invoke call) {
        Context callee = edge.getCallee().getContext();
        CSCallSite site = edge.getCallSite();
        if (classResults.put(callee, site)) {
            CSVar self = csManager.getCSVar(callee, getClass.getIR().getThis());
            addClasses(site.getContext(), call, call.getResult(), solver.getPointsToSetOf(self), false);
        }
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        super.onNewPointsToSet(csVar, pts);
        if (csVar.getVar().equals(getClass.getIR().getThis())) {
            for (CSCallSite site : List.copyOf(classResults.get(csVar.getContext()))) {
                Invoke call = site.getCallSite();
                addClasses(site.getContext(), call, call.getResult(), pts, false);
            }
        }
    }

    private void addDeclaringResult(Edge<CSCallSite, CSMethod> edge, Invoke call) {
        Context callee = edge.getCallee().getContext();
        CSVar result = csManager.getCSVar(edge.getCallSite().getContext(), call.getResult());
        if (declaringResults.put(callee, result)) {
            CSVar self = csManager.getCSVar(callee, declaringClass.getIR().getThis());
            addDeclaringClasses(result.getContext(), result.getVar(), call,
                    solver.getPointsToSetOf(self));
        }
    }

    /**
     * Logs what the option did, each call once, in a fixed order.
     */
    @Override
    public void onFinish() {
        Map<Invoke, String> needed = uses.needed();
        if (needed.isEmpty()) {
            throw new ConfigException(OPTION + " changes nothing: no reached getClass() call"
                    + " in library code or on an array is needed for more than a test");
        }
        logger.info("getClass by use: {} calls looked at, {} needed, {} not answered,"
                        + " {} with array types left out",
                uses.asked(), needed.size(), unanswered.size(), leftOut.keySet().size());
        needed.keySet().stream().sorted().forEach(call ->
                logger.info("[class needed] {} for {}", call, needed.get(call)));
        unanswered.stream().sorted().forEach(call ->
                logger.info("[class not given] {}", call));
        leftOut.keySet().stream().sorted().forEach(call ->
                logger.info("[array type left out] {} {}", call,
                        leftOut.get(call).stream().map(ArrayType::toString).sorted().toList()));
    }
}
