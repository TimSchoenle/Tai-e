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

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.cs.element.RelayDescriptor;
import pascal.taie.analysis.pta.core.cs.element.StaticField;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.CallBlockProbe;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.gson.GsonBoundFields;
import pascal.taie.analysis.pta.gson.GsonReadClosure;
import pascal.taie.analysis.pta.gson.GsonReadTargets;
import pascal.taie.analysis.pta.gson.GsonWriteAccessors;
import pascal.taie.analysis.pta.gson.GuavaInvokableDoor;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.BoxedValues;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.VoidType;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.function.Consumer;
import java.util.function.Function;

import static pascal.taie.analysis.graph.flowgraph.FlowKind.INSTANCE_STORE;
import static pascal.taie.analysis.graph.flowgraph.FlowKind.PARAMETER_PASSING;
import static pascal.taie.analysis.graph.flowgraph.FlowKind.RETURN;
import static pascal.taie.analysis.graph.flowgraph.FlowKind.STATIC_STORE;
import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * Models reflective-action methods, currently supports
 * <ul>
 *     <li>Class.newInstance()
 *     <li>Constructor.newInstance(Object[])
 *     <li>Method.invoke(Object,Object[])
 *     <li>Field.get(Object)
 *     <li>Field.set(Object,Object)
 *     <li>Array.newInstance(Class,int)
 *     <li>Array.newInstance(Class,int[])
 * </ul>
 * TODO: check accessibility
 */
public class ReflectiveActionModel extends AnalysisModelPlugin {

    private static final Logger logger = LogManager.getLogger(ReflectiveActionModel.class);

    /**
     * Descriptor for objects created by reflective newInstance() calls.
     */
    private static final String CALLER_ARGUMENTS = "reflection-caller-arguments";

    private static final Descriptor REF_OBJ_DESC = () -> "ReflectiveObj";

    static final String METHOD_SET_ACCESSIBLE = "<java.lang.reflect.Method: void setAccessible(boolean)>";

    static final String CONSTRUCTOR_SET_ACCESSIBLE =
            "<java.lang.reflect.Constructor: void setAccessible(boolean)>";

    private final Subsignature initNoArg;

    private final MetaObjHelper helper;

    private final TypeMatcher typeMatcher;

    /**
     * Descriptor of the relay pointers of reflective argument passing.
     */
    private static final RelayDescriptor ARGS_RELAY_DESC = () -> "ReflectiveArgsRelay";

    /**
     * Associates argument variable (Object[]) to its relay pointer, which
     * receives the elements of every array the variable points to and
     * passes them to the parameters of every reflective callee of the
     * calls that use the variable. One relay per (context, variable)
     * replaces one edge per (array, callee parameter) pair: the
     * parameters receive the same union of elements under the same type
     * filter.
     */
    private final Map<CSVar, MockPointer> argsRelays = Maps.newMap();

    /**
     * Checks the relays against the edges they replace; present only when
     * {@code -Dpx.reflargs.verify=true}.
     */
    private final @Nullable ReflectiveArgsVerifier verifier;

    /**
     * The boxing of primitive values, or null without its option.
     */
    private final @Nullable BoxedValues boxedValues;

    /**
     * Set of invocations that are annotated by the reflection log.
     */
    private final Set<Invoke> invokesWithLog;

    /**
     * Records all reflective targets resolved by reflection analysis.
     */
    private final MultiMap<Invoke, Object> allTargets = Maps.newMultiMap();

    private final SupertypeClosure supertypes;

    /**
     * The state of each {@code Method.invoke} call site in each context.
     */
    private final Map<CSCallSite, InstanceSite<JMethod>> invokeSites = Maps.newMap();

    /**
     * The state of each {@code Field.get} and {@code Field.set} call site in
     * each context.
     */
    private final Map<CSCallSite, InstanceSite<JField>> fieldSites = Maps.newMap();

    /**
     * The check of option {@code reflection-caller-arguments}, or {@code null}
     * when it is off.
     */
    private final @Nullable CallerArguments callerArguments;

    /**
     * Option {@code reflection-bounce-arguments}, or {@code null}.
     */
    private final @Nullable BounceArguments bounceArguments;

    /**
     * The held targets of the premise rules ({@code reflection-logging-access},
     * {@code reflection-relay-targets}), or {@code null} when no rule is on.
     */
    private final @Nullable HeldTargets heldTargets;

    /**
     * The rule of option {@code reflection-trampoline-bounce}, or
     * {@code null} when it is off or MethodUtil has another shape.
     */
    private final @Nullable TrampolineBounce trampolineBounce;

    /**
     * The fields core reflection never returns.
     */
    private final JdkMemberFilter memberFilter;

    /**
     * The check of option {@code reflection-encapsulated-fields}, or
     * {@code null} when it is off.
     */
    private final @Nullable EncapsulatedFields encapsulatedFields;

    /**
     * The check of option {@code reflection-encapsulated-methods:jdk-rules},
     * or {@code null} when it is off.
     */
    private final @Nullable EncapsulatedMethods encapsulatedMethods;

    /**
     * The check of option {@code reflection-new-instance-access}, or
     * {@code null} when it is off.
     */
    private final @Nullable NewInstanceAccess newInstanceAccess;

    /**
     * The rule of option {@code reflection-annotation-equals-members}, or
     * {@code null} when it is off.
     */
    private final @Nullable AnnotationEqualsMembers annotationEquals;

    /**
     * The trampoline class of option {@code reflection-trampoline-unnamed},
     * which counts as no JDK opener, or {@code null} when it is off or stands
     * down.
     */
    private final @Nullable JClass unnamedTrampoline;

    /**
     * The rule of option {@code reflection-jdk-by-module}, or {@code null}
     * when it is off or stands down.
     */
    private final @Nullable JdkByModule jdkByModule;

    /**
     * The check of option {@code reflection-openers-module-precise}, or
     * {@code null} when it is off or stands down.
     */
    private final @Nullable ModuleOpeners moduleOpeners;

    /**
     * The probe of option {@code probe-opener-sites}, or {@code null} when it
     * is off.
     */
    private final @Nullable OpenerSites openerSites;

    /**
     * The rule of option {@code reflection-openers-site-members}, or
     * {@code null} when it is off or stands down.
     */
    private final @Nullable OpenerSiteMembers siteMembers;

    /**
     * The rule of option {@code reflection-openers-reflective-receivers},
     * or {@code null} when it is off.
     */
    private final @Nullable ReceiverOpeners receiverOpeners;

    /**
     * The rule of option {@code reflection-openers-annotation-members}, or
     * {@code null} when it is off or stands down.
     */
    private final @Nullable AnnotationMemberOpeners annotationOpeners;

    /**
     * The receivers {@link #openReceiver} opened, so that each is handed to
     * {@link MemberObjs#forEachMember} once per call site.
     */
    private final Set<OpenedReceiver> openedReceivers = Sets.newSet();

    /**
     * The premise of option {@code reflection-client-jars} (S118-P9), or
     * {@code null} when it is off.
     */
    private final @Nullable MixerPremise mixer;

    /**
     * The rule of option {@code reflection-dmh-no-reflective}, or
     * {@code null} when it is off or stands down.
     */
    private final @Nullable DmhReflectiveTargets dmhTargets;

    /**
     * The rule of option {@code premise-trampoline-no-unsafe} (S118-P16), or
     * {@code null} when it is off or stands down.
     */
    private final @Nullable TrampolineNoUnsafe trampolineNoUnsafe;

    /**
     * The rule of option {@code premise-invokable-no-unsafe} (S118-C2), or
     * {@code null} when it is off or stands down.
     */
    private final @Nullable InvokableNoUnsafe invokableNoUnsafe;

    /**
     * The rule of option {@code reflection-trampoline-invocable}, or
     * {@code null} when it is off or stands down.
     */
    private final @Nullable TrampolineInvocable trampolineInvocable;

    /**
     * The rule of option {@code reflection-composite-data-object-guard}, or
     * {@code null} when it is off or stands down.
     */
    private final @Nullable CompositeDataObjectGuard compositeDataGuard;

    /**
     * The rule of option {@code reflection-rmi-dispatch-interface-methods}
     * (S120-P15, S120-P16), or {@code null} when it is off or both of its
     * sites stand down.
     */
    private final @Nullable DispatchInterfaceMethods dispatchInterfaceMethods;

    /**
     * The rule of option {@code guava-invokable-no-reflective}, or
     * {@code null} when it is off or stands down.
     */
    private final @Nullable GuavaInvokableDoor guavaInvokableDoor;

    /**
     * The relays of option {@code reflection-args-arity}, or {@code null}
     * when it is off (then {@link #argsRelays} passes the arguments).
     */
    private final @Nullable ArityRelays arityRelays;

    /**
     * The rule of option {@code reflection-args-positional}, or {@code null}
     * when it is off; it passes the arguments of the calls whose argument
     * array it resolves, {@link #arityRelays} or {@link #argsRelays} those
     * of the others.
     */
    private final @Nullable PositionalArgs positionalArgs;

    /**
     * The rule of option {@code reflection-hidden-constructors}, or
     * {@code null} when it is off.
     */
    private final @Nullable HiddenClassConstructors hiddenConstructors;

    /**
     * The merge of option {@code reflective-array-merge}, or {@code null}
     * when it is off.
     */
    private final @Nullable ReflectiveArrayMerge arrayMerge;

    /**
     * Told each field read here.
     */
    private final Consumer<JField> fieldReads;

    /**
     * The source of the edges of {@code Method.invoke} and
     * {@code Constructor.newInstance}: {@link ReflectiveEdgeSource#WRAPPING}
     * under option {@code reflection-ite-wrap}, else
     * {@link ReflectiveEdgeSource#INSTANCE}.
     */
    private final ReflectiveEdgeSource wrappingSource;

    ReflectiveActionModel(Solver solver, MetaObjHelper helper,
                          TypeMatcher typeMatcher, Set<Invoke> invokesWithLog,
                          @Nullable CallerArguments callerArguments,
                          @Nullable BounceArguments bounceArguments,
                          @Nullable HeldTargets heldTargets,
                          @Nullable TrampolineBounce trampolineBounce,
                          JdkMemberFilter memberFilter,
                          @Nullable EncapsulatedFields encapsulatedFields,
                          @Nullable EncapsulatedMethods encapsulatedMethods,
                          @Nullable JClass unnamedTrampoline,
                          @Nullable JdkByModule jdkByModule,
                          @Nullable ModuleOpeners moduleOpeners,
                          @Nullable OpenerSiteMembers siteMembers,
                          @Nullable ReceiverOpeners receiverOpeners,
                          @Nullable AnnotationMemberOpeners annotationOpeners,
                          @Nullable DmhReflectiveTargets dmhTargets,
                          @Nullable ArityRelays arityRelays,
                          @Nullable HiddenClassConstructors hiddenConstructors,
                          @Nullable ReflectiveArrayMerge arrayMerge,
                          Consumer<JField> fieldReads) {
        super(solver);
        this.heldTargets = heldTargets;
        this.trampolineBounce = trampolineBounce;
        this.memberFilter = memberFilter;
        this.encapsulatedFields = encapsulatedFields;
        this.encapsulatedMethods = encapsulatedMethods;
        this.newInstanceAccess = NewInstanceAccess.forSolver(solver);
        this.annotationEquals = AnnotationEqualsMembers.forSolver(solver);
        this.unnamedTrampoline = unnamedTrampoline;
        this.jdkByModule = jdkByModule;
        this.moduleOpeners = moduleOpeners;
        this.siteMembers = siteMembers;
        this.receiverOpeners = receiverOpeners;
        this.annotationOpeners = annotationOpeners;
        this.openerSites = solver.getOptions().getBoolean(OpenerSites.OPTION) ? new OpenerSites() : null;
        this.boxedValues = BoxedValues.forSolver(solver);
        this.mixer = MixerPremise.forSolver(solver);
        this.dmhTargets = dmhTargets;
        this.trampolineNoUnsafe = TrampolineNoUnsafe.forSolver(solver);
        this.invokableNoUnsafe = InvokableNoUnsafe.forSolver(solver);
        this.trampolineInvocable = TrampolineInvocable.forSolver(solver);
        this.compositeDataGuard = CompositeDataObjectGuard.forSolver(solver);
        this.dispatchInterfaceMethods = DispatchInterfaceMethods.forSolver(solver);
        this.guavaInvokableDoor = solver.getGuavaInvokableDoor();
        this.arityRelays = arityRelays;
        this.hiddenConstructors = hiddenConstructors;
        this.arrayMerge = arrayMerge;
        this.fieldReads = fieldReads;
        this.wrappingSource = solver.getOptions().getBoolean("reflection-ite-wrap")
                ? ReflectiveEdgeSource.WRAPPING
                : ReflectiveEdgeSource.INSTANCE;
        supertypes = new SupertypeClosure(hierarchy);
        initNoArg = Subsignature.getNoArgInit();
        this.helper = helper;
        this.typeMatcher = typeMatcher;
        this.callerArguments = callerArguments;
        this.bounceArguments = bounceArguments;
        this.invokesWithLog = invokesWithLog;
        if (arityRelays != null && ReflectiveArgsVerifier.isEnabled()) {
            // the verifier checks the one relay per variable of the option's off state
            throw new IllegalStateException("-Dpx.reflargs.verify=true does not check"
                    + " the relays of reflection-args-arity");
        }
        this.positionalArgs = PositionalArgs.forSolver(solver);
        if (positionalArgs != null && ReflectiveArgsVerifier.isEnabled()) {
            // positional calls pass no argument through the relays the verifier checks
            throw new IllegalStateException("-Dpx.reflargs.verify=true does not check"
                    + " the arguments of reflection-args-positional");
        }
        this.verifier = ReflectiveArgsVerifier.isEnabled()
                ? new ReflectiveArgsVerifier(solver, argsRelays)
                : null;
        if (encapsulatedMethods == null) {
            // without reflection-encapsulated-methods these calls have no
            // handler, as before the option (the super constructor
            // registered every handler before the fields were set)
            unregisterHandler(METHOD_SET_ACCESSIBLE);
            unregisterHandler(CONSTRUCTOR_SET_ACCESSIBLE);
        }
    }

    private void unregisterHandler(String signature) {
        JMethod api = hierarchy.getJREMethod(signature);
        if (api != null) {
            handlers.remove(api);
            relevantVarIndexes.remove(api);
        }
    }

    /**
     * @return whether a handler of this model is registered for the method
     * of {@code signature}
     */
    boolean handles(String signature) {
        JMethod api = hierarchy.getJREMethod(signature);
        return api != null && handlers.containsKey(api);
    }

    @InvokeHandler(signature = "<java.lang.Class: java.lang.Object newInstance()>", argIndexes = {BASE})
    public void classNewInstance(Context context, Invoke invoke, PointsToSet classes) {
        TestedClasses tested = solver.getTestedClasses();
        (tested == null ? classes : tested.receiversOf(invoke, classes)).forEach(obj -> {
            if (isInvalidTarget(invoke, obj)) {
                return;
            }
            JClass clazz = CSObjs.toClass(obj);
            if (clazz != null) {
                JMethod init = clazz.getDeclaredMethod(initNoArg);
                if (init != null && !isRefused(invoke, init, instanceRefusal(invoke, init))) {
                    ClassType type = clazz.getType();
                    CSObj csNewObj = newReflectiveObj(context, invoke, type);
                    addReflectiveCallEdge(context, invoke, csNewObj, init, null);
                }
            }
        });
    }

    @InvokeHandler(signature = "<java.lang.reflect.Constructor: java.lang.Object newInstance(java.lang.Object[])>", argIndexes = {BASE})
    public void constructorNewInstance(Context context, Invoke invoke, PointsToSet constructors) {
        if (hiddenConstructors != null && hiddenConstructors.constructsHidden(invoke)) {
            // the constructor of a hidden class defined just before: none of the world
            constructors.forEach(obj -> MemberObjs.forEachMember(context, invoke, obj, member ->
                    solver.getLeftOut().add("reflection-hidden-constructors", invoke, member)));
            return;
        }
        constructors.forEach(obj -> {
            if (isInvalidTarget(invoke, obj)) {
                return;
            }
            MemberObjs.forEachMember(context, invoke, obj, member -> {
                if (member instanceof JMethod constructor && constructor.isConstructor()
                        && !isRefused(invoke, constructor, constructorRefusal(invoke, constructor))) {
                    Runnable call = () -> {
                        ClassType type = constructor.getDeclaringClass().getType();
                        CSObj csNewObj = newReflectiveObj(context, invoke, type);
                        addReflectiveCallEdge(context, invoke, csNewObj,
                                constructor, invoke.getInvokeExp().getArg(0));
                    };
                    if (encapsulatedMethods == null || encapsulatedMethods.admits(
                            constructor, invoke.getContainer().getDeclaringClass(), call)) {
                        call.run();
                    }
                }
            });
        });
    }

    /**
     * @return whether a {@code Constructor.newInstance} call of
     * {@code constructor} still waits for it to be made accessible (option
     * {@code reflection-encapsulated-methods})
     */
    boolean waitsForOpening(JMethod constructor) {
        return encapsulatedMethods != null && encapsulatedMethods.isWaiting(constructor);
    }

    /**
     * {@code Unsafe.allocateInstance} makes an object of its class that no
     * constructor call made (the object comes from {@link ClassObjModel});
     * the relay rule stops a relay whose holder class it gets.
     */
    @InvokeHandler(signature = {
            "<sun.misc.Unsafe: java.lang.Object allocateInstance(java.lang.Class)>",
            "<jdk.internal.misc.Unsafe: java.lang.Object allocateInstance(java.lang.Class)>"},
            argIndexes = {0})
    public void allocateInstance(Context context, Invoke invoke, PointsToSet classes) {
        if (heldTargets == null) {
            return;
        }
        classes.forEach(obj -> {
            JClass clazz = CSObjs.toClass(obj);
            if (clazz != null) {
                heldTargets.onAllocateInstance(clazz, invoke, this::addHeldTarget);
            }
        });
    }

    /**
     * Option {@code reflection-client-jars} (S118-P9): a class outside the
     * client jars runs no client method or constructor reflectively, except
     * at the allowed sites.
     */
    private boolean dropsByMixer(Invoke invoke, JMethod target) {
        return mixer != null && mixer.isActive() && mixer.dropsMethod(invoke, target);
    }

    /**
     * Tells {@link LeftOut} a refusal.
     *
     * @param rule the rule that refuses {@code target} at {@code invoke}, or
     *             {@code null} if none does
     * @return whether a rule does
     */
    private boolean isRefused(Invoke invoke, JMethod target, @Nullable String rule) {
        if (rule == null) {
            return false;
        }
        solver.getLeftOut().add(rule, invoke, target);
        return true;
    }

    private @Nullable String instanceRefusal(Invoke invoke, JMethod init) {
        String unmatched = typeMatcher.refusal(invoke, init);
        if (unmatched != null) {
            return unmatched;
        }
        if (dropsByMixer(invoke, init)) {
            return MixerPremise.OPTION;
        }
        return newInstanceAccess == null || newInstanceAccess.admits(invoke, init) ? null
                : NewInstanceAccess.OPTION;
    }

    private @Nullable String constructorRefusal(Invoke invoke, JMethod constructor) {
        String rule = dispatchedRefusal(constructor);
        if (rule == null) {
            rule = typeMatcher.refusal(invoke, constructor);
        }
        if (rule != null) {
            return rule;
        }
        if (callerArguments != null && !callerArguments.admits(invoke, constructor.getParamCount())) {
            return CALLER_ARGUMENTS;
        }
        if (dropsByMixer(invoke, constructor)) {
            return MixerPremise.OPTION;
        }
        return dropsGsonConstructor(invoke, constructor) ? GsonReadClosure.OPTION
                : closedDoorRefusal(constructor);
    }

    private @Nullable String methodRefusal(Invoke invoke, @Nullable Invoke bounced, JMethod target) {
        String unmatched = typeMatcher.refusal(invoke, target);
        if (unmatched != null) {
            return unmatched;
        }
        if (bounced != null && typeMatcher.refusesArguments(bounced, target)) {
            return BounceArguments.OPTION;
        }
        if (annotationEquals != null && annotationEquals.drops(invoke, target)) {
            // the JDK's own array holds only members of an annotation type there
            return AnnotationEqualsMembers.OPTION;
        }
        return dropsByMixer(invoke, target) ? MixerPremise.OPTION : null;
    }

    /**
     * @return the rule that refuses the method a Method object at
     * {@code invoke} denotes, before dispatch on the receiver, or {@code null}
     */
    private @Nullable String targetRefusal(Invoke invoke, JMethod target) {
        if (trampolineInvocable != null && trampolineInvocable.drops(invoke, target)) {
            // the trampoline's ensureInvocableMethod throws before its call
            return TrampolineInvocable.OPTION;
        }
        if (compositeDataGuard != null && compositeDataGuard.drops(invoke, target)) {
            // the handler calls Method.invoke only for a Method declared by Object
            return CompositeDataObjectGuard.OPTION;
        }
        if (dispatchInterfaceMethods != null && dispatchInterfaceMethods.drops(invoke, target)) {
            // the JDK's own map holds only public methods of interfaces there
            return DispatchInterfaceMethods.OPTION;
        }
        if (dropsByMixer(invoke, target)) {
            // a target the relay rules held back and now release
            return MixerPremise.OPTION;
        }
        GsonWriteAccessors writeAccessors = solver.getGsonWriteAccessors();
        return writeAccessors != null && writeAccessors.dropsTarget(invoke, target)
                ? GsonWriteAccessors.OPTION : null;
    }

    /**
     * @return whether {@code obj} is an object that a reflective
     * {@code newInstance} call made ({@link #newReflectiveObj})
     */
    public static boolean isReflectiveObj(Obj obj) {
        return obj instanceof MockObj mockObj && mockObj.getDescriptor().equals(REF_OBJ_DESC);
    }

    private CSObj newReflectiveObj(Context context, Invoke invoke, ReferenceType type) {
        Obj newObj = heapModel.getMockObj(REF_OBJ_DESC,
                invoke, type, invoke.getContainer());
        // TODO: double-check if the heap context is proper
        CSObj csNewObj = csManager.getCSObj(context, newObj);
        Var result = invoke.getResult();
        if (result != null) {
            solver.addVarPointsTo(context, result, csNewObj);
        }
        return csNewObj;
    }

    /**
     * {@code Method.invoke} pairs every Method object with every receiver,
     * and is called again whenever either set grows. Each instance target
     * meets each receiver of a subtype of its declaring class once, when
     * the later of the two arrives (see {@link MemberReceiverIndex}); a
     * receiver of another type makes the JVM throw, and
     * {@code ClassHierarchy.dispatch} answers {@code null} for it.
     */
    @InvokeHandler(signature = "<java.lang.reflect.Method: java.lang.Object invoke(java.lang.Object,java.lang.Object[])>", argIndexes = {BASE, 0})
    public void methodInvoke(Context context, Invoke invoke,
                             PointsToSet mtdObjs, PointsToSet recvObjs) {
        Var argsVar = invoke.getInvokeExp().getArg(1);
        Invoke bounced = bounceArguments == null ? null : bounceArguments.callOf(context, invoke);
        InstanceSite<JMethod> site = site(invokeSites, context, invoke, JMethod::getDeclaringClass);
        MemberReceiverIndex.PairAction<JMethod, CSObj> call = (target, type, receivers) ->
                addDispatchedCallEdges(context, invoke, target, type, receivers, argsVar);
        site.index().addReceivers(
                site.receivers().unseen(recvObjs, argPointsTo(context, invoke, 0)), call);
        for (CSObj mtdObj : site.members().unseen(mtdObjs, argPointsTo(context, invoke, BASE))) {
            if (isInvalidTarget(invoke, mtdObj)) {
                continue;
            }
            MemberObjs.forEachMember(context, invoke, mtdObj, member -> {
                if (member instanceof JMethod target && !target.isConstructor()
                        && !isRefused(invoke, target, methodRefusal(invoke, bounced, target))
                        && (heldTargets == null || !heldTargets.holds(context, invoke, target))) {
                    addInvokeTarget(context, invoke, site, call, target, argsVar);
                }
            });
        }
    }

    private void addInvokeTarget(Context context, Invoke invoke, InstanceSite<JMethod> site,
                                 MemberReceiverIndex.PairAction<JMethod, CSObj> call,
                                 JMethod target, Var argsVar) {
        if (isRefused(invoke, target, targetRefusal(invoke, target))) {
            return;
        }
        if (encapsulatedMethods != null && !encapsulatedMethods.admits(target,
                invoke.getContainer().getDeclaringClass(),
                () -> addAdmittedInvokeTarget(context, invoke, site, call, target, argsVar))) {
            return;
        }
        addAdmittedInvokeTarget(context, invoke, site, call, target, argsVar);
    }

    /**
     * Adds {@code target} of the {@code Method.invoke} call {@code invoke}
     * once its caller may call it ({@link EncapsulatedMethods}).
     */
    private void addAdmittedInvokeTarget(Context context, Invoke invoke, InstanceSite<JMethod> site,
                                         MemberReceiverIndex.PairAction<JMethod, CSObj> call,
                                         JMethod target, Var argsVar) {
        solver.onReflectiveTarget(target, invoke.getContainer().getDeclaringClass());
        if (target.isStatic()) {
            if (!isRefused(invoke, target, dispatchedRefusal(target))) {
                addReflectiveCallEdge(context, invoke, null, target, argsVar);
            }
        } else if (!isOnNull(invoke)) {
            site.index().addMember(target, call);
        }
    }

    /**
     * @return whether the receiver, the first argument of a reflective
     * call or field access, is the constant null, as for a call meant for
     * static members. No receiver ever arrives there, so an instance member
     * need not wait for one; a program can hold millions of such pairs.
     */
    private static boolean isOnNull(Invoke invoke) {
        Var receiver = invoke.getInvokeExp().getArg(0);
        return receiver.isConst() && receiver.getConstValue() instanceof NullLiteral;
    }

    /**
     * @return how a target that {@link HeldTargets} held back is added
     */
    HeldTargets.TargetAdder heldTargetAdder() {
        return this::addHeldTarget;
    }

    /**
     * Adds a target that {@link HeldTargets} held back, as
     * {@link #methodInvoke} adds the others.
     */
    private void addHeldTarget(Context context, Invoke invoke, JMethod target) {
        Var argsVar = invoke.getInvokeExp().getArg(1);
        InstanceSite<JMethod> site = site(invokeSites, context, invoke, JMethod::getDeclaringClass);
        addInvokeTarget(context, invoke, site, (member, type, receivers) ->
                        addDispatchedCallEdges(context, invoke, member, type, receivers, argsVar),
                target, argsVar);
    }

    /**
     * {@code Field.get}: pairs fields and base objects like
     * {@link #methodInvoke}.
     */
    @InvokeHandler(signature = "<java.lang.reflect.Field: java.lang.Object get(java.lang.Object)>", argIndexes = {BASE, 0})
    public void fieldGet(Context context, Invoke invoke,
                         PointsToSet fldObjs, PointsToSet baseObjs) {
        Var result = invoke.getResult();
        if (result == null) {
            return;
        }
        CSVar to = csManager.getCSVar(context, result);
        accessFields(context, invoke, fldObjs, baseObjs,
                field -> {
                    StaticField sField = csManager.getStaticField(field);
                    solver.addPFGEdge(sField, to, FlowKind.STATIC_LOAD);
                    onRead(field);
                },
                (field, type, bases) -> {
                    for (CSObj baseObj : bases) {
                        InstanceField ifield = csManager.getInstanceField(baseObj, field);
                        solver.addPFGEdge(ifield, to, FlowKind.INSTANCE_LOAD);
                        allTargets.put(invoke, field); // record target
                    }
                    onRead(field);
                });
    }

    private void onRead(JField field) {
        fieldReads.accept(field);
    }

    /**
     * {@code Field.set}: pairs fields and base objects like
     * {@link #methodInvoke}.
     * <p>
     * A static final field gets nothing: by the specification of
     * {@code Field.set} (JDK 25 javadoc), a final field has write access
     * only if {@code setAccessible(true)} succeeded and the field is
     * non-static (and its class neither hidden nor a record); otherwise
     * {@code set} throws {@code IllegalAccessException}. This rests on
     * {@code Field.set}'s own refusal alone, as no setter handle is
     * modelled.
     */
    @InvokeHandler(signature = "<java.lang.reflect.Field: void set(java.lang.Object,java.lang.Object)>", argIndexes = {BASE, 0})
    public void fieldSet(Context context, Invoke invoke,
                         PointsToSet fldObjs, PointsToSet baseObjs) {
        CSVar from = csManager.getCSVar(context, invoke.getInvokeExp().getArg(1));
        accessFields(context, invoke, fldObjs, baseObjs,
                field -> {
                    if (field.isFinal()) {
                        return;
                    }
                    StaticField sfield = csManager.getStaticField(field);
                    solver.addPFGEdge(new PointerFlowEdge(
                            STATIC_STORE, from, sfield),
                            sfield.getType());
                },
                (field, type, bases) -> {
                    GsonWriteAccessors writeAccessors = solver.getGsonWriteAccessors();
                    if (writeAccessors != null && writeAccessors.dropsWrite(field)) {
                        solver.getLeftOut().add(GsonWriteAccessors.OPTION, invoke, field);
                        return;
                    }
                    for (CSObj baseObj : bases) {
                        InstanceField ifield = csManager.getInstanceField(baseObj, field);
                        solver.addPFGEdge(new PointerFlowEdge(
                                INSTANCE_STORE, from, ifield),
                                ifield.getType());
                        allTargets.put(invoke, field); // record target
                    }
                });
    }

    /**
     * Applies {@code staticAccess} to each new static field (after
     * initializing its class) and {@code instanceAccess} to each new pair of
     * an instance field and a base object of a subtype of its declaring
     * class. At the bound-field sites of gson (option
     * {@code gson-bound-fields-instance-only}) a field gson's Excluder
     * excludes gets neither. At the {@code Field.set} of gson's
     * {@code readIntoField} (option {@code gson-read-targets-kept}) a base
     * object gson cannot have made for a read gets no field.
     */
    private void accessFields(Context context, Invoke invoke,
                              PointsToSet fldObjs, PointsToSet baseObjs,
                              Consumer<JField> staticAccess,
                              MemberReceiverIndex.PairAction<JField, CSObj> instanceAccess) {
        InstanceSite<JField> site = site(fieldSites, context, invoke, JField::getDeclaringClass);
        Iterable<CSObj> bases = site.receivers().unseen(baseObjs, argPointsTo(context, invoke, 0));
        GsonReadTargets readTargets = solver.getGsonReadTargets();
        if (readTargets != null && readTargets.isSite(invoke)) {
            bases = readTargets.admitted(bases, base -> solver.getLeftOut().add(
                    GsonReadTargets.OPTION, invoke, base.getObject().getType()));
        }
        site.index().addReceivers(bases, instanceAccess);
        GsonBoundFields boundFields = solver.getGsonBoundFields();
        for (CSObj fldObj : site.members().unseen(fldObjs, argPointsTo(context, invoke, BASE))) {
            if (isInvalidTarget(invoke, fldObj)) {
                continue;
            }
            MemberObjs.forEachMember(context, invoke, fldObj, member -> {
                if (member instanceof JField field && !memberFilter.hides(field)
                        && !isExcluded(boundFields, invoke, field)) {
                    Runnable access = () -> {
                        if (field.isStatic()) {
                            initializeDeclaringClass(field);
                            staticAccess.accept(field);
                        } else if (!isOnNull(invoke)) {
                            site.index().addMember(field, instanceAccess);
                        }
                    };
                    if (encapsulatedFields == null
                            || encapsulatedFields.admits(field, invoke.getContainer().getDeclaringClass(), access)) {
                        access.run();
                    }
                }
            });
        }
    }

    private boolean isExcluded(@Nullable GsonBoundFields boundFields, Invoke invoke, JField field) {
        if (boundFields == null || !boundFields.excludes(invoke, field)) {
            return false;
        }
        solver.getLeftOut().add(GsonBoundFields.OPTION, invoke, field);
        return true;
    }

    /**
     * {@code setAccessible} and {@code trySetAccessible} of a Field object in
     * the JDK: the field may be accessed reflectively from now on (option
     * {@code reflection-encapsulated-fields}). Outside the JDK, in the mode
     * of option {@code reflection-encapsulated-fields-jdk-rules}: the field
     * if the caller may make it accessible
     * ({@link EncapsulatedFields#openBy}). The same for Method and
     * Constructor objects under option
     * {@code reflection-encapsulated-methods}. Under option
     * {@code reflection-openers-module-precise} a caller of the JDK opens a
     * member only as {@link ModuleOpeners} lets its module, and otherwise
     * by the rule for callers outside the JDK. Under option
     * {@code reflection-openers-site-members} a site of
     * {@link OpenerSiteMembers} takes only members of its shape.
     */
    @InvokeHandler(signature = {
            "<java.lang.reflect.AccessibleObject: void setAccessible(boolean)>",
            "<java.lang.reflect.Field: void setAccessible(boolean)>",
            METHOD_SET_ACCESSIBLE,
            CONSTRUCTOR_SET_ACCESSIBLE,
            "<java.lang.reflect.AccessibleObject: boolean trySetAccessible()>"},
            argIndexes = {BASE})
    public void setAccessible(Context context, Invoke invoke, PointsToSet objs) {
        JClass caller = invoke.getContainer().getDeclaringClass();
        boolean jdk = isJdkOpener(caller);
        if (!opensAnyMember(jdk)) {
            return;
        }
        // every site of OpenerSiteMembers is in a module of the JDK, so in a JDK opener
        OpenerSiteMembers.Applied site = siteMembers == null || !jdk ? null : siteMembers.siteOf(invoke);
        objs.forEach(obj -> openMembersOf(context, invoke, obj, caller, jdk, site));
    }

    /**
     * @return whether a {@code setAccessible} call in a class that is
     * ({@code jdk}) or is not a JDK opener may open a member under the
     * checks that are on
     */
    private boolean opensAnyMember(boolean jdk) {
        EncapsulatedFields fields = encapsulatedFields;
        EncapsulatedMethods methods = encapsulatedMethods;
        if (fields == null && methods == null) {
            return false;
        }
        return jdk || (fields != null && fields.jdkRules()) || methods != null;
    }

    /**
     * Option {@code reflection-openers-reflective-receivers}
     * ({@link ReceiverOpeners}): the reflective call edge of the
     * {@code Method.invoke} call {@code callSite} to {@code callee} opens the
     * members of {@code recvObj} as a {@code setAccessible} call statement
     * of the caller would, if {@code callee} is an instance method that
     * makes its receiver accessible. A lazy member placeholder is not
     * followed (the {@code Method.invoke} handler already reads it at this
     * site and context): it opens every member, or every member the caller
     * may, as without the option.
     */
    private void openReceiver(CSCallSite csCallSite, @Nullable CSObj recvObj, JMethod callee) {
        ReceiverOpeners rule = receiverOpeners;
        if (rule == null || recvObj == null || !rule.isOpener(callee)) {
            return;
        }
        Invoke callSite = csCallSite.getCallSite();
        JClass caller = callSite.getContainer().getDeclaringClass();
        boolean jdk = isJdkOpener(caller);
        if (!opensAnyMember(jdk) || !openedReceivers.add(new OpenedReceiver(csCallSite, recvObj))) {
            return;
        }
        if (recvObj.getObject().getAllocation() instanceof MemberSummary) {
            openAllReceivers(caller, jdk, callSite);
        } else {
            openMembersOf(csCallSite.getContext(), callSite, recvObj, caller, jdk, null);
        }
    }

    /**
     * Opens what an opener edge of {@code callSite} whose receiver is not
     * followed may open, as {@link UnseenFieldOpeners} does without option
     * {@code reflection-openers-reflective-receivers}: every member for a
     * JDK caller, else every member {@code caller} may make accessible.
     */
    private void openAllReceivers(JClass caller, boolean jdk, Invoke callSite) {
        EncapsulatedFields fields = encapsulatedFields;
        if (fields != null && fields.jdkRules()) {
            if (jdk) {
                fields.openAll(callSite);
            } else {
                fields.openAllBy(caller, callSite);
            }
        }
        EncapsulatedMethods methods = encapsulatedMethods;
        if (methods != null) {
            if (jdk) {
                methods.openAll(callSite);
            } else {
                methods.openAllBy(caller, callSite);
            }
        }
    }

    /** A receiver object of a reflective opener call, per call site. */
    private record OpenedReceiver(CSCallSite site, CSObj recvObj) {
    }

    /**
     * Opens the members of {@code obj}, made accessible at {@code invoke} in
     * {@code caller} (a JDK opener if {@code jdk}), as the
     * {@code setAccessible} handler does; {@code site} is the
     * {@link OpenerSiteMembers} site of {@code invoke}, or {@code null}.
     */
    private void openMembersOf(Context context, Invoke invoke, CSObj obj, JClass caller, boolean jdk,
                               OpenerSiteMembers.@Nullable Applied site) {
        EncapsulatedFields fields = encapsulatedFields;
        EncapsulatedMethods methods = encapsulatedMethods;
        MemberObjs.forEachMember(context, invoke, obj, member -> {
            if (site != null && !site.admits(member)) {
                // the JDK code passes this site only members of its shape
                return;
            }
            if (member instanceof JField field && fields != null) {
                if (jdk) {
                    boolean let = opensAny(caller, field.getDeclaringClass());
                    count(invoke, let ? fields.open(field) : fields.openBy(field, caller), !let);
                } else if (fields.jdkRules()) {
                    fields.openBy(field, caller);
                }
            } else if (member instanceof JMethod method && methods != null) {
                if (jdk) {
                    boolean let = opensAny(caller, method.getDeclaringClass());
                    count(invoke, let ? methods.open(method) : methods.openBy(method, caller), !let);
                } else {
                    methods.openBy(method, caller);
                }
            }
        });
    }

    /**
     * @return whether {@code caller}, a JDK opener, may make every member of
     * {@code declaring} accessible: always without option
     * {@code reflection-openers-module-precise}; with it, as
     * {@link ModuleOpeners#opensAny} says (a member it may not open opens by
     * the rules for callers outside the JDK)
     */
    private boolean opensAny(JClass caller, JClass declaring) {
        return moduleOpeners == null || moduleOpeners.opensAny(caller, declaring);
    }

    /**
     * Counts a member of a {@code setAccessible} call in the JDK for option
     * {@code probe-opener-sites}.
     */
    private void count(Invoke invoke, boolean opened, boolean denied) {
        if (openerSites != null) {
            openerSites.count(invoke, opened, denied);
        }
    }

    /**
     * @return whether {@code caller} counts as a class of the JDK where it
     * makes a member accessible: a class of a JDK package, but the
     * trampoline of option {@code reflection-trampoline-unnamed}; under
     * option {@code reflection-jdk-by-module} only one {@link JdkByModule}
     * keeps (not one of the class path in a package of no named module)
     */
    boolean isJdkOpener(JClass caller) {
        return caller != unnamedTrampoline && EncapsulatedFields.isJdk(caller)
                && (jdkByModule == null || jdkByModule.isJdk(caller));
    }

    /**
     * {@code AccessibleObject.setAccessible(AccessibleObject[], boolean)} in
     * the JDK, with an array: its elements are not followed, so every field
     * may be accessed reflectively from now on (option
     * {@code reflection-encapsulated-fields}). Outside the JDK, in the mode
     * of option {@code reflection-encapsulated-fields-jdk-rules}: every field
     * the caller may make accessible ({@link EncapsulatedFields#openAllBy}).
     * The same for Method and Constructor objects. Under option
     * {@code reflection-openers-annotation-members} the site of
     * {@link AnnotationMemberOpeners} opens every method of its shape and no
     * field.
     */
    @InvokeHandler(signature = "<java.lang.reflect.AccessibleObject: void setAccessible(java.lang.reflect.AccessibleObject[],boolean)>",
            argIndexes = {0})
    public void setAccessibleArray(Context context, Invoke invoke, PointsToSet arrays) {
        if ((encapsulatedFields == null && encapsulatedMethods == null) || arrays.isEmpty()) {
            return;
        }
        JClass caller = invoke.getContainer().getDeclaringClass();
        boolean jdk = isJdkOpener(caller);
        if (jdk && annotationOpeners != null && annotationOpeners.isSite(invoke)) {
            // a Method[] of getDeclaredMethods: no field; only members the
            // validation lets through
            if (encapsulatedMethods != null) {
                encapsulatedMethods.openShape(AnnotationMemberOpeners.SHAPE, invoke);
            }
            return;
        }
        if (encapsulatedFields != null) {
            if (jdk) {
                encapsulatedFields.openAll(invoke);
            } else if (encapsulatedFields.jdkRules()) {
                encapsulatedFields.openAllBy(caller, invoke);
            }
        }
        if (encapsulatedMethods != null) {
            if (jdk) {
                encapsulatedMethods.openAll(invoke);
            } else {
                encapsulatedMethods.openAllBy(caller, invoke);
            }
        }
    }

    /**
     * The state of one {@code Method.invoke}, {@code Field.get} or
     * {@code Field.set} call site in one context: the member objects and
     * receiver objects taken so far, and the instance members paired with
     * the receivers.
     */
    private record InstanceSite<M>(SeenObjs members, SeenObjs receivers,
                                   MemberReceiverIndex<M, CSObj> index) {
    }

    private <M> InstanceSite<M> site(Map<CSCallSite, InstanceSite<M>> sites,
                                     Context context, Invoke invoke,
                                     Function<? super M, JClass> declaringClassOf) {
        CSCallSite csCallSite = csManager.getCSCallSite(context, invoke);
        InstanceSite<M> site = sites.get(csCallSite);
        if (site == null) {
            site = new InstanceSite<>(
                    new SeenObjs(solver.makePointsToSet()),
                    new SeenObjs(solver.makePointsToSet()),
                    new MemberReceiverIndex<>(supertypes, declaringClassOf,
                            recvObj -> recvObj.getObject().getType()));
            sites.put(csCallSite, site);
        }
        return site;
    }

    private PointsToSet argPointsTo(Context context, Invoke invoke, int index) {
        return SeenObjs.livePointsTo(solver, context, invoke, index);
    }

    @InvokeHandler(signature = {
            "<java.lang.reflect.Array: java.lang.Object newInstance(java.lang.Class,int)>",
            "<java.lang.reflect.Array: java.lang.Object newInstance(java.lang.Class,int[])>"
    }, argIndexes = {0, 1})
    public void arrayNewInstance(Context context, Invoke invoke, PointsToSet pts, PointsToSet arrayObjs) {
        Var result = invoke.getResult();
        if (result == null) {
            return;
        }
        // option reflective-array-merge: the reference components, placed when the work list is empty
        List<ReferenceType> mergeable = arrayMerge != null && ReflectiveArrayMerge.covers(invoke)
                ? new ArrayList<>() : null;
        pts.forEach(obj -> {
            if (isInvalidTarget(invoke, obj)) {
                return;
            }
            Type baseType = CSObjs.toType(obj);
            if (baseType != null && !(baseType instanceof VoidType)
                    && !dropsGsonArray(invoke, obj)) {
                if (mergeable != null && baseType instanceof ReferenceType component) {
                    mergeable.add(component);
                } else {
                    resolveArrayRanks(invoke, arrayObjs).forEach(rank ->
                            createReflectiveArray(context, invoke, baseType, rank));
                }
            }
        });
        if (mergeable != null && !mergeable.isEmpty()) {
            Objects.requireNonNull(arrayMerge).await(context, invoke, mergeable);
        }
    }

    /**
     * Makes the arrays of option {@code reflective-array-merge}.
     */
    private final class ArrayPlacer implements ReflectiveArrayMerge.Placer {

        @Override
        public void separate(Context context, Invoke invoke, ReferenceType component) {
            createReflectiveArray(context, invoke, component, 1);
        }

        /**
         * A joined component is a target, as a separate array's type.
         */
        @Override
        public void joined(Invoke invoke, ArrayType arrayType) {
            allTargets.put(invoke, arrayType);
        }
    }

    /**
     * S2, S3 of option {@code gson-read-closure}: gson's construct bodies
     * make no object of a class outside the keep set.
     */
    private boolean dropsGsonConstructor(Invoke invoke, JMethod constructor) {
        GsonReadClosure gson = solver.getGsonReadClosure();
        return gson != null && gson.dropsConstructor(invoke, constructor);
    }

    /**
     * S4 of option {@code gson-read-closure}: gson's array adapter makes no
     * array type outside the keep set.
     */
    private boolean dropsGsonArray(Invoke invoke, CSObj classObj) {
        GsonReadClosure gson = solver.getGsonReadClosure();
        if (gson == null || !gson.dropsArray(invoke, classObj.getObject())) {
            return false;
        }
        solver.getLeftOut().add(GsonReadClosure.OPTION, invoke, classObj.getObject().getAllocation());
        return true;
    }

    private List<Integer> resolveArrayRanks(Invoke invoke, PointsToSet dimensionArrays) {
        List<Integer> ranks = new ArrayList<>();
        if (InvokeUtils.getVar(invoke, 1).getType() instanceof ArrayType) {
            dimensionArrays.forEach(arrayObj -> {
                Integer rank = getArrayRank(arrayObj);
                if (rank != null) {
                    ranks.add(rank);
                }
            });
        } else {
            ranks.add(1);
        }
        return ranks;
    }

    private static @Nullable Integer getArrayRank(CSObj arrayObj) {
        if (arrayObj.getObject().getAllocation() instanceof New stmt
                && stmt.getRValue() instanceof NewArray newArray
                && newArray.getLength().isConst()
                && newArray.getLength().getConstValue() instanceof IntLiteral intLiteral) {
            return intLiteral.getValue();
        }
        return null;
    }

    private void createReflectiveArray(
            Context context, Invoke invoke, Type baseType, int rank) {
        if (ReflectionAnalysis.ignoreImpreciseTarget(
                allTargets.get(invoke).size())) {
            return;
        }
        ArrayType arrayType = typeSystem.getArrayType(baseType, rank);
        CSObj csNewArray = newReflectiveObj(context, invoke, arrayType);
        allTargets.put(invoke, arrayType);
        if (rank > 1) {
            connectNestedArrays(context, invoke, csNewArray, arrayType, rank);
        }
    }

    private void connectNestedArrays(
            Context parentContext, Invoke invoke, CSObj parentArray,
            ArrayType parentType, int rank) {
        ArrayIndex parentIndex = csManager.getArrayIndex(parentArray);
        Type nestedType = parentType.elementType();
        for (int i = 1; i < rank; ++i) {
            Obj nestedArray = heapModel.getMockObj(
                    REF_OBJ_DESC, invoke + "[" + (i - 1) + "]",
                    nestedType, invoke.getContainer());
            Context nestedContext = selector.selectHeapContext(
                    csManager.getCSMethod(parentContext, invoke.getContainer()),
                    nestedArray);
            solver.addPointsTo(parentIndex, nestedContext, nestedArray);

            if (nestedType instanceof ArrayType arrayType) {
                CSObj nestedCSObj = csManager.getCSObj(parentContext, nestedArray);
                parentIndex = csManager.getArrayIndex(nestedCSObj);
                parentContext = nestedContext;
                nestedType = arrayType.elementType();
            }
        }
    }

    /**
     * Initializes the class that declares static field {@code field}, as
     * {@code Field.get} and {@code Field.set} of a static field do before
     * the access, like a direct static field access
     * ({@link pascal.taie.analysis.pta.plugin.ClassInitializer}). Without
     * it, a value only the static initializer stores never reaches the
     * reader (px/s115). A reflective static method or constructor target
     * needs no call here: {@code ClassInitializer.onNewMethod} initializes
     * its class when the target becomes reachable.
     */
    private void initializeDeclaringClass(JField field) {
        solver.initializeClass(field.getDeclaringClass());
    }

    /**
     * If a reflective invocation {@code invoke} is annotated by the log,
     * and the given {@code metaObj} is not generated by the log, then we treat
     * {@code metaObj} as an invalid target for {@code invoke}.
     */
    private boolean isInvalidTarget(Invoke invoke, CSObj metaObj) {
        return invokesWithLog.contains(invoke) && !helper.isLogMetaObj(metaObj);
    }

    /**
     * Whether a new target of {@code callSite} is ignored: the call site has
     * too many targets to be precise, Android mode skips the non-application
     * {@code callee}, or option {@code reflection-trampoline-bounce} lets
     * only MethodUtil's bounce enter the Trampoline. The target count is read
     * only when imprecise targets are ignored at all, and then again for every
     * new target, as each recorded target raises it.
     */
    private boolean isSkippedTarget(Invoke callSite, JMethod callee) {
        if (trampolineBounce != null && trampolineBounce.drops(callSite, callee)) {
            solver.getLeftOut().add("reflection-trampoline-bounce", callSite, callee);
            return true;
        }
        if (ReflectionAnalysis.ignoresImpreciseTargets()
                && ReflectionAnalysis.ignoreImpreciseTarget(allTargets.get(callSite).size())) {
            return true;
        }
        return ReflectionAnalysis.isAndroidMode() && !callee.isApplication();
    }

    /**
     * Option {@code reflection-dmh-no-reflective}: its name if the method a
     * {@code Method.invoke} runs (after dispatch on the receiver) is declared
     * by {@code DirectMethodHandle} or its {@code Holder}; an override in
     * another class keeps its edge, whatever the Method object names.
     */
    private @Nullable String dispatchedRefusal(JMethod callee) {
        return dmhTargets != null && dmhTargets.drops(callee) ? "reflection-dmh-no-reflective" : null;
    }

    /**
     * Options {@code guava-invokable-no-reflective} and
     * {@code gson-write-accessor-record}: the one by which the method or constructor
     * a {@code Method.invoke} (after dispatch on the receiver) or
     * {@code Constructor.newInstance} runs is one that only its library's
     * own bytecode calls.
     */
    private @Nullable String closedDoorRefusal(JMethod callee) {
        if (guavaInvokableDoor != null && guavaInvokableDoor.drops(callee)) {
            return GuavaInvokableDoor.OPTION;
        }
        GsonWriteAccessors writeAccessors = solver.getGsonWriteAccessors();
        return writeAccessors != null && writeAccessors.drops(callee) ? GsonWriteAccessors.OPTION : null;
    }

    /**
     * Options {@code premise-trampoline-no-unsafe} (S118-P16) and
     * {@code premise-invokable-no-unsafe} (S118-C2): the one by which the method
     * MethodUtil's bounce, the trampoline's or Guava
     * MethodInvokable#invokeInternal's {@code Method.invoke} runs (after
     * dispatch on the receiver) is declared by one of the Unsafe classes or
     * {@code AtomicReferenceFieldUpdater}, or a subclass of one.
     */
    private @Nullable String unsafeRefusal(Invoke callSite, JMethod callee) {
        if (trampolineNoUnsafe != null && trampolineNoUnsafe.drops(callSite, callee)) {
            return TrampolineNoUnsafe.OPTION;
        }
        return invokableNoUnsafe != null && invokableNoUnsafe.drops(callSite, callee)
                ? InvokableNoUnsafe.OPTION : null;
    }

    /**
     * @return the rule that refuses {@code callee}, the method a reflective
     * call runs, or {@code null}
     */
    private @Nullable String calleeRefusal(Invoke callSite, JMethod callee) {
        String rule = unsafeRefusal(callSite, callee);
        return rule != null ? rule : closedDoorRefusal(callee);
    }

    /**
     * Adds the call edge of a constructor or a static method, which needs
     * no dispatch.
     */
    private void addReflectiveCallEdge(
            Context callerCtx, Invoke callSite,
            @Nullable CSObj recvObj, JMethod callee, Var args) {
        if (isSkippedTarget(callSite, callee)
                || isRefused(callSite, callee, calleeRefusal(callSite, callee))) {
            return;
        }
        CallBlockProbe probe = solver.getCallBlockProbe();
        CallBlockProbe.Batch batch = probe == null ? null
                : probe.begin(callSite, CallBlockProbe.EdgeClass.REFLECTIVE);
        addResolvedCallEdge(callerCtx, callSite, recvObj, callee, args, batch);
        if (probe != null && batch != null) {
            probe.end(batch);
        }
    }

    /**
     * Adds the call edges of instance method {@code target} on
     * {@code receivers}, all of type {@code type}, dispatched once on that
     * type. The skip check stays per receiver: each edge added raises the
     * call site's target count that it reads. The block probe sees the
     * edges of one call as one batch.
     */
    private void addDispatchedCallEdges(
            Context callerCtx, Invoke callSite, JMethod target,
            Type type, Collection<CSObj> receivers, Var args) {
        JMethod callee = hierarchy.dispatch(type, target.getRef());
        if (callee == null) {
            return;
        }
        String rule = dispatchedRefusal(callee);
        if (rule == null) {
            rule = dropsByMixer(callSite, callee) ? MixerPremise.OPTION : calleeRefusal(callSite, callee);
        }
        if (isRefused(callSite, callee, rule)) {
            return;
        }
        CallBlockProbe probe = solver.getCallBlockProbe();
        CallBlockProbe.Batch batch = probe == null ? null
                : probe.begin(callSite, CallBlockProbe.EdgeClass.REFLECTIVE);
        for (CSObj recvObj : receivers) {
            if (!isSkippedTarget(callSite, target)) {
                addResolvedCallEdge(callerCtx, callSite, recvObj, callee, args, batch);
            }
        }
        if (probe != null && batch != null) {
            probe.end(batch);
        }
    }

    /**
     * Adds the reflective call edge to {@code callee}.
     *
     * @param batch the block probe's batch the edge is offered to, null
     *              when the probe is off
     */
    private void addResolvedCallEdge(
            Context callerCtx, Invoke callSite,
            @Nullable CSObj recvObj, JMethod callee, Var args,
            CallBlockProbe.@Nullable Batch batch) {
        CSCallSite csCallSite = csManager.getCSCallSite(callerCtx, callSite);
        Context calleeCtx;
        if (callee.isStatic()) {
            calleeCtx = selector.selectContext(csCallSite, callee);
        } else {
            calleeCtx = selector.selectContext(csCallSite, recvObj, callee);
            // pass receiver object to 'this' variable of callee
            solver.addVarPointsTo(calleeCtx, callee.getIR().getThis(), recvObj);
        }
        // the edge derives its args from the call site
        if (ReflectiveEdgeSource.argsOf(callSite) != args) {
            throw new IllegalStateException("args " + args + " of the reflective call "
                    + callSite + " are not its last argument");
        }
        // Class.newInstance (no args) rethrows the target's exceptions
        ReflectiveCallEdge callEdge = new ReflectiveCallEdge(csCallSite,
                csManager.getCSMethod(calleeCtx, callee),
                args == null ? ReflectiveEdgeSource.INSTANCE : wrappingSource);
        if (batch != null) {
            batch.offer(callee.isStatic() ? null : recvObj, callEdge.getCallee(),
                    csCallSite.getEdges().contains(callEdge) ? null : callEdge);
        }
        solver.addCallEdge(callEdge);
        openReceiver(csCallSite, recvObj, callee);
        allTargets.put(callSite, callee); // record target
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (heldTargets != null) {
            heldTargets.onNewCallEdge(edge, this::addHeldTarget);
        }
        if (edge instanceof ReflectiveCallEdge refEdge) {
            Context callerCtx = refEdge.getCallSite().getContext();
            // pass argument
            Var args = refEdge.getArgs();
            if (args != null) {
                CSVar csArgs = csManager.getCSVar(callerCtx, args);
                boolean positional = positionalArgs != null && positionalArgs.pass(callerCtx,
                        refEdge.getCallSite().getCallSite(),
                        refEdge.getCallee().getContext(), refEdge.getCallee().getMethod());
                if (!positional) {
                    if (arityRelays != null) {
                        arityRelays.pass(refEdge.getCallSite().getCallSite(), csArgs, refEdge.getCallee().getContext(),
                                refEdge.getCallee().getMethod());
                    } else {
                        passReflectiveArgs(refEdge, getArgsRelay(csArgs));
                    }
                }
                if (verifier != null) {
                    verifier.addEdge(csArgs, refEdge);
                }
            }
            // pass return value
            Invoke invoke = refEdge.getCallSite().getCallSite();
            Context calleeCtx = refEdge.getCallee().getContext();
            JMethod callee = refEdge.getCallee().getMethod();
            Var result = invoke.getResult();
            if (result != null && isConcerned(callee.getReturnType())) {
                CSVar csResult = csManager.getCSVar(callerCtx, result);
                callee.getIR().getReturnVars().forEach(ret -> {
                    CSVar csRet = csManager.getCSVar(calleeCtx, ret);
                    solver.addPFGEdge(csRet, csResult, RETURN);
                });
            }
            if (boxedValues != null && !callee.isConstructor()) {
                boxedValues.passResult(refEdge.getCallSite(), callee.getReturnType());
            }
        }
    }

    /**
     * Returns the relay pointer of the given argument variable. A new relay
     * receives the elements of the arrays the variable points to now;
     * {@link #onNewPointsToSet} connects the arrays that arrive later.
     */
    private MockPointer getArgsRelay(CSVar csArgs) {
        MockPointer relay = argsRelays.get(csArgs);
        if (relay == null) {
            relay = csManager.getMockPointer(ARGS_RELAY_DESC, csArgs,
                    typeSystem.getClassType(ClassNames.OBJECT));
            argsRelays.put(csArgs, relay);
            connectArrays(relay, solver.getPointsToSetOf(csArgs));
        }
        return relay;
    }

    private void connectArrays(MockPointer relay, PointsToSet arrays) {
        arrays.forEach(array -> solver.addPFGEdge(
                csManager.getArrayIndex(array), relay, PARAMETER_PASSING));
    }

    private void passReflectiveArgs(ReflectiveCallEdge edge, MockPointer relay) {
        Context calleeCtx = edge.getCallee().getContext();
        JMethod callee = edge.getCallee().getMethod();
        callee.getIR().getParams().forEach(param -> {
            Type paramType = param.getType();
            if (isConcerned(paramType)) {
                CSVar csParam = csManager.getCSVar(calleeCtx, param);
                solver.addPFGEdge(new PointerFlowEdge(
                                PARAMETER_PASSING, relay, csParam),
                        paramType);
            }
        });
    }

    static boolean isConcerned(Type type) {
        return type instanceof ClassType || type instanceof ArrayType;
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        super.onNewPointsToSet(csVar, pts);
        if (heldTargets != null) {
            heldTargets.onNewPointsToSet(csVar, pts, this::addHeldTarget);
        }
        MockPointer relay = argsRelays.get(csVar);
        if (relay != null) {
            connectArrays(relay, pts);
        }
        if (arityRelays != null) {
            arityRelays.onNewPointsToSet(csVar, pts);
        }
        if (verifier != null) {
            verifier.onProgress();
        }
    }

    @Override
    public void onNewStmt(Stmt stmt, JMethod container) {
        super.onNewStmt(stmt, container);
        if (callerArguments != null) {
            callerArguments.onNewStmt(stmt, container);
        }
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        if (callerArguments != null) {
            callerArguments.onNewCSMethod(csMethod);
        }
    }

    @Override
    public void onPhaseFinish() {
        // the arrays placed here may still bring a relay call its admitted
        // target: its held targets then wait for the next phase. Placing can
        // add nothing new, and then no phase follows
        boolean arraysOnTheirWay = false;
        if (arrayMerge != null) {
            boolean placed = arrayMerge.placeWaiting(new ArrayPlacer());
            // the class of merged arrays can bring its new members back as
            // components without any work for the solver, and then no phase follows
            while (arrayMerge.hasWaiting() && !solver.hasPendingWork()) {
                placed |= arrayMerge.placeWaiting(new ArrayPlacer());
            }
            arraysOnTheirWay = placed && solver.hasPendingWork();
        }
        if (callerArguments != null) {
            for (Invoke invoke : callerArguments.update()) {
                solver.getLeftOut().forget(CALLER_ARGUMENTS, invoke);
                Var base = InvokeUtils.getVar(invoke, BASE);
                for (CSVar csBase : List.copyOf(csManager.getCSVarsOf(base))) {
                    constructorNewInstance(csBase.getContext(), invoke,
                            solver.getPointsToSetOf(csBase));
                }
            }
        }
        if (heldTargets != null && !arraysOnTheirWay) {
            heldTargets.release(solver, this::addHeldTarget);
        }
        if (verifier != null) {
            // another plugin may still add work in its own onPhaseFinish
            verifier.verify(false);
        }
    }

    @Override
    public void onFinish() {
        if (arityRelays != null) {
            arityRelays.tell(solver.getLeftOut());
        }
        if (heldTargets != null) {
            Decisions.add(solver.getResult(), "held-target", heldTargets.decisions());
        }
        if (encapsulatedMethods != null) {
            Decisions.add(solver.getResult(), "method-not-opened", encapsulatedMethods.decisions());
        }
        if (newInstanceAccess != null) {
            Decisions.add(solver.getResult(), NewInstanceAccess.KIND, newInstanceAccess.decisions());
        }
        if (encapsulatedFields != null) {
            Decisions.add(solver.getResult(), "field-not-opened", encapsulatedFields.decisions());
        }
        if (openerSites != null) {
            openerSites.log();
        }
        if (siteMembers != null) {
            siteMembers.log();
        }
        if (callerArguments != null) {
            logger.info("{}{}", callerArguments.describe(), solver.isStoppedByTimeLimit()
                    ? " (stopped early: a refused target may be one that a further phase adds)" : "");
        }
        if (verifier != null) {
            if (solver.isStoppedByTimeLimit()) {
                // work is left on the work list: only the running check applies
                verifier.verify(false);
            } else {
                verifier.verify(true);
            }
        }
    }

    MultiMap<Invoke, Object> getAllTargets() {
        return allTargets;
    }
}
