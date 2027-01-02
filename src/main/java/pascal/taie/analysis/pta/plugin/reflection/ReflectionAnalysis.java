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
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.selector.ApplicationMethods;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.CompositePlugin;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.ConfigException;
import pascal.taie.config.JdkImage;
import pascal.taie.frontend.java.closedworld.ResourceClassLists;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.MapEntry;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.Set;

public class ReflectionAnalysis extends CompositePlugin {

    private static final Logger logger = LoggerFactory.getLogger(ReflectionAnalysis.class);

    private static final int DEFAULT_IMPRECISE_THRESHOLD = 50;

    private static final int ANDROID_IMPRECISE_THRESHOLD = 5;

    private static boolean ignoreImpreciseTarget = false;

    private Solver solver;

    private LogBasedModel logBasedModel;

    private InferenceModel inferenceModel;

    private ReflectiveActionModel reflectiveActionModel;

    /**
     * The calls on unknown classes, or {@code null} without string-constant
     * inference.
     */
    private @Nullable UnresolvedReflection unresolved;

    /**
     * Option {@code reflection-caller-class}, {@code null} when it is off.
     */
    private @Nullable CallerClassNames callerClasses;

    /**
     * The lazy members (option {@code reflection-members-lazy}), or
     * {@code null} when every member object is concrete.
     */
    private @Nullable LazyMembers lazyMembers;

    /**
     * The merge of reflective arrays (option {@code reflective-array-merge}),
     * or {@code null} when it is off.
     */
    private @Nullable ReflectiveArrayMerge arrayMerge;

    /**
     * @return short name of reflection API in given {@link Invoke}.
     */
    public static String getShortName(Invoke invoke) {
        MethodRef ref = invoke.getMethodRef();
        String className = ref.getDeclaringClass().getSimpleName();
        String methodName = ref.getName();
        return className + "." + methodName;
    }

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
        AnalysisOptions options = solver.getOptions();
        // first: the stand-down check reads class files, which the frontend
        // releases once a class's IR is built (the relay readers below build IR)
        DmhReflectiveTargets dmhTargets = dmhTargets(options, solver);
        RelayHoldersOwnNew ownNew = relayHoldersOwnNew(options, solver);
        MetaObjHelper helper = new MetaObjHelper(solver);
        EmptyArrays emptyArrays = options.getBoolean("reflection-empty-arrays")
                ? new EmptyArrays() : null;
        if (options.getBoolean(NamedLookups.OPTION) && !options.getBoolean("reflection-tested-methods")) {
            throw new ConfigException(NamedLookups.OPTION + " needs reflection-tested-methods:true");
        }
        TypeMatcher typeMatcher = new TypeMatcher(solver.getTypeSystem(),
                options.getBoolean("reflection-box-arguments"), emptyArrays,
                options.getBoolean("reflection-tested-constructors")
                        ? new TestedConstructors() : null,
                options.getBoolean("reflection-tested-methods")
                        ? new TestedMethods(options.getBoolean(NamedLookups.OPTION)
                        ? NamedLookups.of(solver.getHierarchy()) : null) : null);
        String logPath = solver.getOptions().getString("reflection-log");
        logBasedModel = new LogBasedModel(solver, helper, logPath);
        Set<Invoke> invokesWithLog = logBasedModel.getInvokesWithLog();
        String reflection = solver.getOptions().getString("reflection-inference");
        int lazyThreshold = lazyThreshold(solver.getOptions().getInt("reflection-members-lazy"),
                reflection, solver.getOptions().getBoolean("reflection-members"),
                isAndroidMode());
        if (lazyThreshold >= 0 || solver.getOptions().getBoolean("reflection-members-unify")) {
            MemberFieldUnification.install(solver, helper);
        }
        lazyMembers = lazyThreshold < 0 ? null
                : new LazyMembers(solver, lazyThreshold, invokesWithLog);
        ExactParameters exactParameters = options.getBoolean("reflection-exact-params")
                ? new ExactParameters(emptyArrays) : null;
        if (exactParameters != null && !"string-constant".equals(reflection)) {
            throw new ConfigException("reflection-exact-params needs"
                    + " reflection-inference:string-constant");
        }
        JdkMemberFilter memberFilter = JdkMemberFilter.of(solver.getHierarchy());
        int castInstances = castInstances(options.getInt(UnresolvedInstances.OPTION),
                reflection, isAndroidMode());
        boolean recordConstructors = options.getBoolean("reflection-record-constructors");
        if (recordConstructors && (!"string-constant".equals(reflection) || lazyMembers != null)) {
            // the lazy members of a lookup would bypass the rule
            throw new ConfigException("reflection-record-constructors needs"
                    + " reflection-inference:string-constant and no reflection-members-lazy");
        }
        // option reflection-getters-model-return: refused without
        // string-constant inference and reflection-members, with lazy members
        GetterReturnHold returnHold = GetterReturnHold.of(solver, invokesWithLog, lazyMembers != null);
        if ("string-constant".equals(reflection)) {
            inferenceModel = new StringBasedModel(solver, helper, invokesWithLog, lazyMembers,
                    exactParameters, memberFilter,
                    recordConstructors ? RecordConstructors.of(solver) : null, returnHold);
        } else if ("solar".equals(reflection)) {
            inferenceModel = new SolarModel(solver, helper, typeMatcher, invokesWithLog);
        } else if (reflection == null) {
            inferenceModel = InferenceModel.getDummy(solver);
        } else {
            throw new IllegalArgumentException("Illegal reflection option: " + reflection);
        }
        boolean callerArguments = options.getBoolean("reflection-caller-arguments");
        if (callerArguments && (lazyMembers != null || isAndroidMode())) {
            throw new ConfigException("reflection-caller-arguments is refused with"
                    + " reflection-members-lazy and in Android mode");
        }
        boolean loggingAccess = options.getBoolean("reflection-logging-access");
        if (loggingAccess && !"string-constant".equals(reflection)) {
            // Solar's own Method.invoke handler would add the held targets
            throw new ConfigException("reflection-logging-access needs"
                    + " reflection-inference:string-constant");
        }
        boolean relayTargets = options.getBoolean("reflection-relay-targets");
        if (relayTargets && !"string-constant".equals(reflection)) {
            // Solar's own Method.invoke handler would add the held targets
            throw new ConfigException("reflection-relay-targets needs"
                    + " reflection-inference:string-constant");
        }
        boolean relayLocalStops = options.getBoolean("reflection-relay-local-stops");
        if (relayLocalStops && !relayTargets) {
            throw new ConfigException("reflection-relay-local-stops needs reflection-relay-targets:true");
        }
        List<HeldTargets.Rule> rules = new ArrayList<>();
        LoggingAccessTargets loggingRule = loggingAccess
                ? LoggingAccessTargets.of(solver.getHierarchy()) : null;
        if (loggingRule != null) {
            rules.add(loggingRule);
        }
        if (relayTargets) {
            rules.addAll(RelayTargets.of(solver.getHierarchy()));
        }
        HeldTargets.Rule urlHandlerRule = urlHandlerRelay(options, solver);
        if (urlHandlerRule != null) {
            rules.add(urlHandlerRule);
        }
        boolean trampolineBounce = options.getBoolean("reflection-trampoline-bounce");
        if (trampolineBounce && !"string-constant".equals(reflection)) {
            // Solar's own Method.invoke handler would add the dropped edges
            throw new ConfigException("reflection-trampoline-bounce needs"
                    + " reflection-inference:string-constant");
        }
        EncapsulatedFields encapsulatedFields = encapsulatedFields(options);
        EncapsulatedMethods encapsulatedMethods = encapsulatedMethods(options);
        TrampolineBounce bounceRule = trampolineBounce ? TrampolineBounce.of(solver.getHierarchy()) : null;
        JClass unnamedTrampoline = options.getBoolean(TrampolineUnnamed.OPTION)
                ? TrampolineUnnamed.of(solver.getHierarchy(),
                encapsulatedFields != null || encapsulatedMethods != null, bounceRule != null,
                JdkImage.isReadBy(World.get().getOptions()))
                : null;
        ModuleOpeners moduleOpeners = (encapsulatedFields != null || encapsulatedMethods != null)
                && options.getBoolean(ModuleOpeners.OPTION)
                ? ModuleOpeners.of(JdkImage.isReadBy(World.get().getOptions()))
                : null;
        boolean siteMembersBase = options.getBoolean(OpenerSiteMembers.OPTION);
        boolean siteMembersWide = options.getBoolean(OpenerSiteMembers.WIDE_OPTION);
        OpenerSiteMembers siteMembers = (encapsulatedFields != null || encapsulatedMethods != null)
                && (siteMembersBase || siteMembersWide)
                ? OpenerSiteMembers.of(solver.getHierarchy(), JdkImage.isReadBy(World.get().getOptions()),
                siteMembersBase, siteMembersWide)
                : null;
        JdkByModule jdkByModule = (encapsulatedFields != null || encapsulatedMethods != null)
                && options.getBoolean(JdkByModule.OPTION)
                ? JdkByModule.of(World.get().getOptions().getWorldBuilderClass(),
                JdkImage.isReadBy(World.get().getOptions()),
                encapsulatedFields == null || encapsulatedFields.jdkRules())
                : null;
        ReceiverOpeners receiverOpeners = (encapsulatedFields != null || encapsulatedMethods != null)
                && options.getBoolean(ReceiverOpeners.OPTION)
                ? ReceiverOpeners.of(solver.getHierarchy())
                : null;
        AnnotationMemberOpeners annotationOpeners = encapsulatedMethods != null
                && options.getBoolean(AnnotationMemberOpeners.OPTION)
                ? AnnotationMemberOpeners.of(solver.getHierarchy(), JdkImage.isReadBy(World.get().getOptions()))
                : null;
        HeldTargets heldTargets = rules.isEmpty() ? null : new HeldTargets(rules, relayLocalStops, ownNew);
        arrayMerge = ReflectiveArrayMerge.of(solver, helper);
        UnresolvedReflection calls = "string-constant".equals(reflection)
                ? new UnresolvedReflection(solver) : null;
        unresolved = calls;
        ClassesByUse byUse = options.getBoolean(ClassesByUse.OPTION)
                ? new ClassesByUse(solver, helper, returnHold, arrayMerge, calls) : null;
        MemberFieldModel memberFields = memberFields(options, solver, helper, calls);
        reflectiveActionModel = new ReflectiveActionModel(solver, helper,
                typeMatcher, invokesWithLog,
                callerArguments ? new CallerArguments(solver, typeMatcher) : null,
                bounceArguments(options, solver),
                heldTargets,
                bounceRule,
                memberFilter,
                encapsulatedFields,
                encapsulatedMethods,
                unnamedTrampoline,
                jdkByModule,
                moduleOpeners,
                siteMembers,
                receiverOpeners,
                annotationOpeners,
                dmhTargets,
                options.getBoolean("reflection-args-arity") ? new ArityRelays(solver) : null,
                hiddenConstructors(options),
                arrayMerge,
                field -> {
                    if (byUse != null) {
                        byUse.onReflectiveRead(field);
                    }
                    if (memberFields != null) {
                        memberFields.onReflectiveRead(field);
                    }
                });

        if (isAndroidMode()) {
            ignoreImpreciseTarget = true;
        }

        String mode = options.getString(AnnotationProxyModel.OPTION);
        String annotationMode = mode == null || mode.equals("none") ? null : mode;
        if (annotationMode == null && options.getBoolean(AnnotationProxyModel.TYPES_OPTION)) {
            throw new ConfigException(AnnotationProxyModel.TYPES_OPTION + " needs " + AnnotationProxyModel.OPTION);
        }
        addPlugin(logBasedModel,
                inferenceModel,
                reflectiveActionModel,
                new OthersModel(solver, helper, returnHold, arrayMerge, calls, byUse,
                        annotationMode == null));
        if (options.getBoolean(FieldNameLookups.OPTION)) {
            if (!(inferenceModel instanceof StringBasedModel lookups)) {
                throw new ConfigException(FieldNameLookups.OPTION + " needs"
                        + " reflection-inference:string-constant");
            }
            addPlugin(new FieldNameLookups(solver, lookups, calls));
        }
        if (byUse != null) {
            addPlugin(byUse);
        }
        if (byUse != null || memberFields != null && memberFields.asksUses()) {
            addPlugin(new RelatedOfNotGiven(solver));
        }
        EncapsulatedFields jdkRulesFields = encapsulatedFields != null && encapsulatedFields.jdkRules()
                ? encapsulatedFields : null;
        if (jdkRulesFields != null || encapsulatedMethods != null) {
            addPlugin(UnseenFieldOpeners.of(solver.getHierarchy(), jdkRulesFields,
                    encapsulatedMethods, reflectiveActionModel, receiverOpeners));
        }
        // option service-loader-providers: read before ClassObjModel, which
        // bounds the checked Class.forName results only while the model is on
        ServiceLoaderModel serviceLoader = options.getBoolean("service-loader-providers")
                ? ServiceLoaderModel.of(solver, helper) : null;
        if (calls != null) {
            addPlugin(new ClassObjModel(solver, helper, invokesWithLog, calls,
                    serviceLoader == null ? null : new ForNameGuards()));
            if (options.getBoolean("reflection-caller-class")) {
                callerClasses = new CallerClassNames(solver, calls,
                        new ApplicationMethods(
                                World.get().getOptions().getAppClassPath(),
                                World.get().getOptions().getClassPath())
                                .requiredBy("reflection-caller-class"));
                addPlugin(callerClasses);
            }
            addPlugin(new ReflectArrayModel(solver, calls));
            addPlugin(new RecordComponentModel(solver, helper, calls));
            if (options.getBoolean(FieldTypeModel.OPTION)) {
                addPlugin(new FieldTypeModel(solver, helper));
            }
            if (castInstances > 0) {
                addPlugin(new UnresolvedInstances(solver, castInstances, helper, typeMatcher,
                        inferenceModel, reflectiveActionModel, invokesWithLog, calls,
                        returnHold == null ? call -> {
                        } : returnHold::openCall));
            }
            // the rule needs string-constant inference (dmhTargets)
            if (dmhTargets != null) {
                addPlugin(new ConstructorHandleStops(solver, heldTargets,
                        reflectiveActionModel.heldTargetAdder(), helper, invokesWithLog, calls));
            }
        }

        if (options.getBoolean("reflection-caller-class") && callerClasses == null) {
            throw new ConfigException("reflection-caller-class needs"
                    + " reflection-inference:string-constant");
        }
        if (World.get().getOptions().getJavaVersion() >= 5 && annotationMode == null) {
            addPlugin(new AnnotationModel(solver, helper));
        }
        if (serviceLoader != null) {
            addPlugin(serviceLoader);
        }
        if (options.getBoolean(ResourceClassLists.OPTION)) {
            addPlugin(ResourceClassListModel.of(solver, helper));
        }
        if (memberFields != null) {
            solver.setReturnGate(memberFields);
            addPlugin(memberFields);
        }
        ProxyModel proxies = null;
        if (options.getBoolean(ProxyModel.OPTION)) {
            proxies = ProxyModel.of(solver, helper, options.getBoolean(ClassTests.OPTION)
                    ? new ClassTests(options.getBoolean(ClassTests.KINDS_OPTION)) : null);
            addPlugin(proxies);
        }
        if (annotationMode != null) {
            AnnotationProxyModel annotations = AnnotationProxyModel.of(solver, helper, proxies,
                    World.get().getResult(AnnotationTable.RESULT_KEY), annotationMode);
            solver.setReturnGate(annotations);
            addPlugin(annotations);
        }
        MBeanInterfaceMethods mbeanMethods = MBeanInterfaceMethods.forSolver(solver);
        if (mbeanMethods != null) {
            addPlugin(mbeanMethods);
        }
    }

    /**
     * Option {@code reflection-encapsulated-methods}
     * ({@link EncapsulatedMethods}): {@code none} (off) or
     * {@value EncapsulatedMethods#JDK_RULES}.
     */
    private static @Nullable EncapsulatedMethods encapsulatedMethods(AnalysisOptions options) {
        String mode = options.getString("reflection-encapsulated-methods");
        if (mode == null || "none".equals(mode)) {
            return null;
        }
        if (!EncapsulatedMethods.JDK_RULES.equals(mode)) {
            throw new ConfigException("reflection-encapsulated-methods: none or "
                    + EncapsulatedMethods.JDK_RULES + ", given: " + mode);
        }
        return new EncapsulatedMethods();
    }

    /**
     * Options {@code reflection-encapsulated-fields} and
     * {@code reflection-encapsulated-fields-jdk-rules}
     * ({@link EncapsulatedFields}); the second turns the check on in its mode
     * that follows {@code checkCanSetAccessible} for callers outside the JDK.
     *
     * @return the check, or {@code null} when both options are off
     */
    private static @Nullable EncapsulatedFields encapsulatedFields(AnalysisOptions options) {
        if (options.getBoolean("reflection-encapsulated-fields-jdk-rules")) {
            return new EncapsulatedFields(true);
        }
        return options.getBoolean("reflection-encapsulated-fields") ? new EncapsulatedFields() : null;
    }

    /**
     * Option {@code reflection-hidden-constructors}
     * ({@link HiddenClassConstructors}).
     *
     * @return the rule, or {@code null} when the option is off
     * @throws ConfigException if the option is on without string-constant
     *                         inference: only that inference's
     *                         {@link ReflectiveActionModel} applies the rule
     */
    private @Nullable MemberFieldModel memberFields(AnalysisOptions options, Solver solver, MetaObjHelper helper,
                                                    @Nullable UnresolvedReflection calls) {
        boolean asksUses = options.getBoolean(MemberFieldModel.USES_OPTION);
        if (!options.getBoolean(MemberFieldModel.OPTION)) {
            if (asksUses) {
                throw new ConfigException(MemberFieldModel.USES_OPTION + " needs " + MemberFieldModel.OPTION);
            }
            return null;
        }
        if (calls == null || lazyMembers != null) {
            throw new ConfigException(MemberFieldModel.OPTION + " needs"
                    + " reflection-inference:string-constant and no reflection-members-lazy");
        }
        return new MemberFieldModel(solver, helper, asksUses);
    }

    private static @Nullable HiddenClassConstructors hiddenConstructors(AnalysisOptions options) {
        if (!options.getBoolean("reflection-hidden-constructors")) {
            return null;
        }
        if (!"string-constant".equals(options.getString("reflection-inference"))) {
            throw new ConfigException("reflection-hidden-constructors needs"
                    + " reflection-inference:string-constant");
        }
        return new HiddenClassConstructors();
    }

    /**
     * Option {@code premise-relay-holders-own-new} ({@link RelayHoldersOwnNew}).
     *
     * @return the premise, or {@code null} when the option is off or the
     * premise stands down
     * @throws ConfigException if the option is on without
     *                         {@code reflection-relay-targets} or with
     *                         {@code reflection-relay-local-stops}
     */
    private static @Nullable RelayHoldersOwnNew relayHoldersOwnNew(AnalysisOptions options, Solver solver) {
        if (!options.getBoolean(RelayHoldersOwnNew.OPTION)) {
            return null;
        }
        if (!options.getBoolean("reflection-relay-targets") || options.getBoolean("reflection-relay-local-stops")) {
            throw new ConfigException(RelayHoldersOwnNew.OPTION + " needs reflection-relay-targets:true"
                    + " and no reflection-relay-local-stops");
        }
        return RelayHoldersOwnNew.of(solver.getHierarchy(), World.get().getOptions(),
                LibraryData.of(solver.getOptions()));
    }

    /**
     * Option {@code reflection-relay-urlhandler} ({@link UrlHandlerRelay},
     * premise S119-P6).
     *
     * @return the rule, or {@code null} when the option is off or the rule
     * stands down
     * @throws ConfigException if the option is on without string-constant
     *                         inference, whose Method.invoke handler holds
     *                         the targets (Solar has its own)
     */
    private static HeldTargets.@Nullable Rule urlHandlerRelay(AnalysisOptions options, Solver solver) {
        if (!options.getBoolean(UrlHandlerRelay.OPTION)) {
            return null;
        }
        if (!"string-constant".equals(options.getString("reflection-inference"))) {
            throw new ConfigException(UrlHandlerRelay.OPTION + " needs reflection-inference:string-constant");
        }
        return UrlHandlerRelay.of(solver.getHierarchy(), World.get().getOptions(),
                LibraryData.of(solver.getOptions()));
    }

    /**
     * Option {@code reflection-bounce-arguments} ({@link BounceArguments}).
     *
     * @return the reader, or {@code null} when the option is off or the
     * bodies of the bounce are others than it reads
     * @throws ConfigException if the option is on without the call-site
     *                         contexts that tell the calls apart
     */
    private static @Nullable BounceArguments bounceArguments(AnalysisOptions options, Solver solver) {
        if (!options.getBoolean(BounceArguments.OPTION)) {
            return null;
        }
        if (!options.getBoolean("method-util-site-contexts")) {
            throw new ConfigException(BounceArguments.OPTION + " needs method-util-site-contexts:true");
        }
        BounceArguments bounce = BounceArguments.of(solver.getHierarchy());
        if (bounce == null) {
            logger.info("Reflection bounce arguments: off, MethodUtil.invoke or its trampoline"
                    + " is not in the world or has another body");
        } else {
            logger.info("Reflection bounce arguments: on");
        }
        return bounce;
    }

    /**
     * Option {@code reflection-dmh-no-reflective} ({@link DmhReflectiveTargets}).
     *
     * @return the rule, or {@code null} when the option is off or the rule
     * stands down
     * @throws ConfigException if the option is on without string-constant
     *                         inference, whose Method.invoke handler would add
     *                         the dropped edges (Solar has its own)
     */
    private static @Nullable DmhReflectiveTargets dmhTargets(AnalysisOptions options, Solver solver) {
        if (!options.getBoolean("reflection-dmh-no-reflective")) {
            return null;
        }
        if (!"string-constant".equals(options.getString("reflection-inference"))) {
            throw new ConfigException("reflection-dmh-no-reflective needs"
                    + " reflection-inference:string-constant");
        }
        return DmhReflectiveTargets.of(solver.getHierarchy());
    }

    /**
     * Option {@code reflection-unresolved-cast-instances: N}
     * ({@link UnresolvedInstances}).
     *
     * @return {@code limit}: 0 when the option is off
     * @throws ConfigException if the option is negative, or on without
     *                         string-constant inference, whose unknown class
     *                         the rule reads, or in Android mode, whose
     *                         imprecise-target cut-off counts the targets
     */
    static int castInstances(int limit, @Nullable String reflection, boolean android) {
        if (limit < 0) {
            throw new ConfigException(UnresolvedInstances.OPTION + " must be at least 0, given " + limit);
        }
        if (limit > 0 && !"string-constant".equals(reflection)) {
            throw new ConfigException(UnresolvedInstances.OPTION + " needs reflection-inference:string-constant");
        }
        if (limit > 0 && android) {
            throw new ConfigException(UnresolvedInstances.OPTION + " is refused in Android mode");
        }
        return limit;
    }

    /**
     * Option {@code reflection-members-lazy: N} (px/s115-P52): -1 (default)
     * makes every member object concrete; N >= 0 makes each member-retrieving
     * call site take its receiver classes after the first N in each call
     * context into one placeholder ({@link LazyMembers}), and makes all
     * member objects of one kind share their instance fields
     * ({@link MemberFieldUnification}). It needs string-constant inference
     * with {@code reflection-members} and is refused in Android mode, whose
     * imprecise-target cut-off counts targets in their order of arrival.
     * Option {@code reflection-members-unify: true} turns the field
     * unification on with the option off too, to measure it alone.
     *
     * @param threshold   the value of the option
     * @param reflection  the value of {@code reflection-inference}
     * @param members     the value of {@code reflection-members}
     * @param androidMode whether the analysis runs in Android mode
     * @return {@code threshold}: -1 when the option is off
     * @throws ConfigException if the option is out of range or refused
     */
    static int lazyThreshold(int threshold, @Nullable String reflection,
                             boolean members, boolean androidMode) {
        if (threshold == -1) {
            return threshold;
        }
        if (threshold < -1) {
            throw new ConfigException("reflection-members-lazy must be -1 or at least 0, given "
                    + threshold);
        }
        if (!"string-constant".equals(reflection) || !members) {
            throw new ConfigException("reflection-members-lazy needs"
                    + " reflection-inference:string-constant and reflection-members:true");
        }
        if (androidMode) {
            throw new ConfigException("reflection-members-lazy is refused in Android mode");
        }
        return threshold;
    }

    @Override
    public void onNewStmt(Stmt stmt, JMethod container) {
        if (!isAndroidMode()) {
            super.onNewStmt(stmt, container);
            return;
        }

        if (stmt instanceof Invoke invoke
                && !invoke.isDynamic()
                && container.isApplication()) {
            super.onNewStmt(stmt, container);
        }
    }

    @Override
    public void onFinish() {
        super.onFinish();
        TestedClasses tested = solver.getTestedClasses();
        if (tested != null && tested.decisions() != null) {
            Decisions.add(solver.getResult(), TestedClasses.KIND, tested.decisions());
        }
        if (lazyMembers != null) {
            lazyMembers.verify();
        }
        reportImpreciseCalls();
        if (arrayMerge != null) {
            arrayMerge.storeMembers();
        }
        if (unresolved != null) {
            unresolved.report();
        }
    }

    /**
     * To be called when the analysis has finished.
     *
     * @throws ConfigException if {@code reflection-caller-class} is on and
     *                         finds nothing in the program
     */
    public void requireEffect() {
        if (callerClasses != null) {
            callerClasses.requireEffect();
        }
    }

    /**
     * Report that may be resolved imprecisely.
     */
    private void reportImpreciseCalls() {
        MultiMap<Invoke, Object> allTargets = collectAllTargets();
        Set<Invoke> invokesWithLog = logBasedModel.getInvokesWithLog();
        var impreciseCalls = allTargets.keySet()
                .stream()
                .map(invoke -> new MapEntry<>(invoke, allTargets.get(invoke)))
                .filter(e -> !invokesWithLog.contains(e.getKey()))
                .filter(e -> reachesImpreciseThreshold(e.getValue().size()))
                .toList();
        if (!impreciseCalls.isEmpty()) {
            logger.info("Imprecise reflective calls:");
            impreciseCalls.stream()
                    .sorted(Comparator.comparingInt(
                            (MapEntry<Invoke, Set<Object>> e) -> -e.getValue().size())
                            .thenComparing(MapEntry::getKey))
                    .forEach(e -> {
                        Invoke invoke = e.getKey();
                        String shortName = getShortName(invoke);
                        logger.info("[{}]{}, #targets: {}",
                                shortName, invoke, e.getValue().size());
                    });
        }
    }

    /**
     * Collects all reflective targets resolved by reflection analysis.
     */
    private MultiMap<Invoke, Object> collectAllTargets() {
        MultiMap<Invoke, Object> allTargets = Maps.newMultiMap();
        allTargets.putAll(logBasedModel.getForNameTargets());
        allTargets.putAll(inferenceModel.getForNameTargets());
        allTargets.putAll(reflectiveActionModel.getAllTargets());
        return allTargets;
    }

    static boolean isAndroidMode() {
        return World.get().getOptions().isAndroidMode();
    }

    private static boolean reachesImpreciseThreshold(int targetCount) {
        return targetCount >= (isAndroidMode()
                ? ANDROID_IMPRECISE_THRESHOLD
                : DEFAULT_IMPRECISE_THRESHOLD);
    }

    static boolean ignoreImpreciseTarget(int targetCount) {
        return ignoreImpreciseTarget && reachesImpreciseThreshold(targetCount);
    }

    /**
     * @return whether {@link #ignoreImpreciseTarget(int)} can answer
     * {@code true}; when it cannot, callers need not count the targets.
     */
    static boolean ignoresImpreciseTargets() {
        return ignoreImpreciseTarget;
    }

}
