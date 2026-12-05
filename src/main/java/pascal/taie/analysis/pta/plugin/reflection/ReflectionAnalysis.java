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
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.CompositePlugin;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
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

    private LogBasedModel logBasedModel;

    private InferenceModel inferenceModel;

    private ReflectiveActionModel reflectiveActionModel;

    /**
     * The calls on unknown classes, or {@code null} without string-constant
     * inference.
     */
    private @Nullable UnresolvedReflection unresolved;

    /**
     * The lazy members (option {@code reflection-members-lazy}), or
     * {@code null} when every member object is concrete.
     */
    private @Nullable LazyMembers lazyMembers;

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
        MetaObjHelper helper = new MetaObjHelper(solver);
        AnalysisOptions options = solver.getOptions();
        EmptyArrays emptyArrays = options.getBoolean("reflection-empty-arrays")
                ? new EmptyArrays() : null;
        TypeMatcher typeMatcher = new TypeMatcher(solver.getTypeSystem(),
                options.getBoolean("reflection-box-arguments"), emptyArrays,
                options.getBoolean("reflection-tested-constructors")
                        ? new TestedConstructors() : null);
        String logPath = solver.getOptions().getString("reflection-log");
        logBasedModel = new LogBasedModel(solver, helper, logPath);
        Set<Invoke> invokesWithLog = logBasedModel.getInvokesWithLog();
        String reflection = solver.getOptions().getString("reflection-inference");
        int lazyThreshold = lazyThreshold(siteMocksThreshold(
                        solver.getOptions().getBoolean("reflection-site-mocks"),
                        solver.getOptions().getInt("reflection-members-lazy")),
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
        boolean recordConstructors = options.getBoolean("reflection-record-constructors");
        if (recordConstructors && (!"string-constant".equals(reflection) || lazyMembers != null)) {
            // the lazy members of a lookup would bypass the rule
            throw new ConfigException("reflection-record-constructors needs"
                    + " reflection-inference:string-constant and no reflection-members-lazy");
        }
        if ("string-constant".equals(reflection)) {
            inferenceModel = new StringBasedModel(solver, helper, invokesWithLog, lazyMembers,
                    exactParameters, memberFilter,
                    recordConstructors ? RecordConstructors.of(solver) : null);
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
        boolean trampolineBounce = options.getBoolean("reflection-trampoline-bounce");
        if (trampolineBounce && !"string-constant".equals(reflection)) {
            // Solar's own Method.invoke handler would add the dropped edges
            throw new ConfigException("reflection-trampoline-bounce needs"
                    + " reflection-inference:string-constant");
        }
        boolean encapsulatedFields = options.getBoolean("reflection-encapsulated-fields");
        reflectiveActionModel = new ReflectiveActionModel(solver, helper,
                typeMatcher, invokesWithLog,
                callerArguments ? new CallerArguments(solver, typeMatcher) : null,
                rules.isEmpty() ? null : new HeldTargets(rules, relayLocalStops),
                trampolineBounce ? TrampolineBounce.of(solver.getHierarchy()) : null,
                memberFilter,
                encapsulatedFields ? new EncapsulatedFields() : null);

        if (isAndroidMode()) {
            ignoreImpreciseTarget = true;
        }

        addPlugin(logBasedModel,
                inferenceModel,
                reflectiveActionModel,
                new OthersModel(solver, helper));
        if ("string-constant".equals(reflection)) {
            unresolved = new UnresolvedReflection(solver);
            addPlugin(new ClassObjModel(solver, helper, invokesWithLog, unresolved));
            addPlugin(new ReflectArrayModel(solver, unresolved));
            addPlugin(new RecordComponentModel(solver, helper, unresolved));
        }

        if (World.get().getOptions().getJavaVersion() >= 5) {
            addPlugin(new AnnotationModel(solver, helper));
        }
    }

    /**
     * Option {@code reflection-site-mocks} (B1-P, px/s118) is an alias of
     * {@code reflection-members-lazy: 0}: one member placeholder per member
     * retrieving call site and call context. It leaves the option
     * {@code reflection-members-lazy} as given, so that
     * {@code pfg-cycle-collapse}, which refuses a threshold above 0, takes it.
     *
     * @param siteMocks the value of {@code reflection-site-mocks}
     * @param lazy      the value of {@code reflection-members-lazy}
     * @return the threshold of the lazy members: 0 with site mocks, else
     * {@code lazy}
     * @throws ConfigException if site mocks meet a threshold other than -1
     *                         (off) or 0 (one meaning per run)
     */
    static int siteMocksThreshold(boolean siteMocks, int lazy) {
        if (!siteMocks) {
            return lazy;
        }
        if (lazy != -1 && lazy != 0) {
            throw new ConfigException("reflection-site-mocks is reflection-members-lazy: 0;"
                    + " refused with reflection-members-lazy " + lazy);
        }
        return 0;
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
     * @param threshold   the value of the option, as
     *                    {@link #siteMocksThreshold} gives it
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
        if (lazyMembers != null) {
            lazyMembers.verify();
        }
        reportImpreciseCalls();
        if (unresolved != null) {
            unresolved.report();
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
