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
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Reflections;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;

import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

/**
 * Base class for reflection inference.
 * This class provides methods to handle class- and member-retrieving APIs for
 * the cases where the both the name and the receiver class object are known.
 * TODO: take ClassLoader.loadClass(...) into account.
 */
abstract class InferenceModel extends AnalysisModelPlugin {

    private static final Logger logger = LoggerFactory.getLogger(InferenceModel.class);

    static final String FOR_NAME_OF_MODULE =
            "<java.lang.Class: java.lang.Class forName(java.lang.Module,java.lang.String)>";

    /**
     * The default of {@link #firstReportedCount}.
     */
    static final int DEFAULT_FIRST_REPORTED_COUNT = 10;

    protected final MetaObjHelper helper;

    protected final Set<Invoke> invokesWithLog;

    private final MultiMap<Invoke, JClass> forNameTargets = Maps.newMultiMap();

    /**
     * {@code Class.forName(Module, String)}, or {@code null} when the JDK
     * does not have it.
     */
    private final @Nullable JMethod forNameOfModule;

    /**
     * The classes found at each {@code Class.forName(Module, String)} call
     * site, with or without a result, for the log only.
     */
    private final MultiMap<Invoke, JClass> forNameOfModuleTargets = Maps.newMultiMap();

    /**
     * The first number of targets at which {@link #reportCount} logs a site
     * (system property {@code px.forname.report}); not positive: no line.
     */
    private final int firstReportedCount =
            Integer.getInteger("px.forname.report", DEFAULT_FIRST_REPORTED_COUNT);

    private final MethodLookupMemo methodIndex = new MethodLookupMemo();

    /**
     * The meta object of every method a getMethod or getDeclaredMethod call returned,
     * created by its first {@link MetaObjHelper#getMetaObj} call (which always
     * answers the same object), so later calls neither allocate nor hash a new
     * mock object; bounded by the methods returned.
     */
    private final Map<JMethod, Obj> methodObjs = Maps.newMap();

    InferenceModel(Solver solver, MetaObjHelper helper, Set<Invoke> invokesWithLog) {
        super(solver);
        this.helper = helper;
        this.invokesWithLog = invokesWithLog;
        forNameOfModule = hierarchy.getMethod(FOR_NAME_OF_MODULE);
    }

    private boolean isForNameOfModule(Invoke invoke) {
        return forNameOfModule != null
                && invoke.getMethodRef().resolveNullable() == forNameOfModule;
    }

    static InferenceModel getDummy(Solver solver) {
        return new InferenceModel(solver, null, null) {};
    }

    protected void classForNameKnown(
            Context context, Invoke forName, @Nullable String className) {
        if (ReflectionAnalysis.ignoreImpreciseTarget(
                forNameTargets.get(forName).size())) {
            return;
        }
        if (className != null) {
            JClass clazz = hierarchy.getClass(className);
            if (clazz != null
                    && (!ReflectionAnalysis.isAndroidMode()
                    || clazz.isApplication())) {
                solver.initializeClass(clazz);
                Var result = forName.getResult();
                if (result != null) {
                    Obj classObj = helper.getMetaObj(clazz);
                    solver.addVarPointsTo(context, result, classObj);
                    forNameTargets.put(forName, clazz);
                }
                if (isForNameOfModule(forName) && forNameOfModuleTargets.put(forName, clazz)) {
                    reportCount(forName, forNameOfModuleTargets.get(forName).size());
                }
            }
        }
    }

    MultiMap<Invoke, JClass> getForNameTargets() {
        return forNameTargets;
    }

    /**
     * Logs the number of classes found at each {@code Class.forName(Module,
     * String)} call site, the largest number first.
     */
    @Override
    public void onFinish() {
        List<Invoke> sites = forNameOfModuleTargets.keySet().stream()
                .sorted(Comparator
                        .comparingInt((Invoke site) -> -forNameOfModuleTargets.get(site).size())
                        .thenComparing(Comparator.naturalOrder()))
                .toList();
        if (!sites.isEmpty()) {
            logger.info("Class.forName(Module,String) call sites:");
            sites.forEach(site -> logger.info("[Class.forName(Module,String)]{}, #targets: {}",
                    site, forNameOfModuleTargets.get(site).size()));
        }
    }

    /**
     * Logs a {@code Class.forName(Module, String)} call site when its number
     * of targets reaches a count of {@link #isReportedCount}, so that a run
     * stopped before {@link #onFinish} shows it too.
     */
    private void reportCount(Invoke site, int count) {
        if (isReportedCount(count, firstReportedCount)) {
            logger.info("[Class.forName(Module,String) reached]{}, #targets: {}", site, count);
        }
    }

    /**
     * @return whether {@code count} is {@code first} times 1, 5, 10, 50, ...;
     * with {@code first} 1 also every count below 10; never when
     * {@code first} is not positive
     */
    static boolean isReportedCount(int count, int first) {
        if (first <= 0 || count % first != 0) {
            return false;
        }
        if (first == 1 && count < 10) {
            return true;
        }
        int factor = count / first;
        while (factor >= 10 && factor % 10 == 0) {
            factor /= 10;
        }
        return factor == 1 || factor == 5;
    }

    protected void classGetConstructorKnown(
            Context context, Invoke invoke, @Nullable JClass clazz) {
        if (clazz != null) {
            Var result = invoke.getResult();
            if (result != null) {
                constructors(invoke, clazz)
                        .filter(constructor -> mayReturn(invoke, constructor))
                        .map(helper::getMetaObj)
                        .forEach(ctorObj -> solver.addVarPointsTo(context, result, ctorObj));
            }
        }
    }

    /**
     * @return whether the getMethod, getDeclaredMethod, getConstructor or
     * getDeclaredConstructor call {@code invoke} may return {@code member},
     * going by the parameter types it asks for
     */
    protected boolean mayReturn(Invoke invoke, JMethod member) {
        return true;
    }

    /**
     * @return the constructors of {@code clazz} that the getConstructor or
     * getDeclaredConstructor call {@code invoke} may return
     */
    static Stream<JMethod> constructors(Invoke invoke, JClass clazz) {
        return switch (invoke.getMethodRef().getName()) {
            case "getConstructor" -> Reflections.getConstructors(clazz);
            case "getDeclaredConstructor" -> Reflections.getDeclaredConstructors(clazz);
            default -> throw new AnalysisException(
                    "Expected [getConstructor, getDeclaredConstructor], given " +
                            invoke.getMethodRef());
        };
    }

    protected void classGetMethodKnown(Context context, Invoke invoke,
                                       @Nullable JClass clazz, @Nullable String name) {
        if (clazz != null && name != null) {
            Var result = invoke.getResult();
            if (result != null) {
                for (JMethod method : methodIndex.get(isDeclaredMethod(invoke), clazz, name)) {
                    if (mayReturn(invoke, method)) {
                        solver.addVarPointsTo(context, result,
                                methodObjs.computeIfAbsent(method, helper::getMetaObj));
                    }
                }
            }
        }
    }

    /**
     * @return whether {@code invoke} is a getDeclaredMethod (not a getMethod) call
     */
    private static boolean isDeclaredMethod(Invoke invoke) {
        return switch (invoke.getMethodRef().getName()) {
            case "getMethod" -> false;
            case "getDeclaredMethod" -> true;
            default -> throw new AnalysisException(
                    "Expected [getMethod, getDeclaredMethod], given " +
                            invoke.getMethodRef());
        };
    }

    /**
     * @return the methods of {@code clazz} named {@code name} that the
     * getMethod or getDeclaredMethod call {@code invoke} may return
     */
    static Stream<JMethod> methods(Invoke invoke, JClass clazz, String name) {
        return methods(isDeclaredMethod(invoke), clazz, name);
    }

    /**
     * @param declared {@code true} for getDeclaredMethod, {@code false} for getMethod
     * @return the methods of {@code clazz} named {@code name} that the call may return
     */
    static Stream<JMethod> methods(boolean declared, JClass clazz, String name) {
        return declared
                ? Reflections.getDeclaredMethods(clazz, name)
                : Reflections.getMethods(clazz, name);
    }
}
