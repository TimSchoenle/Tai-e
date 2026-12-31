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
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ClassType;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;
import java.util.stream.Stream;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * Option {@code reflection-unresolved-cast-instances: N} (0 is off): the
 * objects that a {@code newInstance} call makes of a class that the analysis
 * does not know, e.g. one whose name is built at run time:
 * <pre>
 *   k = Class.forName(name + suffix).getDeclaredConstructor();  // or no k:
 *   o = k.newInstance();                                        // Class.newInstance
 *   t = (T) o;                                                  // the only use of o
 * </pre>
 * The call makes an object of every concrete subtype of {@code T} of the
 * world, through each constructor that the lookup may return and the
 * arguments match; the constructor is called, so the class is initialized.
 * The rule only adds facts. A call with more than N constructors runs all of
 * them, too; a warning names it.
 * <p>
 * The object goes on only through the cast, which throws for any object that
 * is no {@code T}: whatever the unknown class is, the code after the cast
 * sees a subtype of {@code T}. The rule does not give the run of a
 * constructor of a class that is no {@code T} (the cast fails after it), nor
 * a subtype of {@code T} outside the world or made by {@code Proxy}. So every call on the unknown
 * class stays reported ({@link UnresolvedReflection}), with the rule or not.
 * <p>
 * The Constructor must come from the lookup in the same method, in a
 * variable with no other definition. A call with another use of the
 * object, with casts to several types or with no constructor gets nothing and
 * is reported; of a call whose Constructor comes from
 * another method, through a second variable or from a variable with several
 * definitions, only the lookup is reported.
 * <p>
 * The rules that drop or hold back a target of a reflective call
 * ({@link ReflectiveActionModel}) hold for these targets too. A constructor
 * that must be made accessible first ({@link EncapsulatedMethods}) is opened
 * by the {@code setAccessible} and {@code trySetAccessible} calls on the
 * variable of the lookup, in a class of the JDK, or when the same constructor
 * is opened anywhere else. The analysis does not see an opening of the unknown
 * Constructor object in another method, so a call is reported when, at the
 * end, a constructor of it still waits, at this or another call.
 */
public class UnresolvedInstances extends AnalysisModelPlugin {

    static final String OPTION = "reflection-unresolved-cast-instances";

    private static final Logger logger = LoggerFactory.getLogger(UnresolvedInstances.class);

    private static final String CONSTRUCTOR_NEW_INSTANCE =
            "<java.lang.reflect.Constructor: java.lang.Object newInstance(java.lang.Object[])>";

    private static final Set<String> OPENERS = Set.of("setAccessible", "trySetAccessible");

    private final int limit;

    private final MetaObjHelper helper;

    private final TypeMatcher typeMatcher;

    private final InferenceModel inferenceModel;

    private final ReflectiveActionModel actions;

    private final Set<Invoke> invokesWithLog;

    private final UnresolvedReflection unresolved;

    /**
     * Told each call that makes objects of an unknown class.
     */
    private final Consumer<Invoke> openCalls;

    /**
     * The calls that make the objects, per call that the unknown class
     * reaches ({@code Class.newInstance} itself, or a constructor lookup).
     */
    private final Map<Invoke, List<Instantiation>> instantiations = Maps.newMap();

    /**
     * The contexts in which a call was handled.
     */
    private final Map<Invoke, Set<Context>> handled = Maps.newMap();

    /**
     * @param limit a call that runs more constructors by this rule is named in a warning
     */
    UnresolvedInstances(Solver solver, int limit, MetaObjHelper helper, TypeMatcher typeMatcher,
                        InferenceModel inferenceModel, ReflectiveActionModel actions,
                        Set<Invoke> invokesWithLog, UnresolvedReflection unresolved,
                        Consumer<Invoke> openCalls) {
        super(solver);
        this.limit = limit;
        this.helper = helper;
        this.typeMatcher = typeMatcher;
        this.inferenceModel = inferenceModel;
        this.actions = actions;
        this.invokesWithLog = invokesWithLog;
        this.unresolved = unresolved;
        this.openCalls = openCalls;
    }

    /**
     * A {@code newInstance} call and the constructors it runs; none when the
     * rule does not cover the call.
     */
    private record Instantiation(Invoke call, List<JMethod> constructors) {
    }

    @InvokeHandler(signature = "<java.lang.Class: java.lang.Object newInstance()>", argIndexes = {BASE})
    public void classNewInstance(Context context, Invoke invoke, PointsToSet classes) {
        if (isNewUnknown(context, invoke, classes)) {
            openCalls.accept(invoke);
            for (Instantiation made : instantiations.computeIfAbsent(invoke, this::ofClass)) {
                PointsToSet known = solver.makePointsToSet();
                made.constructors().forEach(constructor ->
                        known.addObject(metaObj(constructor.getDeclaringClass())));
                if (!known.isEmpty()) {
                    actions.classNewInstance(context, invoke, known);
                }
            }
        }
    }

    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.reflect.Constructor getConstructor(java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Constructor getDeclaredConstructor(java.lang.Class[])>"},
            argIndexes = {BASE})
    public void classGetConstructor(Context context, Invoke invoke, PointsToSet classes) {
        if (isNewUnknown(context, invoke, classes)) {
            for (Instantiation made : instantiations.computeIfAbsent(invoke, this::ofLookup)) {
                openCalls.accept(made.call());
                if (made.constructors().isEmpty()) {
                    unresolved.add(made.call());
                    continue;
                }
                PointsToSet known = solver.makePointsToSet();
                made.constructors().forEach(constructor -> known.addObject(metaObj(constructor)));
                openers(invoke).forEach(opener -> actions.setAccessible(context, opener, known));
                actions.constructorNewInstance(context, made.call(), known);
            }
        }
    }

    private CSObj metaObj(Object classOrMember) {
        return csManager.getCSObj(emptyContext, helper.getMetaObj(classOrMember));
    }

    /**
     * Reports the calls with a constructor that still waits, at any call, to
     * be made accessible.
     */
    @Override
    public void onFinish() {
        instantiations.values().forEach(calls -> calls.forEach(made -> {
            if (made.constructors().stream().anyMatch(constructor ->
                    actions.waitsForOpening(constructor))) {
                unresolved.add(made.call());
            }
        }));
    }

    /**
     * @return whether the unknown class reaches {@code invoke} in
     * {@code context} for the first time; never for a call that the log
     * resolves
     */
    private boolean isNewUnknown(Context context, Invoke invoke, PointsToSet classes) {
        if (invokesWithLog.contains(invoke)) {
            return false;
        }
        for (CSObj clazz : classes) {
            if (helper.isUnknownClass(clazz)) {
                return handled.computeIfAbsent(invoke, i -> Sets.newHybridSet()).add(context);
            }
        }
        return false;
    }

    private List<Instantiation> ofClass(Invoke newInstance) {
        JClass bound = castBound(newInstance);
        return List.of(new Instantiation(newInstance, bound == null ? List.of()
                : logged(newInstance, bound, subtypes(bound)
                .map(subtype -> subtype.getDeclaredMethod(Subsignature.getNoArgInit()))
                .filter(constructor -> constructor != null && !typeMatcher.isUnmatched(newInstance, constructor))
                .toList())));
    }

    private List<Instantiation> ofLookup(Invoke lookup) {
        List<Instantiation> made = new ArrayList<>();
        IR ir = lookup.getContainer().getIR();
        for (Stmt stmt : ir) {
            if (stmt instanceof Invoke call && !call.isDynamic() && !invokesWithLog.contains(call)
                    && call.getMethodRef().toString().equals(CONSTRUCTOR_NEW_INSTANCE)
                    && call.getInvokeExp() instanceof InvokeInstanceExp exp
                    && EmptyArrays.soleDefinition(ir, exp.getBase()) == lookup) {
                JClass bound = castBound(call);
                made.add(new Instantiation(call, bound == null ? List.of()
                        : logged(call, bound, subtypes(bound)
                        .flatMap(subtype -> InferenceModel.constructors(lookup, subtype))
                        .filter(constructor -> inferenceModel.mayReturn(lookup, constructor)
                                && !typeMatcher.isUnmatched(call, constructor))
                        .toList())));
            }
        }
        return made;
    }

    /**
     * @return the calls of {@code setAccessible} and {@code trySetAccessible}
     * on the variable that {@code lookup} defines
     */
    private static List<Invoke> openers(Invoke lookup) {
        List<Invoke> openers = new ArrayList<>();
        for (Stmt stmt : lookup.getContainer().getIR()) {
            if (stmt instanceof Invoke call && !call.isDynamic()
                    && OPENERS.contains(call.getMethodRef().getName())
                    && call.getInvokeExp() instanceof InvokeInstanceExp exp
                    && exp.getBase().equals(lookup.getResult())) {
                openers.add(call);
            }
        }
        return openers;
    }

    /**
     * @return the subtypes of {@code bound} in a fixed order; the type matcher
     * refuses the constructors of the abstract ones. Without the classes made
     * by Proxy ({@link ProxyClasses#isMade})
     */
    private Stream<JClass> subtypes(JClass bound) {
        return hierarchy.getAllSubclassesOf(bound).stream()
                .filter(subtype -> !ProxyClasses.isMade(subtype))
                .sorted(Comparator.comparing(JClass::getName));
    }

    private List<JMethod> logged(Invoke call, JClass bound, List<JMethod> constructors) {
        logger.info("{}: {} constructors of subtypes of {} run at {}", OPTION, constructors.size(), bound, call);
        if (constructors.size() > limit) {
            logger.warn("{}: a wide call, over {} constructors: {}", OPTION, limit, call);
        }
        return constructors;
    }

    /**
     * @return the class {@code T} when each use of the object that
     * {@code call} gives is a cast to {@code T} and there is one; else, or
     * when the world has no class {@code T}, {@code null}
     */
    private static @Nullable JClass castBound(Invoke call) {
        Var result = call.getResult();
        if (result == null) {
            return null;
        }
        ClassType bound = null;
        for (Stmt stmt : call.getContainer().getIR()) {
            if (stmt.getUses().contains(result)) {
                if (stmt instanceof Cast cast
                        && cast.getRValue().getCastType() instanceof ClassType type
                        && (bound == null || bound.equals(type))) {
                    bound = type;
                } else {
                    return null;
                }
            }
        }
        return bound == null ? null : bound.getJClass();
    }
}
