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

package pascal.taie.analysis.pta.plugin.util;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.MergedArrayClasses;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.SignatureMatcher;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.Type;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.IntStream;

/**
 * Provides common functionalities for implementing the plugins which
 * model the APIs by analyzing their semantics.
 * The invoke handler method (annotated by {@link InvokeHandler})
 * should follow such declaration:
 * public void name(Context,Invoke,(PointsToSet,)+)
 * <p>
 * A handler never gets a class object of merged arrays
 * ({@link MergedArrayClasses}) at an argument that the API declares as a
 * class: it gets the class constants of the members, and is called again
 * for those that join later.
 *
 * @see InvokeHandler
 */
public abstract class AnalysisModelPlugin extends ModelPlugin {

    protected final Map<JMethod, Method> handlers = Maps.newMap();

    protected final Map<JMethod, int[]> relevantVarIndexes = Maps.newMap();

    protected final MultiMap<Var, Invoke> relevantVars = Maps.newMultiMap();

    /**
     * The class objects that stand for many array classes, or {@code null}
     * when there are none.
     */
    private final @Nullable MergedArrayClasses mergedClasses;

    /**
     * The calls that are told the later members of a class object.
     */
    private final Set<Listener> listeners = Sets.newSet();

    /**
     * Per API and place in its indexes, whether a class is taken there.
     */
    private final Map<JMethod, boolean[]> takesClass = Maps.newMap();

    /**
     * The whole points-to sets with the members in them.
     */
    private final Map<CSVar, WithMembers> withMembers = Maps.newMap();

    private record Listener(MergedArrayClasses.Merged merged, CSVar csVar, Invoke invoke) {
    }

    /**
     * @param objects how many objects the points-to set had
     * @param members how many members its class objects had
     */
    private record WithMembers(PointsToSet pts, int objects, int members) {
    }

    protected AnalysisModelPlugin(Solver solver) {
        super(solver);
        mergedClasses = solver.getMergedArrayClasses();
        registerHandlers();
    }

    @Override
    protected void registerHandler(InvokeHandler invokeHandler, Method handler) {
        SignatureMatcher matcher = new SignatureMatcher(hierarchy);
        for (String signature : invokeHandler.signature()) {
            matcher.getMethods(signature).forEach(api -> {
                if (handlers.containsKey(api)) {
                    throw new RuntimeException(this +
                            " registers multiple handlers for " +
                            api + " (in a Model, at most one handler" +
                            " can be registered for a method)");
                }
                handlers.put(api, validate(handler, invokeHandler));
                relevantVarIndexes.put(api, invokeHandler.argIndexes());
            });
        }
    }

    /**
     * Validates the declaration of invoke handler.
     */
    private static Method validate(Method handler, InvokeHandler invokeHandler) {
        // check handler parameter type
        int nArgs = invokeHandler.argIndexes().length;
        Class<?>[] paramTypes = handler.getParameterTypes();
        if (paramTypes.length == 2 + nArgs
                && paramTypes[0] == Context.class
                && paramTypes[1] == Invoke.class
                && IntStream.range(2, paramTypes.length)
                .allMatch(i -> paramTypes[i] == PointsToSet.class)) {
            return handler;
        }
        throw new RuntimeException("Illegal handler declaration of " + invokeHandler +
                "\nexpected: (Context,Invoke" + ",PointsToSet".repeat(nArgs) + ")" +
                "\ngiven: " + handler);
    }

    @Override
    public void onNewStmt(Stmt stmt, JMethod container) {
        if (stmt instanceof Invoke invoke && !invoke.isDynamic()) {
            JMethod target = invoke.getMethodRef().resolveNullable();
            if (target != null) {
                int[] indexes = relevantVarIndexes.get(target);
                if (indexes != null) {
                    for (int i : indexes) {
                        relevantVars.put(InvokeUtils.getVar(invoke, i), invoke);
                    }
                }
            }
        }
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        relevantVars.get(csVar.getVar()).forEach(invoke -> {
            JMethod target = invoke.getMethodRef().resolve();
            Method handler = handlers.get(target);
            if (handler != null) {
                invokeHandler(handler, target, invoke, csVar, pts);
            }
        });
    }

    private void invokeHandler(Method handler, JMethod target, Invoke invoke,
                               CSVar csVar, PointsToSet pts) {
        PointsToSet[] args = getArgs(csVar, pts, invoke, relevantVarIndexes.get(target));
        if (mergedClasses != null && !mergedClasses.all().isEmpty()) {
            putMembers(mergedClasses, args, handler, target, invoke, csVar);
        }
        Object[] invokeArgs = new Object[2 + args.length];
        invokeArgs[0] = csVar.getContext();
        invokeArgs[1] = invoke;
        System.arraycopy(args, 0, invokeArgs, 2, args.length);
        try {
            handler.invoke(this, invokeArgs);
        } catch (IllegalAccessException | InvocationTargetException e) {
            throw new AnalysisException(e);
        }
    }

    /**
     * Replaces each class object of merged arrays in the arguments that take
     * a class by the class constants of its members.
     */
    private void putMembers(MergedArrayClasses merged, PointsToSet[] args, Method handler,
                            JMethod target, Invoke invoke, CSVar csVar) {
        int[] indexes = relevantVarIndexes.get(target);
        boolean[] takes = takesClass.computeIfAbsent(target, t -> takesClass(t, indexes));
        for (int i = 0; i < args.length; i++) {
            if (!takes[i]) {
                continue;
            }
            CSVar arg = csManager.getCSVar(csVar.getContext(), InvokeUtils.getVar(invoke, indexes[i]));
            List<MergedArrayClasses.Merged> held = heldIn(args[i], merged);
            if (held.isEmpty()) {
                continue;
            }
            for (MergedArrayClasses.Merged one : held) {
                if (listeners.add(new Listener(one, arg, invoke))) {
                    one.listen(joined -> invokeHandler(handler, target, invoke, arg, classesOf(joined)));
                }
            }
            args[i] = arg.equals(csVar) ? withMembers(args[i], held)
                    : wholeWithMembers(arg, args[i], held);
        }
    }

    private boolean[] takesClass(JMethod target, int[] indexes) {
        Type classType = typeSystem.getClassType(ClassNames.CLASS);
        boolean[] takes = new boolean[indexes.length];
        for (int i = 0; i < indexes.length; i++) {
            Type declared = switch (indexes[i]) {
                case InvokeUtils.BASE -> target.getDeclaringClass().getType();
                case InvokeUtils.RESULT -> target.getReturnType();
                default -> target.getParamType(indexes[i]);
            };
            // an argument of type Object is an object like any other there
            takes[i] = !declared.equals(typeSystem.objectType()) && typeSystem.isSubtype(declared, classType);
        }
        return takes;
    }

    private List<MergedArrayClasses.Merged> heldIn(PointsToSet pts, MergedArrayClasses merged) {
        return merged.all().stream()
                .filter(one -> pts.contains(csManager.getCSObj(emptyContext, one.obj())))
                .toList();
    }

    private PointsToSet withMembers(PointsToSet pts, List<MergedArrayClasses.Merged> held) {
        PointsToSet all = solver.makePointsToSet();
        for (CSObj obj : pts) {
            if (!MergedArrayClasses.isMerged(obj.getObject())) {
                all.addObject(obj);
            }
        }
        held.forEach(one -> all.addAll(classesOf(one.members())));
        return all;
    }

    /**
     * As {@link #withMembers}, kept until the variable or its class objects
     * hold more: a call with several arguments asks for it often.
     */
    private PointsToSet wholeWithMembers(CSVar csVar, PointsToSet pts, List<MergedArrayClasses.Merged> held) {
        int members = held.stream().mapToInt(one -> one.members().size()).sum();
        WithMembers known = withMembers.get(csVar);
        if (known == null || known.objects() != pts.size() || known.members() != members) {
            known = new WithMembers(withMembers(pts, held), pts.size(), members);
            withMembers.put(csVar, known);
        }
        return known.pts();
    }

    private PointsToSet classesOf(Collection<ArrayType> types) {
        PointsToSet classes = solver.makePointsToSet();
        types.forEach(type -> classes.addObject(csManager.getCSObj(emptyContext,
                heapModel.getConstantObj(ClassLiteral.get(type)))));
        return classes;
    }

    /**
     * For invocation r = v.foo(a0, a1, ..., an);
     * when points-to set of v or any ai (0 &le; i &le; n) changes,
     * this convenient method returns points-to sets relevant arguments.
     * For case v/ai == csVar.getVar(), this method returns pts,
     * otherwise, it just returns current points-to set of v/ai.
     *
     * @param csVar   may be v or any ai.
     * @param pts     changed part of csVar
     * @param invoke  the call site which contain csVar
     * @param indexes indexes of the relevant arguments
     */
    private PointsToSet[] getArgs(
            CSVar csVar, PointsToSet pts, Invoke invoke, int[] indexes) {
        PointsToSet[] args = new PointsToSet[indexes.length];
        for (int i = 0; i < args.length; ++i) {
            int index = indexes[i];
            Var arg = InvokeUtils.getVar(invoke, index);
            if (arg.equals(csVar.getVar())) {
                args[i] = pts;
            } else {
                CSVar csArg = csManager.getCSVar(csVar.getContext(), arg);
                args[i] = solver.getPointsToSetOf(csArg);
            }
        }
        return args;
    }
}
