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
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.ConstantObj;
import pascal.taie.analysis.pta.core.heap.MergedObj;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.ReturnGate;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

/**
 * Option {@code reflection-getters-model-return} (s119 fx42, coordinator
 * ruling S119-C1): at a call of {@code Class.getMethods},
 * {@code getDeclaredMethods}, {@code getFields}, {@code getDeclaredFields},
 * {@code getConstructors} or {@code getDeclaredConstructors} whose receivers
 * reflection inference models completely, the call's result is the member
 * array of {@link StringBasedModel#classGetMembers} alone: the call edge
 * stays, the JDK body is analysed and gets the arguments as before, but its
 * return is not connected to the result ({@link ReturnGate}). The body runs
 * under one context for all receivers, so its return holds the members of
 * every class any call asks for; the model gives each call only those of
 * its receivers.
 * <p>
 * Soundness (JDK 25 {@code java.lang.Class}): {@code getMethods()} is
 * {@code copyMethods(privateGetPublicMethods())}; {@code getDeclaredMethods()}
 * is {@code copyMethods(privateGetDeclaredMethods(false))};
 * {@code getFields()} is {@code copyFields(privateGetPublicFields())};
 * {@code getDeclaredFields()} is {@code copyFields(privateGetDeclaredFields(false))};
 * {@code getConstructors()} and {@code getDeclaredConstructors()} are
 * {@code copyConstructors(privateGetDeclaredConstructors(true|false))}. The
 * copy helpers return a new array whose elements are
 * {@code ReflectionFactory} copies of the argument's elements. The
 * {@code privateGetDeclared*} methods take the receiver's own declared
 * members from its native {@code getDeclared*0} (filtered by
 * {@code Reflection.filterFields} / {@code filterMethods}), and
 * {@code privateGetPublicMethods} / {@code privateGetPublicFields} add those
 * of {@code getSuperclass()} and {@code getInterfaces(false)}, recursively.
 * So a call returns only copies of members of the receiver and, for
 * {@code getMethods} and {@code getFields}, of its supertypes; the model's
 * member objects stand for every copy of their member, and its member sets
 * ({@link pascal.taie.language.classes.Reflections}, the fields of
 * {@link StringBasedModel}) are supersets of those. Receiver kinds:
 * <ul>
 * <li>the constant of a class of the world (not phantom): its members; for
 * {@code getMethods}/{@code getFields} only when every supertype is in the
 * world and not phantom, else the body's return stays;</li>
 * <li>the constant of an array class: the model takes {@code Object}'s
 * members, and the javadoc of these methods gives an array class only the
 * public methods it inherits from {@code Object}, and no field or
 * constructor;</li>
 * <li>interfaces, records and enums are classes of the world: their members
 * are in their class files like any other's;</li>
 * <li>a hidden class, a proxy class or a lambda class has no constant of its
 * own; the only class constant that can stand for one is the one
 * {@code Object.getClass} gives by the static type of its receiver
 * ({@link OthersModel#getClass}). A class whose constant that model gave for
 * an object that may be of another class ({@link #mayBeOtherClass}: any
 * object but one of a {@code new} or a constant of a final class) is
 * {@link #taint tainted}: its constant keeps the body's return, also where
 * it was taken before. Option {@value #EXACT_OPTION} tells more objects that
 * are of exactly their type ({@link #isExact});</li>
 * <li>a primitive type or void (no class), the unknown class, a class object
 * that a native model makes, and every other object keep the body's return,
 * as does a call whose member lookups a reflection log answers.</li>
 * </ul>
 * A call whose receiver at the gson guards of option
 * {@code gson-reflect-guards} gives no member (that call never runs on the
 * class) has nothing to return for it. One receiver that keeps the body's
 * return releases the call site in its context for good
 * ({@link Solver#releaseReturns}).
 */
final class GetterReturnHold implements ReturnGate {

    private static final Logger logger = LoggerFactory.getLogger(GetterReturnHold.class);

    static final String OPTION = "reflection-getters-model-return";

    /**
     * Option {@value}: the hold covers {@code getDeclaredMethod} too
     * ({@link #NAMED_GETTER}). JDK 25 source: {@code getDeclaredMethod(name,
     * parameterTypes)} returns {@code getReflectionFactory().copyMethod(m)}
     * of {@code m = searchMethods(privateGetDeclaredMethods(false), name,
     * parameterTypes)}, a declared method of the receiver of that name (or
     * throws), so a copy of a member of the receiver as for
     * {@code getDeclaredMethods}. The model answers a name only when it is a
     * string constant: a call that takes a name object of another kind
     * releases ({@link #takeNames}).
     */
    static final String NAMED_OPTION = "reflection-getters-model-return-named";

    /**
     * Option {@value}: an object that a reflective {@code newInstance} call
     * made of a known class, and a merged object of {@code new} objects of one
     * type, taint no class ({@link #isExact}).
     */
    static final String EXACT_OPTION = "reflection-getters-exact-objects";

    /** The subsignature of the getter of {@link #NAMED_OPTION}. */
    private static final String NAMED_GETTER =
            "java.lang.reflect.Method getDeclaredMethod(java.lang.String,java.lang.Class[])";

    /**
     * The subsignatures of the getters whose returns the option holds.
     */
    private static final List<String> GETTERS = List.of(
            "java.lang.reflect.Method[] getMethods()",
            "java.lang.reflect.Method[] getDeclaredMethods()",
            "java.lang.reflect.Field[] getFields()",
            "java.lang.reflect.Field[] getDeclaredFields()",
            "java.lang.reflect.Constructor[] getConstructors()",
            "java.lang.reflect.Constructor[] getDeclaredConstructors()");

    private final Solver solver;

    /**
     * The getters, resolved in the world.
     */
    private final JMethod[] getters;

    /**
     * The calls answered by a reflection log, whose model does not run.
     */
    private final Set<Invoke> invokesWithLog;

    /**
     * The call sites (per context) whose returns are connected.
     */
    private final Set<CSCallSite> released = Sets.newSet();

    /**
     * The classes whose constant may stand for another class.
     */
    private final Set<JClass> tainted = Sets.newSet();

    /**
     * The held call sites that took each class constant, to release them
     * when the class is tainted later.
     */
    private final MultiMap<JClass, CSCallSite> takers = Maps.newMultiMap();

    /**
     * Whether each class and all its supertypes are in the world and not
     * phantom, computed once per class.
     */
    private final Map<JClass, Boolean> closedSupertypes = Maps.newMap();

    /**
     * Whether option {@link #EXACT_OPTION} is on.
     */
    private final boolean exactObjects;

    /**
     * The {@code newInstance} calls that an unknown class reaches: what they
     * make may be of a class that the world does not have.
     */
    private final Set<Invoke> openCalls = Sets.newSet();

    /**
     * The classes that are not tainted because {@link #EXACT_OPTION} takes
     * an object of the call for exact, to taint them when the call turns out
     * to be one of {@link #openCalls}.
     */
    private final MultiMap<Invoke, JClass> takenForExact = Maps.newMultiMap();

    private GetterReturnHold(Solver solver, JMethod[] getters, Set<Invoke> invokesWithLog) {
        this.solver = solver;
        this.exactObjects = solver.getOptions().getBoolean(EXACT_OPTION);
        this.getters = getters;
        this.invokesWithLog = invokesWithLog;
    }

    /**
     * Reads option {@link #OPTION} and installs the hold into the solver.
     *
     * @return the hold, or {@code null} when the option is off
     * @throws ConfigException if the option is on without string-constant
     *                         inference and {@code reflection-members}, or
     *                         with lazy members
     */
    static @Nullable GetterReturnHold of(Solver solver, Set<Invoke> invokesWithLog,
                                         boolean lazyMembers) {
        AnalysisOptions options = solver.getOptions();
        if (!options.getBoolean(OPTION)) {
            if (options.getBoolean(EXACT_OPTION)) {
                throw new ConfigException(EXACT_OPTION + " needs " + OPTION);
            }
            return null;
        }
        if (!"string-constant".equals(options.getString("reflection-inference"))
                || !options.getBoolean("reflection-members") || lazyMembers) {
            throw new ConfigException(OPTION + " needs reflection-inference:string-constant,"
                    + " reflection-members:true and no reflection-members-lazy");
        }
        JClass clazz = Objects.requireNonNull(solver.getHierarchy().getJREClass(ClassNames.CLASS),
                "no java.lang.Class");
        List<JMethod> found = new ArrayList<>();
        for (String subsignature : subsignatures(options.getBoolean(NAMED_OPTION))) {
            JMethod getter = clazz.getDeclaredMethod(Subsignature.get(subsignature));
            if (getter != null) {
                found.add(getter);
            }
        }
        GetterReturnHold hold = new GetterReturnHold(solver, found.toArray(new JMethod[0]), invokesWithLog);
        solver.setReturnGate(hold);
        logger.info("{}: on for {} getters of java.lang.Class", OPTION, found.size());
        return hold;
    }

    /**
     * @param named whether option {@link #NAMED_OPTION} is on
     * @return the subsignatures of the getters of {@code java.lang.Class}
     * whose returns the hold covers
     */
    static List<String> subsignatures(boolean named) {
        List<String> getters = new ArrayList<>(GETTERS);
        if (named) {
            getters.add(NAMED_GETTER);
        }
        return getters;
    }

    @Override
    public boolean holds(CSCallSite site, JMethod callee) {
        return isGetter(callee) && covers(site.getCallSite()) && !released.contains(site);
    }

    @Override
    public boolean covers(Invoke invoke) {
        if (invoke.getResult() == null || invoke.isDynamic() || invokesWithLog.contains(invoke)) {
            return false;
        }
        JMethod target = invoke.getMethodRef().resolveNullable();
        return target != null && isGetter(target);
    }

    private boolean isGetter(JMethod method) {
        for (JMethod getter : getters) {
            if (getter == method) {
                return true;
            }
        }
        return false;
    }

    /**
     * Takes receiver {@code classObj} of the getter call {@code site}, which
     * the model answered with the members of {@code answered} (null: no
     * members, or a receiver the model does not answer). A receiver whose
     * members the model gives completely keeps the hold; any other releases
     * the call site.
     *
     * @param guarded whether a gson guard lets the call give no member of
     *                {@code answered}: the call never runs on that class
     */
    void take(CSCallSite site, CSObj classObj, @Nullable JClass answered, boolean guarded) {
        if (released.contains(site)) {
            return;
        }
        Type type = CSObjs.toType(classObj);
        if (type instanceof ArrayType && answered != null) {
            // an array class has Object's public methods, nothing else
            return;
        }
        if (type instanceof ClassType classType && answered != null
                && classType.getJClass() == answered && !answered.isPhantom()) {
            if (tainted.contains(answered)) {
                release(site);
                return;
            }
            if (guarded || !inherits(site.getCallSite()) || closedSupertypes(answered)) {
                takers.put(answered, site);
                return;
            }
        }
        release(site);
    }

    /**
     * Takes the name objects of the getter call {@code site} of
     * {@link #NAMED_OPTION}: one that is not a string constant, which the
     * model does not answer, releases the call site.
     */
    void takeNames(CSCallSite site, PointsToSet nameObjs) {
        if (released.contains(site)) {
            return;
        }
        for (CSObj nameObj : nameObjs) {
            if (CSObjs.toString(nameObj) == null) {
                release(site);
                return;
            }
        }
    }

    /**
     * Option hook of {@link OthersModel#getClass}: the constant of
     * {@code jclass} answered {@code Object.getClass} on {@code recv}.
     */
    void gotClass(Obj recv, JClass jclass) {
        if (mayBeOtherClass(recv) && !(exactObjects && isExact(recv, jclass))) {
            taint(jclass);
        }
    }

    private void taint(JClass jclass) {
        if (tainted.add(jclass)) {
            for (CSCallSite site : List.copyOf(takers.get(jclass))) {
                release(site);
            }
            takers.removeAll(jclass);
        }
    }

    /**
     * An object of a reflective {@code newInstance} call has exactly the
     * class whose constructor ran. Its type is the class of the constant that
     * reached the call; where that constant stands for another class, it is
     * tainted by the object that brought it, whatever is said here. Not so at
     * a call that an unknown class reaches ({@link #openCalls}).
     * <p>
     * A merged object is exact if each object it stands for is one of a
     * {@code new} of its type.
     */
    private boolean isExact(Obj obj, JClass jclass) {
        if (obj instanceof MergedObj merged) {
            return merged.getAllocation().stream()
                    .allMatch(each -> each instanceof NewObj && each.getType().equals(obj.getType()));
        }
        if (!ReflectiveActionModel.isReflectiveObj(obj)
                || !(obj.getAllocation() instanceof Invoke call) || openCalls.contains(call)) {
            return false;
        }
        takenForExact.put(call, jclass);
        return true;
    }

    /**
     * An unknown class reaches the {@code newInstance} call: the classes of
     * the objects that it makes are tainted, also those seen before.
     */
    void openCall(Invoke call) {
        if (exactObjects && openCalls.add(call)) {
            List.copyOf(takenForExact.get(call)).forEach(this::taint);
            takenForExact.removeAll(call);
        }
    }

    /**
     * @return whether {@code obj}'s class may differ from its static type:
     * only an object of a {@code new} and a constant of a final class are of
     * exactly their type
     */
    static boolean mayBeOtherClass(Obj obj) {
        if (obj instanceof NewObj) {
            return false;
        }
        return !(obj instanceof ConstantObj && obj.getType() instanceof ClassType type
                && type.getJClass() != null && type.getJClass().isFinal());
    }

    private void release(CSCallSite site) {
        if (released.add(site)) {
            solver.releaseReturns(site);
        }
    }

    /**
     * @return whether the getter of {@code invoke} returns inherited members
     */
    private static boolean inherits(Invoke invoke) {
        String name = invoke.getMethodRef().getName();
        return name.equals("getMethods") || name.equals("getFields");
    }

    private boolean closedSupertypes(JClass jclass) {
        Boolean known = closedSupertypes.get(jclass);
        if (known == null) {
            known = walkSupertypes(jclass);
            closedSupertypes.put(jclass, known);
        }
        return known;
    }

    private static boolean walkSupertypes(JClass start) {
        Set<JClass> seen = Sets.newSet();
        Deque<JClass> work = new ArrayDeque<>();
        work.add(start);
        while (!work.isEmpty()) {
            JClass c = work.poll();
            if (!seen.add(c)) {
                continue;
            }
            if (c.isPhantom()) {
                return false;
            }
            JClass superClass = c.getSuperClass();
            if (superClass != null) {
                work.add(superClass);
            } else if (!c.isInterface() && !c.getName().equals(ClassNames.OBJECT)) {
                // a superclass that is missing from the world
                return false;
            }
            for (JClass iface : c.getInterfaces()) {
                if (iface == null) {
                    return false;
                }
                work.add(iface);
            }
        }
        return true;
    }
}
