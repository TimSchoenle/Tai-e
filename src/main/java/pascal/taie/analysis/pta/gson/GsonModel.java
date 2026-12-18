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

package pascal.taie.analysis.pta.gson;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.plugin.util.CompilerNames;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.Literal;
import pascal.taie.ir.exp.MethodHandle;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;
import java.util.Set;

/**
 * The gson side of option {@code gson-read-closure}, read from the IR of
 * the pinned gson (the class files are pinned, {@link GsonPins}): the four
 * construct sinks S1-S4, the exclusion mask of {@code Excluder}, and the
 * binding methods (ruling R4): every gson method with a type-carrying
 * parameter, and every gson method from which
 * {@code ConstructorConstructor#get} or a sink is reachable in gson's own
 * call graph (calls dispatched by class hierarchy inside gson, overriding
 * methods, method handle constants such as lambda bodies).
 */
final class GsonModel {

    static final String PREFIX = "com.google.gson.";

    static final String TYPE_TOKEN = "com.google.gson.reflect.TypeToken";

    static final String GSON_BUILDER = "com.google.gson.GsonBuilder";

    private static final String CONSTRUCTOR_CONSTRUCTOR =
            "com.google.gson.internal.ConstructorConstructor";

    private static final String UNSAFE_ALLOCATOR = "com.google.gson.internal.UnsafeAllocator";

    private static final String RECORD_ADAPTER =
            "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$RecordAdapter";

    private static final String ARRAY_TYPE_ADAPTER =
            "com.google.gson.internal.bind.ArrayTypeAdapter";

    private static final String EXCLUDER = "com.google.gson.internal.Excluder";

    private final ClassHierarchy hierarchy;

    private final TypeSystem typeSystem;

    private final List<JClass> gsonClasses;

    /**
     * S1: the call of {@code UnsafeAllocator#newInstance(Class)}.
     */
    final Invoke unsafeSite;

    /**
     * S2 and S3: the calls of {@code Constructor#newInstance}.
     */
    final Set<Invoke> constructorSites;

    /**
     * S4: the calls of {@code Array#newInstance(Class, int)}.
     */
    final Set<Invoke> arraySites;

    /**
     * The exclusion mask of the default Excluder.
     */
    final int excludedModifiers;

    final Set<JMethod> binding;

    final Set<JMethod> sinkReaching;

    /**
     * Reads the model from the IR of the gson classes, whose class files
     * matched their pins (SD1). The two lambda bodies javac numbers are
     * found by their sink call ({@link #lambda}), not by their number.
     */
    GsonModel(ClassHierarchy hierarchy, TypeSystem typeSystem, List<JClass> gsonClasses)
            throws StandDown {
        this.hierarchy = hierarchy;
        this.typeSystem = typeSystem;
        this.gsonClasses = gsonClasses;
        JMethod unsafeLambda = lambda(CONSTRUCTOR_CONSTRUCTOR, "newUnsafeAllocator",
                UNSAFE_ALLOCATOR, "newInstance", 1);
        JMethod defaultLambda = lambda(CONSTRUCTOR_CONSTRUCTOR, "newDefaultConstructor",
                "java.lang.reflect.Constructor", "newInstance", 1);
        JMethod finalizer = method(RECORD_ADAPTER, "finalize", 1);
        JMethod arrayRead = method(ARRAY_TYPE_ADAPTER, "read", 1);
        JMethod get = method(CONSTRUCTOR_CONSTRUCTOR, "get", 2);
        if (!get.getParamType(0).getName().equals(TYPE_TOKEN)) {
            throw shape("ConstructorConstructor#get(TypeToken, boolean)");
        }
        unsafeSite = sites(unsafeLambda, UNSAFE_ALLOCATOR, "newInstance", 1, 1).get(0);
        constructorSites = Sets.newSet();
        constructorSites.addAll(sites(defaultLambda,
                "java.lang.reflect.Constructor", "newInstance", 1, 1));
        constructorSites.addAll(sites(finalizer,
                "java.lang.reflect.Constructor", "newInstance", 1, 1));
        arraySites = Sets.newSet(sites(arrayRead, "java.lang.reflect.Array", "newInstance", 2, 2));
        excludedModifiers = excluderMask(hierarchy);
        Set<JMethod> sinks = Set.of(unsafeLambda, defaultLambda, finalizer, arrayRead, get);
        sinkReaching = reachingAny(sinks);
        binding = Sets.newSet(sinkReaching);
        for (JClass c : gsonClasses) {
            for (JMethod m : c.getDeclaredMethods()) {
                if (m.getParamTypes().stream().anyMatch(this::carriesType)) {
                    binding.add(m);
                }
            }
        }
    }

    static boolean isGson(JClass c) {
        return c.getName().startsWith(PREFIX);
    }

    /**
     * @return whether a value of the type can carry a type to gson: a
     * {@code java.lang.reflect.Type} (Class included), a TypeToken, or an
     * array of them.
     */
    boolean carriesType(Type type) {
        if (type instanceof ArrayType array) {
            return carriesType(array.elementType());
        }
        if (!(type instanceof ClassType)) {
            return false;
        }
        return typeSystem.isSubtype(typeSystem.getClassType("java.lang.reflect.Type"), type)
                || typeSystem.isSubtype(typeSystem.getClassType(TYPE_TOKEN), type);
    }

    private JMethod method(String className, String name, int params) throws StandDown {
        JClass c = hierarchy.getClass(className);
        if (c == null || !isGson(c)) {
            throw shape(className);
        }
        JMethod found = null;
        for (JMethod m : c.getDeclaredMethods()) {
            // a bridge method only forwards to the method it bridges
            if (m.getName().equals(name) && m.getParamCount() == params
                    && !m.getModifiers().contains(Modifier.BRIDGE)) {
                if (found != null) {
                    throw shape(className + "#" + name + " is overloaded");
                }
                found = m;
            }
        }
        if (found == null || found.isAbstract()) {
            throw shape(className + "#" + name);
        }
        return found;
    }
    /**
     * Finds a lambda body of {@code className} by its sink instead of the
     * number javac gave it: among the non-bridge methods named
     * {@code lambda$<enclosing>$<digits>}, of any arity, the bodies that call
     * {@code owner#name} with {@code args} arguments must be exactly one, and
     * it must have one parameter.
     *
     * @throws StandDown SD1 if the class is not gson's, not exactly one such
     *                   method calls the sink, or that one has not one
     *                   parameter
     */
    private JMethod lambda(String className, String enclosing, String owner, String name,
                           int args) throws StandDown {
        JClass c = hierarchy.getClass(className);
        if (c == null || !isGson(c)) {
            throw shape(className);
        }
        List<JMethod> found = new ArrayList<>();
        for (JMethod m : CompilerNames.lambdaBodies(c, enclosing)) {
            if (!m.isAbstract() && !m.isNative() && !calls(m, owner, name, args).isEmpty()) {
                found.add(m);
            }
        }
        if (found.size() != 1) {
            throw shape(className + "#lambda$" + enclosing + "$<n>: " + found.size()
                    + " lambda bodies call " + owner + "#" + name);
        }
        if (found.get(0).getParamCount() != 1) {
            throw shape(found.get(0) + " has not one parameter");
        }
        return found.get(0);
    }

    private static List<Invoke> calls(JMethod m, String owner, String name, int args) {
        List<Invoke> found = new ArrayList<>();
        for (Stmt stmt : m.getIR().getStmts()) {
            if (stmt instanceof Invoke invoke && !invoke.isDynamic()) {
                MethodRef ref = invoke.getMethodRef();
                if (ref.getDeclaringClass().getName().equals(owner)
                        && ref.getName().equals(name)
                        && ref.getParameterTypes().size() == args) {
                    found.add(invoke);
                }
            }
        }
        return found;
    }

    private static List<Invoke> sites(JMethod m, String owner, String name, int args,
                                      int expected) throws StandDown {
        List<Invoke> found = calls(m, owner, name, args);
        if (found.size() != expected) {
            throw shape(m + " has " + found.size() + " calls of " + owner + "#" + name);
        }
        return found;
    }

    /**
     * @return the exclusion mask {@code Excluder#<init>} stores, read from
     * its IR (one constant store of {@code modifiers})
     */
    static int excluderMask(ClassHierarchy hierarchy) throws StandDown {
        JClass excluder = hierarchy.getClass(EXCLUDER);
        JMethod init = excluder == null ? null
                : excluder.getDeclaredMethod(Subsignature.getNoArgInit());
        if (init == null) {
            throw shape(EXCLUDER + "#<init>()");
        }
        IR ir = init.getIR();
        Integer mask = null;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof StoreField store
                    && store.getFieldRef().getName().equals("modifiers")) {
                Integer value = intConstant(ir, store.getRValue());
                if (value == null || mask != null) {
                    throw shape(EXCLUDER + "#<init> stores modifiers other than once as a constant");
                }
                mask = value;
            }
        }
        if (mask == null || (mask & ~KeepSet.KNOWN_MODIFIERS) != 0) {
            throw shape(EXCLUDER + "#<init> modifiers " + mask);
        }
        return mask;
    }

    private static @Nullable Integer intConstant(IR ir, Var var) {
        Integer value = null;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt.getDef().orElse(null) == var) {
                if (value != null || !(stmt instanceof AssignLiteral assign)
                        || !(assign.getRValue() instanceof IntLiteral literal)) {
                    return null;
                }
                value = literal.getValue();
            }
        }
        return value;
    }

    /**
     * @return the gson methods from which one of the given methods is
     * reachable in gson's call graph, the given methods included.
     */
    private Set<JMethod> reachingAny(Set<JMethod> targets) {
        MultiMap<JMethod, JMethod> callers = Maps.newMultiMap();
        for (JClass c : gsonClasses) {
            for (JMethod m : c.getDeclaredMethods()) {
                for (JMethod override : overrides(m.getDeclaringClass(), m)) {
                    callers.put(override, m);
                }
                if (!m.isAbstract() && !m.isNative()) {
                    for (JMethod callee : callees(m)) {
                        callers.put(callee, m);
                    }
                }
            }
        }
        Set<JMethod> reached = Sets.newSet(targets);
        Deque<JMethod> work = new ArrayDeque<>(targets);
        while (!work.isEmpty()) {
            for (JMethod caller : callers.get(work.poll())) {
                if (reached.add(caller)) {
                    work.add(caller);
                }
            }
        }
        return reached;
    }

    private List<JMethod> callees(JMethod m) {
        List<JMethod> callees = new ArrayList<>();
        for (Stmt stmt : m.getIR().getStmts()) {
            if (stmt instanceof Invoke invoke) {
                if (invoke.getInvokeExp() instanceof InvokeDynamic indy) {
                    addHandle(indy.getBootstrapMethodHandle(), callees);
                    for (Literal arg : indy.getBootstrapArgs()) {
                        if (arg instanceof MethodHandle handle) {
                            addHandle(handle, callees);
                        }
                    }
                    continue;
                }
                MethodRef ref = invoke.getMethodRef();
                JMethod resolved = ref.resolveNullable();
                if (resolved != null && isGson(resolved.getDeclaringClass())) {
                    callees.add(resolved);
                }
                if (!invoke.isStatic() && !invoke.isSpecial()) {
                    callees.addAll(overrides(ref.getDeclaringClass(), ref));
                }
            } else if (stmt instanceof AssignLiteral assign
                    && assign.getRValue() instanceof MethodHandle handle) {
                addHandle(handle, callees);
            }
        }
        return callees;
    }

    private static void addHandle(MethodHandle handle, List<JMethod> callees) {
        if (handle.isMethodRef()) {
            JMethod target = handle.getMethodRef().resolveNullable();
            if (target != null && isGson(target.getDeclaringClass())) {
                callees.add(target);
            }
        }
    }

    private List<JMethod> overrides(JClass declaring, JMethod m) {
        if (m.isStatic() || m.isPrivate() || m.isConstructor()) {
            return List.of();
        }
        return overrides(declaring, m.getName(), m.getSubsignature().toString());
    }

    private List<JMethod> overrides(JClass declaring, MethodRef ref) {
        return overrides(declaring, ref.getName(), ref.getSubsignature().toString());
    }

    /**
     * @return the non-abstract methods of the same subsignature declared in
     * gson subclasses of the class (class hierarchy dispatch).
     */
    private List<JMethod> overrides(JClass declaring, String name, String subsignature) {
        List<JMethod> found = new ArrayList<>();
        for (JClass c : gsonClasses) {
            if (c != declaring && hierarchy.isSubclass(declaring, c)) {
                for (JMethod m : c.getDeclaredMethods()) {
                    if (!m.isAbstract() && m.getName().equals(name)
                            && m.getSubsignature().toString().equals(subsignature)) {
                        found.add(m);
                    }
                }
            }
        }
        return found;
    }

    private static StandDown shape(String detail) {
        return new StandDown("SD1", "the IR shape differs from the pinned gson: " + detail);
    }
}
