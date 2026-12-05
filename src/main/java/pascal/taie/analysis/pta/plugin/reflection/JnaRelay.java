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
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ArrayType;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

/**
 * The relay {@code com.sun.jna.CallbackReference$DefaultCallbackProxy#invokeCallback}
 * (owner premise S118-P3 for its final field; the rest is read from the
 * bytecode and the JDK): its {@code Method.invoke} calls what the private
 * final field {@code callbackMethod} holds. The field is written only in the
 * constructor, with what {@code CallbackReference.getCallbackMethod(Callback)}
 * returns: a method declared by the class {@code findCallbackClass} gives for
 * the callback's class, which is that class, one of its interfaces or (by
 * recursion) of its superclasses. {@code getCallbackMethod(Class)} takes it
 * from a {@code HashSet} it makes of {@code getDeclaredMethods()} and only
 * shrinks ({@code retainAll}, {@code Iterator.remove}; unmodified JDK) before
 * {@code toArray}. So the targets are the methods declared by a supertype of
 * a subtype of {@code Callback}.
 */
final class JnaRelay {

    static final String RELAY = "JNA DefaultCallbackProxy#invokeCallback";

    static final String PROXY = "com.sun.jna.CallbackReference$DefaultCallbackProxy";

    static final String REFERENCE = "com.sun.jna.CallbackReference";

    static final String CALLBACK = "com.sun.jna.Callback";

    private static final String HASH_SET = "java.util.HashSet";

    /**
     * The calls a set of {@code getCallbackMethod(Class)} may have: none adds.
     */
    private static final Set<String> SET_CALLS = Set.of("<init>", "retainAll", "iterator", "toArray");

    private JnaRelay() {
    }

    static RelayShape read(ClassHierarchy hierarchy) {
        return read(hierarchy, PROXY, REFERENCE, CALLBACK);
    }

    /**
     * Reads the shape. It matches when
     * <ul>
     *     <li>{@code invokeCallback(Object[])} of {@code proxyName} has one
     *     {@code Method.invoke}, on what a load of its private final field
     *     {@code callbackMethod} of {@code this} gives;</li>
     *     <li>the field is written once in the package, by a constructor
     *     that code of other packages cannot call, with a parameter, and
     *     every call of it in the package passes there what
     *     {@code getCallbackMethod(callbackName)} of {@code referenceName}
     *     returns;</li>
     *     <li>that method returns only what {@code getCallbackMethod(Class)}
     *     returns for {@code findCallbackClass(callback.getClass())};
     *     {@code findCallbackClass} returns only its parameter, an element of
     *     its {@code getInterfaces()} or itself for its
     *     {@code getSuperclass()};</li>
     *     <li>{@code getCallbackMethod(Class)} returns only what
     *     {@code checkMethod} returns (its parameter) for an element of the
     *     array {@code toArray} returns of one local {@code HashSet}, made of
     *     {@code Arrays.asList} of {@code getDeclaredMethods()} of its
     *     parameter, which is used only as receiver of {@code retainAll},
     *     {@code iterator} and {@code toArray}.</li>
     * </ul>
     */
    static RelayShape read(ClassHierarchy hierarchy, String proxyName,
                           String referenceName, String callbackName) {
        JClass proxy = hierarchy.getClass(proxyName);
        JClass reference = hierarchy.getClass(referenceName);
        JClass callback = hierarchy.getClass(callbackName);
        if (proxy == null || proxy.isPhantom() || reference == null || reference.isPhantom()
                || callback == null || callback.isPhantom()) {
            return RelayShape.mismatch(RELAY, "no class " + proxyName + ", " + referenceName
                    + " or " + callbackName);
        }
        JMethod invokeCallback = proxy.getDeclaredMethod(
                Subsignature.get("java.lang.Object invokeCallback(java.lang.Object[])"));
        JField field = proxy.getDeclaredField("callbackMethod");
        if (!RelayIr.hasBody(invokeCallback) || !RelayIr.isPrivateFinal(field, ClassNames.METHOD, false)) {
            return RelayShape.mismatch(RELAY, "no method invokeCallback or no private final field callbackMethod");
        }
        Invoke site = RelayIr.onlyMethodInvoke(invokeCallback);
        if (site == null || !RelayIr.isThisFieldLoad(invokeCallback.getIR(), RelayIr.base(site), field)) {
            return RelayShape.mismatch(RELAY, "invokeCallback does not call Method.invoke once,"
                    + " on this.callbackMethod");
        }
        String pkg = RelayIr.packageOf(proxyName);
        RelayIr.Accesses accesses = RelayIr.accesses(hierarchy, field, pkg);
        if (accesses.stores().size() != 1) {
            return RelayShape.mismatch(RELAY, accesses.stores().size() + " writers of field callbackMethod");
        }
        StoreField store = accesses.stores().get(0);
        JMethod init = store.getRValue().getMethod();
        int index = init.getIR().getParams().indexOf(store.getRValue());
        if (!init.isConstructor() || init.getDeclaringClass() != proxy || index < 0
                || (proxy.isPublic() && (init.isPublic() || init.isProtected()))) {
            return RelayShape.mismatch(RELAY, "field callbackMethod is not written with a parameter"
                    + " by a constructor that only its package can call");
        }
        Subsignature byCallback = Subsignature.get(
                ClassNames.METHOD + " getCallbackMethod(" + callbackName + ")");
        List<Invoke> news = RelayIr.callsIn(hierarchy, pkg, proxyName, init.getName()).stream()
                .filter(call -> call.getMethodRef().getSubsignature().equals(init.getSubsignature()))
                .toList();
        for (Invoke call : news) {
            DefinitionStmt<?, ?> def = RelayIr.onlyDefinition(
                    call.getContainer().getIR(), call.getInvokeExp().getArg(index));
            if (!(def instanceof Invoke get) || !RelayIr.isCallOf(get, referenceName, "getCallbackMethod")
                    || !get.getMethodRef().getSubsignature().equals(byCallback)) {
                return RelayShape.mismatch(RELAY, "a construction does not pass what"
                        + " getCallbackMethod(Callback) returns");
            }
        }
        if (news.isEmpty()) {
            return RelayShape.mismatch(RELAY, "nobody constructs " + proxyName);
        }
        String reason = checkGetters(reference, byCallback);
        if (reason != null) {
            return RelayShape.mismatch(RELAY, reason);
        }
        String deserializable = RelayIr.deserializable(hierarchy, proxy);
        if (deserializable != null) {
            return RelayShape.mismatch(RELAY, deserializable);
        }
        // invokeCallback reads this.callbackMethod, so it has a this
        return RelayShape.guarded(RELAY, site, targets(hierarchy, callback), proxy,
                Objects.requireNonNull(invokeCallback.getIR().getThis()), Set.copyOf(news), field);
    }

    /**
     * @return why the two {@code getCallbackMethod}s and
     * {@code findCallbackClass} do not have the shape, or {@code null}
     */
    private static @Nullable String checkGetters(JClass reference, Subsignature byCallback) {
        String referenceName = reference.getName();
        JMethod byObject = reference.getDeclaredMethod(byCallback);
        JMethod byClass = reference.getDeclaredMethod(Subsignature.get(
                ClassNames.METHOD + " getCallbackMethod(" + ClassNames.CLASS + ")"));
        JMethod find = reference.getDeclaredMethod(Subsignature.get(
                ClassNames.CLASS + " findCallbackClass(" + ClassNames.CLASS + ")"));
        JMethod check = reference.getDeclaredMethod(Subsignature.get(
                ClassNames.METHOD + " checkMethod(" + ClassNames.METHOD + ")"));
        if (!isStaticBody(byObject) || !isStaticBody(byClass) || !isStaticBody(find) || !isStaticBody(check)) {
            return "no static getCallbackMethod(Callback), getCallbackMethod(Class),"
                    + " findCallbackClass or checkMethod";
        }
        IR objectIR = byObject.getIR();
        for (Var ret : objectIR.getReturnVars()) {
            DefinitionStmt<?, ?> def = RelayIr.onlyDefinition(objectIR, ret);
            if (!(def instanceof Invoke get) || get.getMethodRef().resolveNullable() != byClass) {
                return "getCallbackMethod(Callback) returns something else than getCallbackMethod(Class)";
            }
            DefinitionStmt<?, ?> found = RelayIr.onlyDefinition(objectIR, get.getInvokeExp().getArg(0));
            if (!(found instanceof Invoke findCall) || findCall.getMethodRef().resolveNullable() != find
                    || !isCallOn(objectIR, findCall.getInvokeExp().getArg(0), "getClass",
                    objectIR.getParam(0))) {
                return "getCallbackMethod(Callback) does not look up findCallbackClass(callback.getClass())";
            }
        }
        IR findIR = find.getIR();
        Var type = findIR.getParam(0);
        for (Var ret : findIR.getReturnVars()) {
            if (ret == type) {
                continue;
            }
            DefinitionStmt<?, ?> def = RelayIr.onlyDefinition(findIR, ret);
            boolean ok = def instanceof LoadArray load
                    && isCallOn(findIR, load.getArrayAccess().getBase(), "getInterfaces", type)
                    || def instanceof Invoke call && call.getMethodRef().resolveNullable() == find
                    && isCallOn(findIR, call.getInvokeExp().getArg(0), "getSuperclass", type);
            if (!ok) {
                return "findCallbackClass returns something else than its class, an interface"
                        + " of it or what it returns for the superclass";
            }
        }
        IR checkIR = check.getIR();
        if (!checkIR.getReturnVars().stream().allMatch(v -> v == checkIR.getParam(0))) {
            return "checkMethod returns something else than its parameter";
        }
        return checkByClass(byClass, check, referenceName);
    }

    private static @Nullable String checkByClass(JMethod byClass, JMethod check, String referenceName) {
        IR ir = byClass.getIR();
        Var set = null;
        for (Var ret : ir.getReturnVars()) {
            DefinitionStmt<?, ?> def = RelayIr.onlyDefinition(ir, ret);
            if (!(def instanceof Invoke call) || call.getMethodRef().resolveNullable() != check) {
                return "getCallbackMethod(Class) returns something else than checkMethod of " + referenceName;
            }
            Var arg = call.getInvokeExp().getArg(0);
            List<DefinitionStmt<?, ?>> defs = RelayIr.definitions(ir, arg);
            if (defs.isEmpty()) {
                return "checkMethod is called on a parameter";
            }
            for (DefinitionStmt<?, ?> argDef : defs) {
                if (!(argDef instanceof LoadArray load)) {
                    return "checkMethod is called on something else than an array element";
                }
                Var from = arraySet(ir, load.getArrayAccess().getBase());
                if (from == null || (set != null && set != from)) {
                    return "the array is not what toArray of one set returns";
                }
                set = from;
            }
        }
        if (set == null) {
            return "getCallbackMethod(Class) returns nothing";
        }
        return checkSet(ir, set);
    }

    /**
     * @return the set whose {@code toArray} is the only array that
     * {@code array} may hold (a definition by a call that returns no array
     * cannot give the array a load reads), else {@code null}
     */
    private static @Nullable Var arraySet(IR ir, Var array) {
        Var set = null;
        for (DefinitionStmt<?, ?> def : RelayIr.definitions(ir, array)) {
            if (def instanceof Cast cast) {
                DefinitionStmt<?, ?> toArray = RelayIr.onlyDefinition(ir, cast.getRValue().getValue());
                Var base = toArray instanceof Invoke call && call.getMethodRef().getName().equals("toArray")
                        ? RelayIr.base(call) : null;
                if (base == null || (set != null && set != base)) {
                    return null;
                }
                set = base;
            } else if (!(def instanceof Invoke call) || call.getMethodRef().getReturnType() instanceof ArrayType) {
                return null;
            }
        }
        return set;
    }

    /**
     * @return why {@code set} is not one local {@code HashSet} of
     * {@code getDeclaredMethods()} of the parameter that only shrinks, or
     * {@code null}
     */
    private static @Nullable String checkSet(IR ir, Var set) {
        if (!(RelayIr.onlyDefinition(ir, set) instanceof New alloc)
                || !alloc.getRValue().getType().getName().equals(HASH_SET)) {
            return "the set is not one new " + HASH_SET;
        }
        int inits = 0;
        for (Stmt stmt : ir.getStmts()) {
            if (!stmt.getUses().contains(set) || stmt == alloc) {
                continue;
            }
            if (!(stmt instanceof Invoke call) || RelayIr.base(call) != set
                    || call.getInvokeExp().getArgs().contains(set)
                    || !SET_CALLS.contains(call.getMethodRef().getName())) {
                return "the set is used otherwise than by " + SET_CALLS + ": " + stmt;
            }
            if (call.getMethodRef().getName().equals("<init>")) {
                ++inits;
                DefinitionStmt<?, ?> list = call.getInvokeExp().getArgCount() == 1
                        ? RelayIr.onlyDefinition(ir, call.getInvokeExp().getArg(0)) : null;
                if (!RelayIr.isCallOf(list, "java.util.Arrays", "asList")
                        || !isCallOn(ir, ((Invoke) list).getInvokeExp().getArg(0),
                        "getDeclaredMethods", ir.getParam(0))) {
                    return "the set is not made of Arrays.asList(getDeclaredMethods())";
                }
            }
        }
        return inits == 1 ? null : inits + " constructor calls of the set";
    }

    /**
     * @return whether {@code var} is defined only by a call of method
     * {@code name} with receiver {@code receiver}
     */
    private static boolean isCallOn(IR ir, Var var, String name, Var receiver) {
        return RelayIr.onlyDefinition(ir, var) instanceof Invoke call
                && call.getMethodRef().getName().equals(name)
                && RelayIr.base(call) == receiver;
    }

    private static boolean isStaticBody(@Nullable JMethod method) {
        return RelayIr.hasBody(method) && method.isStatic();
    }

    /**
     * @return the instance methods declared by a supertype (itself
     * included) of a subtype of {@code callback}
     */
    private static Set<JMethod> targets(ClassHierarchy hierarchy, JClass callback) {
        Set<JClass> types = Sets.newSet();
        Deque<JClass> todo = new ArrayDeque<>(hierarchy.getAllSubclassesOf(callback));
        while (!todo.isEmpty()) {
            JClass c = todo.pop();
            if (types.add(c)) {
                if (c.getSuperClass() != null) {
                    todo.push(c.getSuperClass());
                }
                todo.addAll(c.getInterfaces());
            }
        }
        return types.stream()
                .flatMap(c -> c.getDeclaredMethods().stream())
                .filter(m -> !m.isStatic() && !m.isConstructor() && !m.isStaticInitializer())
                .collect(Collectors.toUnmodifiableSet());
    }
}
