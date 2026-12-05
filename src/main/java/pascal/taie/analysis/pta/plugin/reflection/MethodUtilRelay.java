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
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Reflections;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ClassType;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

/**
 * The call {@code bounce.invoke(...)} of {@code sun.reflect.misc.MethodUtil#invoke}
 * (read from the bytecode and the JDK; the premise of s117-p20 that no code
 * of the client or its libraries overwrites private fields of java.base
 * covers the field): the private static final field {@code bounce} is
 * assigned once, in the class initializer, what {@code getTrampoline()}
 * returns, which is what {@code AccessController.doPrivileged} returns for
 * one new privileged action (the action's {@code run()} result, JDK), whose
 * {@code run()} returns what {@code getDeclaredMethod} returns for a string
 * constant on what {@code getTrampolineClass()} returns: a
 * {@code Class.forName} of a string constant, or {@code null}. So the call
 * calls only the methods of that name of that class. Only this call: the
 * Method that the trampoline then invokes is the argument of
 * {@code MethodUtil.invoke} and is not narrowed.
 */
final class MethodUtilRelay {

    static final String RELAY = "MethodUtil#invoke bounce";

    static final String UTIL = "sun.reflect.misc.MethodUtil";

    private static final String ACCESS_CONTROLLER = "java.security.AccessController";

    private static final Set<String> ACTIONS = Set.of(
            "java.security.PrivilegedAction", "java.security.PrivilegedExceptionAction");

    private MethodUtilRelay() {
    }

    static RelayShape read(ClassHierarchy hierarchy) {
        return read(hierarchy, UTIL);
    }

    /**
     * Reads the shape. It matches when
     * <ul>
     *     <li>static {@code invoke(Method, Object, Object[])} of
     *     {@code utilName} has one {@code Method.invoke}, on what a load of
     *     the private static final field {@code bounce} gives;</li>
     *     <li>the field is written once in the package, by the class
     *     initializer of {@code utilName}, with what its static
     *     {@code getTrampoline()} returns;</li>
     *     <li>{@code getTrampoline()} returns only what
     *     {@code AccessController.doPrivileged} returns for a new object of
     *     one class that implements a privileged action, whose methods
     *     {@code run()} return only what another of them returns, or what
     *     {@code getDeclaredMethod} or {@code getMethod} returns for one string
     *     constant on what static {@code getTrampolineClass()} of
     *     {@code utilName} returns;</li>
     *     <li>{@code getTrampolineClass()} returns only what
     *     {@code Class.forName} returns for one string constant, or
     *     {@code null}.</li>
     * </ul>
     */
    static RelayShape read(ClassHierarchy hierarchy, String utilName) {
        JClass util = hierarchy.getClass(utilName);
        if (util == null || util.isPhantom()) {
            return RelayShape.mismatch(RELAY, "no class " + utilName);
        }
        JMethod invoke = util.getDeclaredMethod(Subsignature.get("java.lang.Object invoke("
                + ClassNames.METHOD + ",java.lang.Object,java.lang.Object[])"));
        JField field = util.getDeclaredField("bounce");
        if (invoke == null || !RelayIr.hasBody(invoke) || !invoke.isStatic()
                || field == null || !RelayIr.isPrivateFinal(field, ClassNames.METHOD, true)) {
            return RelayShape.mismatch(RELAY, "no static method invoke or no private static final field bounce");
        }
        Invoke site = RelayIr.onlyMethodInvoke(invoke);
        if (site == null || !RelayIr.isStaticFieldLoad(invoke.getIR(), RelayIr.base(site), field)) {
            return RelayShape.mismatch(RELAY, "invoke does not call Method.invoke once, on bounce");
        }
        RelayIr.Accesses accesses = RelayIr.accesses(hierarchy, field, RelayIr.packageOf(utilName));
        if (accesses.stores().size() != 1) {
            return RelayShape.mismatch(RELAY, accesses.stores().size() + " writers of field bounce");
        }
        StoreField store = accesses.stores().get(0);
        JMethod clinit = store.getRValue().getMethod();
        JMethod getTrampoline = util.getDeclaredMethod(
                Subsignature.get(ClassNames.METHOD + " getTrampoline()"));
        JMethod getClass = util.getDeclaredMethod(
                Subsignature.get(ClassNames.CLASS + " getTrampolineClass()"));
        if (!clinit.isStaticInitializer() || clinit.getDeclaringClass() != util
                || getTrampoline == null || !RelayIr.hasBody(getTrampoline) || !getTrampoline.isStatic()
                || getClass == null || !RelayIr.hasBody(getClass) || !getClass.isStatic()
                || !(RelayIr.onlyDefinition(clinit.getIR(), store.getRValue()) instanceof Invoke assign)
                || assign.getMethodRef().resolveNullable() != getTrampoline) {
            return RelayShape.mismatch(RELAY, "field bounce is not assigned in the class initializer"
                    + " what static getTrampoline() returns");
        }
        JClass action = actionClass(hierarchy, getTrampoline.getIR());
        if (action == null) {
            return RelayShape.mismatch(RELAY, "getTrampoline() does not return only what doPrivileged"
                    + " returns for a new object of one privileged action class");
        }
        String className = trampolineName(getClass);
        if (className == null) {
            return RelayShape.mismatch(RELAY, "getTrampolineClass() does not return only Class.forName"
                    + " of one string constant or null");
        }
        Lookup lookup = lookup(action, getClass);
        JClass trampoline = hierarchy.getClass(className);
        if (lookup == null || trampoline == null || trampoline.isPhantom()) {
            return RelayShape.mismatch(RELAY, "the action's run() does not return only a method looked up"
                    + " by one string constant on getTrampolineClass(), or no class " + className);
        }
        Set<JMethod> targets = Stream.concat(
                        lookup.declared() ? Reflections.getDeclaredMethods(trampoline, lookup.name()) : Stream.empty(),
                        lookup.inherited() ? Reflections.getMethods(trampoline, lookup.name()) : Stream.empty())
                .collect(Collectors.toUnmodifiableSet());
        return RelayShape.match(RELAY, site, targets);
    }

    /**
     * The lookup in the action's {@code run()}: its name constant and which
     * of {@code getDeclaredMethod} and {@code getMethod} it uses.
     */
    private record Lookup(String name, boolean declared, boolean inherited) {
    }

    /**
     * @return the one privileged action class whose new object every
     * return of {@code getTrampoline()} gets through {@code doPrivileged},
     * else {@code null}
     */
    private static @Nullable JClass actionClass(ClassHierarchy hierarchy, IR ir) {
        JClass action = null;
        List<Var> rets = ir.getReturnVars();
        if (rets.isEmpty()) {
            return null;
        }
        for (Var ret : rets) {
            DefinitionStmt<?, ?> def = RelayIr.throughCast(ir, ret);
            if (!RelayIr.isCallOf(def, ACCESS_CONTROLLER, "doPrivileged")
                    || !(RelayIr.onlyDefinition(ir, ((Invoke) def).getInvokeExp().getArg(0)) instanceof New alloc)
                    || !(alloc.getRValue().getType() instanceof ClassType type)) {
                return null;
            }
            JClass c = type.getJClass();
            if (c == null || c.isPhantom() || (action != null && action != c)
                    || c.getInterfaces().stream().noneMatch(i -> ACTIONS.contains(i.getName()))) {
                return null;
            }
            action = c;
        }
        return action;
    }

    /**
     * @return the class name constant that {@code getTrampolineClass()}
     * passes to {@code Class.forName}, when it returns only that or null
     */
    private static @Nullable String trampolineName(JMethod getClass) {
        IR ir = getClass.getIR();
        String name = null;
        for (Var ret : ir.getReturnVars()) {
            if (ret.isConst() && ret.getConstValue() instanceof NullLiteral) {
                continue;
            }
            DefinitionStmt<?, ?> def = RelayIr.onlyDefinition(ir, ret);
            if (def instanceof AssignLiteral literal && literal.getRValue() instanceof NullLiteral) {
                continue;
            }
            if (!RelayIr.isCallOf(def, ClassNames.CLASS, "forName")) {
                return null;
            }
            String constant = RelayIr.stringConstant(ir, ((Invoke) def).getInvokeExp().getArg(0));
            if (constant == null || (name != null && !name.equals(constant))) {
                return null;
            }
            name = constant;
        }
        return name;
    }

    /**
     * @return the lookup that the methods {@code run()} of {@code action}
     * return, when each returns only that or what another of them returns
     */
    private static @Nullable Lookup lookup(JClass action, JMethod getClass) {
        List<JMethod> runs = action.getDeclaredMethods().stream()
                .filter(m -> m.getName().equals("run") && m.getParamCount() == 0 && !m.isStatic())
                .toList();
        Set<JMethod> runSet = Sets.newSet(runs);
        String name = null;
        boolean declared = false;
        boolean inherited = false;
        for (JMethod run : runs) {
            if (!RelayIr.hasBody(run)) {
                return null;
            }
            IR ir = run.getIR();
            for (Var ret : ir.getReturnVars()) {
                if (!(RelayIr.throughCast(ir, ret) instanceof Invoke call)) {
                    return null;
                }
                JMethod callee = call.getMethodRef().resolveNullable();
                if (callee != null && runSet.contains(callee)) {
                    continue;
                }
                boolean isDeclared = RelayIr.isCallOf(call, ClassNames.CLASS, "getDeclaredMethod");
                boolean isInherited = RelayIr.isCallOf(call, ClassNames.CLASS, "getMethod");
                Var base = RelayIr.base(call);
                String constant = RelayIr.stringConstant(ir, call.getInvokeExp().getArg(0));
                if (!(isDeclared || isInherited) || base == null || constant == null
                        || (name != null && !name.equals(constant))
                        || !(RelayIr.onlyDefinition(ir, base) instanceof Invoke lookupClass)
                        || lookupClass.getMethodRef().resolveNullable() != getClass) {
                    return null;
                }
                name = constant;
                declared |= isDeclared;
                inherited |= isInherited;
            }
        }
        return name == null ? null : new Lookup(name, declared, inherited);
    }
}
