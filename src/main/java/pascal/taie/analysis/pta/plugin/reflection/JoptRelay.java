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

import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

/**
 * The relay {@code joptsimple.internal.Reflection#invoke(Method, Object...)}
 * (owner premises S118-P1 and S118-P3): its Method argument is a method that
 * {@code Class.getMethod} returned for the name {@code valueOf}. Under S118-P1
 * the only caller is {@code MethodInvokingValueConverter#convert}, which passes
 * its private final field {@code method}; the field is written only in its
 * constructor, with a parameter (no reflective or Unsafe write, S118-P3), and
 * every construction passes what {@code Class.getMethod} returns for a string
 * constant. {@code getMethod} returns only public methods of that name.
 */
final class JoptRelay {

    static final String RELAY = "jopt Reflection#invoke";

    static final String REFLECTION = "joptsimple.internal.Reflection";

    static final String CONVERTER = "joptsimple.internal.MethodInvokingValueConverter";

    private static final Subsignature INVOKE =
            Subsignature.get("java.lang.Object invoke(java.lang.reflect.Method,java.lang.Object[])");

    private JoptRelay() {
    }

    static RelayShape read(ClassHierarchy hierarchy) {
        return read(hierarchy, REFLECTION, CONVERTER);
    }

    /**
     * Reads the shape. It matches when
     * <ul>
     *     <li>static {@code invoke(Method, Object[])} of {@code reflectionName}
     *     has one {@code Method.invoke}, on its parameter 0;</li>
     *     <li>in the package of {@code reflectionName}, {@code invoke} is
     *     called once, with what a load of field {@code method} of
     *     {@code this} in {@code converterName} gives;</li>
     *     <li>that field is private final of type {@code Method}, written once
     *     in the package, in a constructor of {@code converterName}, with a
     *     parameter of it;</li>
     *     <li>every call of that constructor in the package passes there what
     *     {@code Class.getMethod} returns for one string constant.</li>
     * </ul>
     * The targets are the public methods of that name of all classes.
     */
    static RelayShape read(ClassHierarchy hierarchy, String reflectionName, String converterName) {
        JClass reflection = hierarchy.getClass(reflectionName);
        JClass converter = hierarchy.getClass(converterName);
        if (reflection == null || reflection.isPhantom() || converter == null || converter.isPhantom()) {
            return RelayShape.mismatch(RELAY, "no class " + reflectionName + " or " + converterName);
        }
        JMethod invoke = reflection.getDeclaredMethod(INVOKE);
        if (!RelayIr.hasBody(invoke) || !invoke.isStatic()) {
            return RelayShape.mismatch(RELAY, "no static method invoke(Method, Object[])");
        }
        Invoke site = RelayIr.onlyMethodInvoke(invoke);
        if (site == null || RelayIr.base(site) != invoke.getIR().getParam(0)) {
            return RelayShape.mismatch(RELAY, "invoke does not call Method.invoke once, on its parameter 0");
        }
        String pkg = RelayIr.packageOf(reflectionName);
        List<Invoke> callers = RelayIr.callsIn(hierarchy, pkg, reflectionName, invoke.getName()).stream()
                .filter(call -> call.getMethodRef().getSubsignature().equals(INVOKE))
                .toList();
        JField field = converter.getDeclaredField("method");
        if (callers.size() != 1 || !RelayIr.isPrivateFinal(field, ClassNames.METHOD, false)) {
            return RelayShape.mismatch(RELAY, callers.size() + " callers of invoke, or no private final"
                    + " field method in " + converterName);
        }
        Invoke caller = callers.get(0);
        IR callerIR = caller.getContainer().getIR();
        if (caller.getContainer().getDeclaringClass() != converter
                || !RelayIr.isThisFieldLoad(callerIR, caller.getInvokeExp().getArg(0), field)) {
            return RelayShape.mismatch(RELAY, "the caller of invoke does not pass this.method");
        }
        RelayIr.Accesses accesses = RelayIr.accesses(hierarchy, field, RelayIr.packageOf(converterName));
        if (accesses.stores().size() != 1) {
            return RelayShape.mismatch(RELAY, accesses.stores().size() + " writers of field method");
        }
        StoreField store = accesses.stores().get(0);
        JMethod init = store.getRValue().getMethod();
        int index = init.getIR().getParams().indexOf(store.getRValue());
        if (!init.isConstructor() || init.getDeclaringClass() != converter || index < 0) {
            return RelayShape.mismatch(RELAY, "field method is not written by a constructor with a parameter");
        }
        if (init.isPublic() || init.isProtected()) {
            // code of other packages could construct it with any Method
            return RelayShape.mismatch(RELAY, "the constructor that writes field method is public or protected");
        }
        List<Invoke> news = RelayIr.callsIn(hierarchy, RelayIr.packageOf(converterName),
                        converterName, init.getName()).stream()
                .filter(call -> call.getMethodRef().getSubsignature().equals(init.getSubsignature()))
                .toList();
        String name = null;
        for (Invoke call : news) {
            IR ir = call.getContainer().getIR();
            Var arg = call.getInvokeExp().getArg(index);
            DefinitionStmt<?, ?> def = RelayIr.onlyDefinition(ir, arg);
            if (!RelayIr.isCallOf(def, ClassNames.CLASS, "getMethod")) {
                return RelayShape.mismatch(RELAY, "a construction does not pass what Class.getMethod returns");
            }
            String constant = RelayIr.stringConstant(ir, ((Invoke) def).getInvokeExp().getArg(0));
            if (constant == null || (name != null && !name.equals(constant))) {
                return RelayShape.mismatch(RELAY, "Class.getMethod is not called with one string constant");
            }
            name = constant;
        }
        if (name == null) {
            return RelayShape.mismatch(RELAY, "nobody constructs " + converterName);
        }
        String methodName = name;
        Set<JMethod> targets = hierarchy.allClasses()
                .filter(c -> !c.isPhantom())
                .flatMap(c -> c.getDeclaredMethods().stream())
                .filter(m -> m.isPublic() && m.getName().equals(methodName))
                .collect(Collectors.toUnmodifiableSet());
        String deserializable = RelayIr.deserializable(hierarchy, converter);
        if (deserializable != null) {
            return RelayShape.mismatch(RELAY, deserializable);
        }
        // the caller passes this.method, so it has a this
        return RelayShape.guarded(RELAY, site, targets, converter,
                Objects.requireNonNull(callerIR.getThis()), Set.copyOf(news), field);
    }
}
