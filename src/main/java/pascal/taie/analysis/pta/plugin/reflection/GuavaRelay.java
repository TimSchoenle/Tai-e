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
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.MethodNames;
import pascal.taie.language.classes.Reflections;
import pascal.taie.language.classes.Subsignature;

import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

/**
 * The relay {@code com.google.common.reflect.Types$TypeVariableInvocationHandler#invoke}
 * (owner premises S118-P2 and S118-P3): its {@code Method.invoke} calls what
 * {@code ImmutableMap.get} returns of the private static final field
 * {@code typeVariableMethods}, which the class initializer alone assigns, to
 * a map built only by {@code ImmutableMap.Builder.put} with values from
 * {@code getMethods()} of a class constant. Under S118-P2 {@code get} returns
 * only those values, so the targets are the public methods of that class.
 */
final class GuavaRelay {

    static final String RELAY = "Guava TypeVariableInvocationHandler#invoke";

    static final String HANDLER = "com.google.common.reflect.Types$TypeVariableInvocationHandler";

    static final String IMMUTABLE_MAP = "com.google.common.collect.ImmutableMap";

    private GuavaRelay() {
    }

    static RelayShape read(ClassHierarchy hierarchy) {
        return read(hierarchy, HANDLER, IMMUTABLE_MAP);
    }

    /**
     * Reads the shape. It matches when
     * <ul>
     *     <li>{@code invoke(Object, Method, Object[])} of {@code handlerName}
     *     has one {@code Method.invoke}, on what {@code get} of
     *     {@code mapName} returns (through one cast) for what a load of its
     *     field {@code typeVariableMethods} gives;</li>
     *     <li>the field is private static final of type {@code mapName},
     *     written once in the package, by the class initializer of
     *     {@code handlerName}, with what a {@code build} method returns of a
     *     builder that {@code mapName.builder()} made;</li>
     *     <li>the builder is only the receiver of {@code put} and
     *     {@code build} methods, and every value it is put is an element of
     *     the array {@code getMethods()} returns for one class constant.</li>
     * </ul>
     */
    static RelayShape read(ClassHierarchy hierarchy, String handlerName, String mapName) {
        JClass handler = hierarchy.getClass(handlerName);
        if (handler == null || handler.isPhantom()) {
            return RelayShape.mismatch(RELAY, "no class " + handlerName);
        }
        JMethod invoke = handler.getDeclaredMethod(Subsignature.get(
                "java.lang.Object invoke(java.lang.Object," + ClassNames.METHOD + ",java.lang.Object[])"));
        JField field = handler.getDeclaredField("typeVariableMethods");
        if (!RelayIr.hasBody(invoke) || !RelayIr.isPrivateFinal(field, mapName, true)) {
            return RelayShape.mismatch(RELAY, "no method invoke or no private static final field"
                    + " typeVariableMethods of type " + mapName);
        }
        Invoke site = RelayIr.onlyMethodInvoke(invoke);
        IR ir = invoke.getIR();
        Var method = site == null ? null : RelayIr.base(site);
        DefinitionStmt<?, ?> get = method == null ? null : RelayIr.throughCast(ir, method);
        if (site == null || !RelayIr.isCallOf(get, mapName, "get")
                || !RelayIr.isStaticFieldLoad(ir, RelayIr.base((Invoke) get), field)) {
            return RelayShape.mismatch(RELAY, "invoke does not call Method.invoke once, on what get"
                    + " of field typeVariableMethods returns");
        }
        RelayIr.Accesses accesses = RelayIr.accesses(hierarchy, field, RelayIr.packageOf(handlerName));
        if (accesses.stores().size() != 1) {
            return RelayShape.mismatch(RELAY, accesses.stores().size() + " writers of field typeVariableMethods");
        }
        StoreField store = accesses.stores().get(0);
        JMethod clinit = store.getRValue().getMethod();
        if (!clinit.isStaticInitializer() || clinit.getDeclaringClass() != handler) {
            return RelayShape.mismatch(RELAY, "field typeVariableMethods is written outside of the class initializer");
        }
        IR initIR = clinit.getIR();
        DefinitionStmt<?, ?> build = RelayIr.onlyDefinition(initIR, store.getRValue());
        Var builder = build instanceof Invoke call && call.getMethodRef().getName().startsWith("build")
                ? RelayIr.base(call) : null;
        if (builder == null || !RelayIr.isCallOf(RelayIr.onlyDefinition(initIR, builder), mapName, "builder")) {
            return RelayShape.mismatch(RELAY, "field typeVariableMethods is not assigned what a build method"
                    + " returns of a builder of " + mapName + ".builder()");
        }
        String constant = null;
        for (Stmt stmt : initIR.getStmts()) {
            if (!stmt.getUses().contains(builder)) {
                continue;
            }
            if (!(stmt instanceof Invoke call) || RelayIr.base(call) != builder
                    || call.getInvokeExp().getArgs().contains(builder)) {
                return RelayShape.mismatch(RELAY, "the builder is used otherwise than as receiver: " + stmt);
            }
            String name = call.getMethodRef().getName();
            if (name.equals("put") && call.getInvokeExp().getArgCount() == 2) {
                String from = methodsOf(initIR, call.getInvokeExp().getArg(1));
                if (from == null || (constant != null && !constant.equals(from))) {
                    return RelayShape.mismatch(RELAY, "a value put is not an element of getMethods()"
                            + " of one class constant");
                }
                constant = from;
            } else if (!name.startsWith("build")) {
                return RelayShape.mismatch(RELAY, "the builder is the receiver of " + name);
            }
        }
        JClass declaring = constant == null ? null : hierarchy.getClass(constant);
        if (declaring == null || declaring.isPhantom()) {
            return RelayShape.mismatch(RELAY, "no value is put, or the class " + constant + " is not known");
        }
        Set<JMethod> targets = Reflections.getMethods(declaring).collect(Collectors.toUnmodifiableSet());
        Var self = ir.getThis();
        String deserializable = RelayIr.deserializable(hierarchy, handler);
        if (self == null || deserializable != null) {
            return RelayShape.mismatch(RELAY, self == null ? "invoke is static" : deserializable);
        }
        // the Method values come from the static map, so no construction
        // passes one; the constructions read are the calls of the handler's
        // constructors in its package, and any other edge to one stops the relay;
        // no field of the handler holds a Method, so the stop is never local
        List<Invoke> news = RelayIr.callsIn(hierarchy, RelayIr.packageOf(handlerName), handlerName,
                MethodNames.INIT);
        return RelayShape.guarded(RELAY, site, targets, handler, self, Set.copyOf(news), null);
    }

    /**
     * @return the name of the class constant whose {@code getMethods()}
     * array is the only one an element of which {@code value} may be, else
     * {@code null}
     */
    private static @Nullable String methodsOf(IR ir, Var value) {
        String constant = null;
        var defs = RelayIr.definitions(ir, value);
        if (defs.isEmpty()) {
            return null;
        }
        for (DefinitionStmt<?, ?> def : defs) {
            if (!(def instanceof LoadArray load)
                    || !(RelayIr.onlyDefinition(ir, load.getArrayAccess().getBase()) instanceof Invoke call)
                    || !RelayIr.isCallOf(call, ClassNames.CLASS, "getMethods")) {
                return null;
            }
            Var base = RelayIr.base(call);
            String name = base == null ? null : RelayIr.classConstant(ir, base);
            if (name == null || (constant != null && !constant.equals(name))) {
                return null;
            }
            constant = name;
        }
        return constant;
    }
}
