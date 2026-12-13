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

package pascal.taie.analysis.pta;

import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;

import java.util.Comparator;
import java.util.Objects;
import java.util.function.Predicate;

/**
 * Puts into static fields of the application classes, by field name, objects
 * that a test class cannot make without naming what it must not name (option
 * {@code reflection-dmh-no-reflective}): the pollution of the client's
 * analysis.
 * <ul>
 *     <li>{@code dmhMethod}: the Method object of
 *     {@code DirectMethodHandle#allocateInstance(Object)};</li>
 *     <li>{@code holderMethod}: of the first method of
 *     {@code DirectMethodHandle$Holder} by signature;</li>
 *     <li>{@code privateMethod}: of {@code SerializedLambda#readResolve},
 *     a private method of {@code java.lang.invoke};</li>
 *     <li>{@code dmhConstructor}: the Constructor object of the first
 *     constructor of {@code DirectMethodHandle} by signature;</li>
 *     <li>{@code unknownClass}: a Class object that names no class;</li>
 *     <li>{@code lookup}: a {@code MethodHandles.Lookup} object;</li>
 *     <li>{@code dmhCheckReceiver}, {@code dmhMemberName}: the Method
 *     objects of {@code DirectMethodHandle#checkReceiver(Object)}, which
 *     {@code DirectMethodHandle$Special} overrides, and of the instance
 *     method {@code internalMemberName()}, which it does not;</li>
 *     <li>{@code specialCheckReceiver}: of
 *     {@code DirectMethodHandle$Special#checkReceiver(Object)};</li>
 *     <li>{@code specialReceiver}: an object of
 *     {@code DirectMethodHandle$Special};</li>
 *     <li>{@code unknownConstructor}: a Constructor object that is no
 *     member object.</li>
 * </ul>
 */
public class DmhTestPlugin implements Plugin {

    private static final Descriptor MOCK = () -> "DmhTestMock";

    private static final String DMH = "java.lang.invoke.DirectMethodHandle";

    private static final String SPECIAL = DMH + "$Special";

    private Solver solver;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        ClassHierarchy hierarchy = solver.getHierarchy();
        hierarchy.applicationClasses().forEach(c -> c.getDeclaredFields().stream()
                .filter(JField::isStatic)
                .forEach(field -> {
                    switch (field.getName()) {
                        case "dmhMethod" -> put(field, member(DMH, m -> m.getName().equals("allocateInstance")));
                        case "holderMethod" -> put(field, member(DMH + "$Holder", m -> !m.isConstructor()));
                        case "privateMethod" -> put(field, member("java.lang.invoke.SerializedLambda",
                                m -> m.getName().equals("readResolve")));
                        case "dmhConstructor" -> put(field, member(DMH, JMethod::isConstructor));
                        case "unknownClass" -> put(field, mock(field, "java.lang.Class"));
                        case "lookup" -> put(field, mock(field, "java.lang.invoke.MethodHandles$Lookup"));
                        case "dmhCheckReceiver" -> put(field, member(DMH, m -> m.getName().equals("checkReceiver")));
                        case "dmhMemberName" -> put(field, member(DMH,
                                m -> m.getName().equals("internalMemberName") && !m.isStatic()));
                        case "specialCheckReceiver" -> put(field, member(SPECIAL,
                                m -> m.getName().equals("checkReceiver")));
                        case "specialReceiver" -> put(field, mock(field, SPECIAL));
                        case "unknownConstructor" -> put(field, mock(field, "java.lang.reflect.Constructor"));
                        default -> {
                        }
                    }
                }));
    }

    private void put(JField field, Obj obj) {
        solver.addPointsTo(solver.getCSManager().getStaticField(field), obj);
    }

    private Obj member(String className, Predicate<JMethod> filter) {
        JClass c = Objects.requireNonNull(solver.getHierarchy().getJREClass(className), className);
        JMethod m = c.getDeclaredMethods().stream()
                .filter(filter)
                .min(Comparator.comparing(JMethod::getSignature))
                .orElseThrow(() -> new IllegalStateException("no such method in " + className));
        Type type = solver.getTypeSystem().getClassType(
                m.isConstructor() ? "java.lang.reflect.Constructor" : "java.lang.reflect.Method");
        return solver.getHeapModel().getMockObj(MOCK, m, type);
    }

    private Obj mock(JField field, String typeName) {
        // a text allocation: neither a class literal nor a member
        return solver.getHeapModel().getMockObj(MOCK, field.getDeclaringClass() + "." + field.getName(),
                solver.getTypeSystem().getClassType(typeName));
    }
}
