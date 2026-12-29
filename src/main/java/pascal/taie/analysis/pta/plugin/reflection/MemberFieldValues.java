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
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;

import java.util.List;
import java.util.Map;

/**
 * The fields of {@code Method}, {@code Constructor} and {@code Field} that
 * the JVM fills when it makes the object, and what they hold for a member:
 * the class that declares it, its name, its type or return type, the arrays
 * of its parameter and exception types, the text of its generic signature
 * and the bytes of its annotations. All are private, and only the
 * constructors of the class store them ({@link #check}), which the JVM does
 * not run for these objects.
 * <p>
 * The texts of the signatures and the bytes are one object each: no analysis
 * may read a value from them. A signature that a member does not have
 * is {@code null} in the JVM; here it is there all the same, so both ways of
 * the code that asks for it are open.
 */
final class MemberFieldValues {

    private static final Descriptor TYPES_DESC = () -> "MemberTypesObj";

    private static final Descriptor COPY_DESC = () -> "MemberTypesCopyObj";

    private static final Descriptor TEXT_DESC = () -> "MemberTextObj";

    /**
     * What a field holds.
     */
    private enum Kind {
        DECLARING_CLASS, NAME, TYPE, PARAMETER_TYPES, EXCEPTION_TYPES, SIGNATURE, BYTES
    }

    /**
     * By class of member object, the fields by name.
     */
    private static final Map<String, Map<String, Kind>> FIELDS = Map.of(
            ClassNames.METHOD, Map.of("clazz", Kind.DECLARING_CLASS, "name", Kind.NAME,
                    "returnType", Kind.TYPE, "parameterTypes", Kind.PARAMETER_TYPES,
                    "exceptionTypes", Kind.EXCEPTION_TYPES, "signature", Kind.SIGNATURE,
                    "annotations", Kind.BYTES, "parameterAnnotations", Kind.BYTES,
                    "annotationDefault", Kind.BYTES),
            ClassNames.CONSTRUCTOR, Map.of("clazz", Kind.DECLARING_CLASS,
                    "parameterTypes", Kind.PARAMETER_TYPES,
                    "exceptionTypes", Kind.EXCEPTION_TYPES, "signature", Kind.SIGNATURE,
                    "annotations", Kind.BYTES, "parameterAnnotations", Kind.BYTES),
            ClassNames.FIELD, Map.of("clazz", Kind.DECLARING_CLASS, "name", Kind.NAME,
                    "type", Kind.TYPE, "signature", Kind.SIGNATURE, "annotations", Kind.BYTES));

    private final Map<JField, Kind> kinds = Maps.newMap();

    private final Solver solver;

    private final CSManager csManager;

    private final HeapModel heapModel;

    private final MetaObjHelper helper;

    /**
     * @throws ConfigException if a class of member objects lacks a field of
     *                         one of these names
     */
    MemberFieldValues(Solver solver, MetaObjHelper helper) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.heapModel = solver.getHeapModel();
        this.helper = helper;
        ClassHierarchy hierarchy = solver.getHierarchy();
        FIELDS.forEach((name, fields) -> {
            JClass owner = hierarchy.getJREClass(name);
            if (owner == null) {
                return;
            }
            fields.forEach((fieldName, kind) -> {
                JField field = owner.getDeclaredField(fieldName);
                if (field == null) {
                    throw new ConfigException(MemberFieldModel.OPTION + ": " + name + " has no field " + fieldName);
                }
                kinds.put(field, kind);
            });
        });
    }

    /**
     * @throws ConfigException if code may store one of the fields later: it
     *                         is not private, or a method that is no
     *                         constructor stores it
     */
    void check() {
        for (JField field : kinds.keySet()) {
            boolean isStored = field.getDeclaringClass().getDeclaredMethods().stream()
                    .filter(m -> !m.isConstructor() && !m.isAbstract() && !m.isNative())
                    .flatMap(m -> m.getIR().stmts())
                    .anyMatch(stmt -> stmt instanceof StoreField store
                            && field.equals(store.getFieldRef().resolveNullable()));
            if (!field.isPrivate() || isStored) {
                throw new ConfigException(MemberFieldModel.OPTION + ": code may store " + field);
            }
        }
    }

    boolean contains(JField field) {
        return kinds.containsKey(field);
    }

    /**
     * @return what {@code field}, one of these, holds in the object of
     * {@code member}, or {@code null} if that is no field of its object
     */
    @Nullable CSObj valueOf(JField field, ClassMember member) {
        ClassType owner = member instanceof JField ? helper.field
                : ((JMethod) member).isConstructor() ? helper.constructor : helper.method;
        if (!field.getDeclaringClass().getType().equals(owner)) {
            return null;
        }
        return switch (kinds.get(field)) {
            case DECLARING_CLASS -> object(helper.getClassObjOf(member.getDeclaringClass().getType()));
            case NAME -> object(heapModel.getConstantObj(StringLiteral.get(member.getName())));
            case TYPE -> object(helper.getClassObjOf(member instanceof JMethod method
                    ? method.getReturnType() : ((JField) member).getType()));
            case PARAMETER_TYPES -> types(field, member, ((JMethod) member).getParamTypes());
            case EXCEPTION_TYPES -> types(field, member, ((JMethod) member).getExceptions());
            case SIGNATURE, BYTES -> object(heapModel.getMockObj(TEXT_DESC, "of " + field.getName(),
                    field.getType()));
        };
    }

    /**
     * An array of the member's own, so that the types of two members stay
     * apart; members without such types have one array in common.
     */
    private CSObj types(JField field, ClassMember member, List<? extends Type> types) {
        ArrayType type = (ArrayType) field.getType();
        if (types.isEmpty()) {
            return object(heapModel.getMockObj(TYPES_DESC, "no types", type));
        }
        CSObj array = object(heapModel.getMockObj(TYPES_DESC, new TypesOf(member, field.getName()), type));
        types.forEach(t -> solver.addPointsTo(csManager.getArrayIndex(array), helper.getClassObjOf(t)));
        return array;
    }

    /**
     * What a call gets from a getter that hands out copies of an array: a
     * store into such a copy reaches neither the member nor another call.
     * Members with the same types share the copy of one call.
     *
     * @param types what {@link #valueOf} gives for {@code field} of
     *              {@code member}
     */
    CSObj copyOf(CSObj types, JField field, ClassMember member, Invoke call) {
        JMethod method = (JMethod) member;
        List<? extends Type> key = kinds.get(field) == Kind.PARAMETER_TYPES
                ? method.getParamTypes() : List.copyOf(method.getExceptions());
        if (key.isEmpty()) {
            return types;
        }
        CSObj copy = object(heapModel.getMockObj(COPY_DESC, new CopyAt(key, field, call),
                field.getType(), call.getContainer()));
        solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER,
                csManager.getArrayIndex(types), csManager.getArrayIndex(copy)));
        return copy;
    }

    private CSObj object(Obj obj) {
        return csManager.getCSObj(solver.getContextSelector().getEmptyContext(), obj);
    }

    /**
     * The allocation of the array in {@code field} of {@code member}.
     */
    private record TypesOf(ClassMember member, String field) {

        @Override
        public String toString() {
            return field + " of " + member;
        }
    }

    /**
     * The allocation of the copy of an array of {@code types} that
     * {@code call} gets.
     */
    private record CopyAt(List<? extends Type> types, JField field, Invoke call) {

        @Override
        public String toString() {
            return "copy of " + field.getName() + types + " at " + call.getContainer() + "[" + call.getIndex() + "]";
        }
    }
}
