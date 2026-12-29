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
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.ArrayValue;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.ClassValue;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.Constant;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.EnumValue;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.NestedValue;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.Value;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.Written;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.language.type.VoidType;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

/**
 * The objects of annotations as {@code AnnotationParser} makes them: a proxy
 * of the annotation's type with an {@code AnnotationInvocationHandler} whose
 * {@code memberValues} maps each member to its value. The map is filled by
 * the calls of {@code put} that the parser makes ({@link MapPuts}).
 * <p>
 * Annotations with equal types and values share one object. With
 * {@code merged}, so do those of a type that differ only in texts and
 * numbers; the object then holds the texts of all of them.
 */
final class AnnotationObjects {

    private static final Logger logger = LoggerFactory.getLogger(AnnotationObjects.class);

    static final String HANDLER = "sun.reflect.annotation.AnnotationInvocationHandler";

    private static final String PACKAGE = "sun.reflect.annotation.";

    private static final Descriptor PROXY_DESC = () -> "AnnotationProxyObj";

    private static final Descriptor HANDLER_DESC = () -> "AnnotationHandlerObj";

    private static final Descriptor MAP_DESC = () -> "AnnotationMapObj";

    private static final Descriptor VALUES_DESC = () -> "AnnotationValuesObj";

    private static final Descriptor GIVEN_DESC = () -> "AnnotationGivenObj";

    private static final Descriptor ARRAY_DESC = () -> "AnnotationArrayObj";

    private static final Descriptor COPY_DESC = () -> "AnnotationArrayCopyObj";

    private static final Descriptor BOX_DESC = () -> "AnnotationBoxObj";

    private static final Descriptor FAULT_DESC = () -> "AnnotationFaultObj";

    /**
     * A value of a member, the allocation of its objects.
     *
     * @param owner the annotation without the texts and numbers, or the
     *              type for a default value
     */
    private record Member(Object owner, String name) {

        @Override
        public String toString() {
            return name + " of " + owner;
        }
    }

    /**
     * The object of an annotation.
     *
     * @param written the annotations that it stands for
     */
    private record Made(CSObj proxy, CSObj map, String type, Written key, Set<Written> written) {
    }

    private final Solver solver;

    private final CSManager csManager;

    private final HeapModel heapModel;

    private final ClassHierarchy hierarchy;

    private final TypeSystem typeSystem;

    private final MetaObjHelper helper;

    private final ProxyModel proxies;

    private final AnnotationTable table;

    private final boolean merged;

    private final MapPuts puts;

    private final ClassType handler;

    private final ClassType mapType;

    private final JField typeField;

    private final JField valuesField;

    private final Map<Written, Made> made = Maps.newLinkedHashMap();

    private final Map<CSObj, Made> byHandler = Maps.newMap();

    private final Set<String> leftOut = Sets.newLinkedSet();

    AnnotationObjects(Solver solver, MetaObjHelper helper, ProxyModel proxies, AnnotationTable table,
                      boolean merged, MapPuts puts) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.heapModel = solver.getHeapModel();
        this.hierarchy = solver.getHierarchy();
        this.typeSystem = solver.getTypeSystem();
        this.helper = helper;
        this.proxies = proxies;
        this.table = table;
        this.merged = merged;
        this.puts = puts;
        this.handler = classOf(HANDLER);
        this.mapType = classOf("java.util.LinkedHashMap");
        this.typeField = fieldOf(handler, "type");
        this.valuesField = fieldOf(handler, "memberValues");
    }

    private ClassType classOf(String name) {
        JClass jclass = hierarchy.getJREClass(name);
        if (jclass == null || jclass.isPhantom()) {
            throw new ConfigException(AnnotationProxyModel.OPTION + ": the world has no class " + name);
        }
        return jclass.getType();
    }

    private static JField fieldOf(ClassType owner, String name) {
        JField field = owner.getJClass().getDeclaredField(name);
        if (field == null) {
            throw new ConfigException(AnnotationProxyModel.OPTION + ": " + owner + " has no field " + name);
        }
        return field;
    }

    // ---------- an annotation ----------

    /**
     * @return the object of {@code annotation}, or null if the JVM makes
     * none, which is the case for every type without a class
     */
    @Nullable CSObj of(Written annotation) {
        JClass type = classNamed(annotation.type());
        if (type == null) {
            return null;
        }
        Written key = merged ? withoutTexts(annotation) : annotation;
        Made known = made.get(key);
        if (known == null) {
            known = make(type, key);
            if (known == null) {
                return null;
            }
        }
        if (known.written().add(annotation)) {
            Made one = known;
            table.valuesOf(annotation).forEach((name, value) -> put(one, name, value));
        }
        return known.proxy();
    }

    private @Nullable Made make(JClass type, Written key) {
        ProxyClasses.Made proxyClass = proxies.use(List.of(type));
        if (proxyClass.type() == null) {
            leaveOut("no proxy of " + type + ": " + proxyClass.refusal());
            return null;
        }
        CSObj proxy = object(PROXY_DESC, key, proxyClass.type());
        CSObj invocations = object(HANDLER_DESC, key, handler);
        CSObj map = object(MAP_DESC, key, mapType);
        Made result = new Made(proxy, map, key.type(), key, Sets.newSet());
        // known before its values, which may hold the same annotation again
        made.put(key, result);
        byHandler.put(invocations, result);
        solver.addPointsTo(proxies.handlerOf(proxy), invocations);
        solver.addPointsTo(csManager.getInstanceField(invocations, typeField), helper.getMetaObj(type));
        solver.addPointsTo(csManager.getInstanceField(invocations, valuesField), map);
        return result;
    }

    private void put(Made annotation, String name, Value value) {
        Member member = new Member(annotation.key(), name);
        add(member, resultOf(annotation.type(), name), value);
        puts.add(annotation.map(), constant(name), values(member));
    }

    /**
     * The annotation with only the values that decide what code can run: a
     * text and a number tell nothing but that there is one.
     */
    private static Written withoutTexts(Written annotation) {
        Map<String, Value> members = new LinkedHashMap<>();
        annotation.members().forEach((name, value) -> members.put(name, withoutTexts(value)));
        return new Written(annotation.type(), members);
    }

    private static Value withoutTexts(Value value) {
        if (value instanceof Constant constant) {
            return new Constant(constant.tag(), "");
        } else if (value instanceof NestedValue nested) {
            return new NestedValue(withoutTexts(nested.annotation()));
        } else if (value instanceof ArrayValue array) {
            return new ArrayValue(array.values().stream().map(AnnotationObjects::withoutTexts).distinct().toList());
        }
        return value;
    }

    // ---------- the values ----------

    /**
     * @return where the values lie that the map of the annotation holds
     */
    private Pointer values(Member member) {
        return csManager.getArrayIndex(object(VALUES_DESC, member, objects()));
    }

    /**
     * @return where the values lie that a call of the member gives: the same,
     * but for an array with elements a copy of it
     */
    private Pointer given(Member member) {
        return csManager.getArrayIndex(object(GIVEN_DESC, member, objects()));
    }

    private Type objects() {
        return typeSystem.getArrayType(typeSystem.objectType(), 1);
    }

    /**
     * @return what a call of member {@code name} gives, or null if
     * {@code handler} is not made here
     */
    @Nullable Pointer givenBy(CSObj handler, String name) {
        Made annotation = byHandler.get(handler);
        return annotation == null ? null : given(new Member(annotation.key(), name));
    }

    /**
     * @return the class of the annotation of a handler made here
     */
    @Nullable Obj typeOf(CSObj handler) {
        Made annotation = byHandler.get(handler);
        JClass type = annotation == null ? null : classNamed(annotation.type());
        return type == null ? null : helper.getMetaObj(type);
    }

    /**
     * @return what {@code Method.getDefaultValue} gives, which hands out no
     * copies since each call reads the value anew
     */
    @Nullable Pointer defaultOf(String type, String name) {
        Value value = table.defaultOf(type, name);
        if (value == null) {
            return null;
        }
        Member member = new Member("the defaults of " + type, name);
        add(member, resultOf(type, name), value);
        return values(member);
    }

    private String resultOf(String type, String name) {
        String result = table.resultOf(type, name);
        if (result == null) {
            throw new IllegalStateException(type + " has no member " + name);
        }
        return result;
    }

    /**
     * Adds a value of a member as {@code parseMemberValue} makes it.
     *
     * @param result the descriptor of the member's result
     */
    private void add(Member member, String result, Value value) {
        Pointer values = values(member);
        Pointer given = given(member);
        if (!fits(result, value)) {
            // the call of the member throws, it gives nothing
            solver.addPointsTo(values, mismatch(value));
        } else if (value instanceof ArrayValue array) {
            CSObj fault = array.values().stream().map(this::faultOf)
                    .filter(Objects::nonNull).findFirst().orElse(null);
            if (fault != null) {
                solver.addPointsTo(values, fault);
                return;
            }
            Type type = typeOf(result);
            if (type == null) {
                leaveOut("no class of " + result);
                return;
            }
            CSObj object = object(ARRAY_DESC, member, type);
            solver.addPointsTo(values, object);
            if (array.values().isEmpty()) {
                solver.addPointsTo(given, object);
                return;
            }
            CSObj copy = object(COPY_DESC, member, type);
            solver.addPointsTo(given, copy);
            Pointer elements = csManager.getArrayIndex(object);
            array.values().forEach(each -> addTo(elements, each));
            flow(elements, csManager.getArrayIndex(copy));
        } else {
            CSObj fault = faultOf(value);
            if (fault != null) {
                solver.addPointsTo(values, fault);
            } else {
                addTo(values, value);
                addTo(given, value);
            }
        }
    }

    /**
     * Adds a value that is no array.
     */
    private void addTo(Pointer target, Value value) {
        if (value instanceof Constant constant) {
            if (constant.tag() == 's') {
                solver.addPointsTo(target, constant((String) constant.value()));
            } else if (!target.getType().equals(primitive(constant.tag()))) {
                solver.addPointsTo(target, object(BOX_DESC, "a value",
                        typeSystem.getBoxedType(primitive(constant.tag()))));
            }
        } else if (value instanceof ClassValue type) {
            solver.addPointsTo(target, helper.getMetaObj(typeOf(type.descriptor())));
        } else if (value instanceof EnumValue constant) {
            JField field = fieldOf(constant);
            solver.initializeClass(field.getDeclaringClass());
            flow(csManager.getStaticField(field), target);
        } else if (value instanceof NestedValue nested) {
            CSObj annotation = of(nested.annotation());
            if (annotation != null) {
                solver.addPointsTo(target, annotation);
            } else {
                // the parser throws TypeNotPresentException for the element
                leaveOut("no class of the inner " + nested.annotation().type());
            }
        } else {
            throw new IllegalArgumentException("an array in an array: " + value);
        }
    }

    private PrimitiveType primitive(char tag) {
        return typeSystem.getPrimitiveType(org.objectweb.asm.Type.getType(String.valueOf(tag)).getClassName());
    }

    private void flow(Pointer source, Pointer target) {
        solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, source, target));
    }

    /**
     * @return whether {@code value} is of the type that the member has now;
     * a value was written for the type as it was when the class was compiled
     */
    private static boolean fits(String result, Value value) {
        if (value instanceof ArrayValue array) {
            return result.startsWith("[")
                    && array.values().stream().allMatch(each -> fits(result.substring(1), each));
        }
        return result.equals(value instanceof Constant constant
                ? constant.tag() == 's' ? "Ljava/lang/String;" : String.valueOf(constant.tag())
                : value instanceof ClassValue ? "Ljava/lang/Class;"
                : value instanceof EnumValue constant ? constant.descriptor()
                : "L" + ((NestedValue) value).annotation().type() + ";");
    }

    // ---------- values that make the call of the member throw ----------

    /**
     * @return the {@code ExceptionProxy} that the parser puts in the place of
     * the value, or null if there is such a class or constant
     */
    private @Nullable CSObj faultOf(Value value) {
        if (value instanceof ClassValue type && typeOf(type.descriptor()) == null) {
            CSObj fault = fault("TypeNotPresentExceptionProxy", value);
            set(fault, "typeName", constant(org.objectweb.asm.Type.getType(type.descriptor()).getClassName()));
            set(fault, "cause", object(FAULT_DESC, "a missing class",
                    classOf("java.lang.ClassNotFoundException")));
            return fault;
        } else if (value instanceof EnumValue constant && fieldOf(constant) == null) {
            Type type = typeOf(constant.descriptor());
            if (type == null) {
                return mismatch(value);
            }
            CSObj fault = fault("EnumConstantNotPresentExceptionProxy", value);
            set(fault, "enumType", emptyContext(helper.getMetaObj(type)));
            set(fault, "constName", constant(constant.constant()));
            return fault;
        }
        return null;
    }

    private CSObj mismatch(Value value) {
        CSObj fault = fault("AnnotationTypeMismatchExceptionProxy", value);
        set(fault, "foundType", constant(AnnotationTable.text(value)));
        return fault;
    }

    private CSObj fault(String type, Value value) {
        return object(FAULT_DESC, AnnotationTable.text(value), classOf(PACKAGE + type));
    }

    private void set(CSObj object, String field, CSObj value) {
        solver.addPointsTo(csManager.getInstanceField(object,
                fieldOf((ClassType) object.getObject().getType(), field)), value);
    }

    // ---------- names ----------

    private @Nullable JClass classNamed(String internalName) {
        JClass jclass = hierarchy.getClass(internalName.replace('/', '.'));
        return MetaObjHelper.isPhantom(jclass) ? null : jclass;
    }

    /**
     * @return the type, or null if it is or holds a class that the world
     * does not have
     */
    private @Nullable Type typeOf(String descriptor) {
        org.objectweb.asm.Type type = org.objectweb.asm.Type.getType(descriptor);
        return switch (type.getSort()) {
            case org.objectweb.asm.Type.VOID -> VoidType.VOID;
            case org.objectweb.asm.Type.ARRAY -> {
                Type base = typeOf(type.getElementType().getDescriptor());
                yield base == null ? null : typeSystem.getArrayType(base, type.getDimensions());
            }
            case org.objectweb.asm.Type.OBJECT -> {
                JClass jclass = classNamed(type.getInternalName());
                yield jclass == null ? null : jclass.getType();
            }
            default -> primitive(descriptor.charAt(0));
        };
    }

    private @Nullable JField fieldOf(EnumValue constant) {
        Type type = typeOf(constant.descriptor());
        JField field = type instanceof ClassType owner
                ? owner.getJClass().getDeclaredField(constant.constant()) : null;
        return field != null && field.isStatic() && field.getType().equals(type) ? field : null;
    }

    // ---------- objects ----------

    /**
     * @return a map of annotations as {@code parseAnnotations} gives it, with
     * the class of each as the key
     */
    CSObj mapOf(String place, Set<Written> annotations, MapPuts puts) {
        CSObj map = object(MAP_DESC, place, mapType);
        for (Written each : annotations) {
            CSObj annotation = of(each);
            if (annotation != null) {
                Member member = new Member(place, each.type());
                solver.addPointsTo(values(member), annotation);
                puts.add(map, emptyContext(helper.getMetaObj(classNamed(each.type()))), values(member));
            }
        }
        return map;
    }

    private CSObj object(Descriptor descriptor, Object allocation, Type type) {
        return emptyContext(heapModel.getMockObj(descriptor, allocation, type));
    }

    private CSObj constant(String text) {
        return emptyContext(heapModel.getConstantObj(StringLiteral.get(text)));
    }

    private CSObj emptyContext(Obj object) {
        return csManager.getCSObj(solver.getContextSelector().getEmptyContext(), object);
    }

    private void leaveOut(String reason) {
        if (leftOut.add(reason)) {
            logger.warn("[annotation OPEN] {}", reason);
        }
    }

    int count() {
        return made.size();
    }
}
