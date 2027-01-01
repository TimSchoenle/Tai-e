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
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.ReturnGate;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.Written;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.BytecodeDescriptors;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.function.Supplier;
import java.util.stream.Stream;

/**
 * Option {@code reflection-annotations}: the annotations that reflection
 * gives are objects of proxy classes with the values of the class files
 * ({@link AnnotationTable}, {@link AnnotationObjects}).
 * <ul>
 * <li>A call of {@code getAnnotation}, {@code getAnnotations},
 * {@code getAnnotationsByType}, the same with {@code Declared},
 * {@code getParameterAnnotations} or {@code getDefaultValue} gives what the
 * JVM gives for its own receivers and argument. An element or argument that
 * is not known stands for all of its kind.</li>
 * <li>A call of a member of an annotation gives the value of that member; the
 * handler's return, which holds the values of all members, is held back
 * ({@link ReturnGate}) there and only there.</li>
 * <li>All other code of the JDK that parses annotations gets, where it calls
 * the parser, the annotations of all elements of that kind; the body of
 * {@code getDefaultValue}, which a method reference or a reflective call
 * enters, gets the default values of its own receivers.</li>
 * </ul>
 * Option {@value #TYPES_OPTION}: the JDK's own parser of type annotations gets
 * the type annotations of all classes, fields, methods and record components.
 * The JDK's {@code AnnotatedType} and {@code TypeVariable} objects have no other
 * source of annotations, and their methods are analysed, so nothing is open
 * there.
 * <p>
 * Left open, with a row in the log when such an object arrives: elements
 * with type annotations ({@code TypeVariable}, {@code AnnotatedType}) without
 * that option, {@code Module}, and a class object whose class the world does not have. An
 * element of a class outside the JDK has no rule and no row: its own methods
 * are analysed.
 * <p>
 * The classes that annotations and default values name, and the
 * {@code package-info} of every package, join the closed world
 * ({@link AnnotationTable#classesNamedIn}).
 */
final class AnnotationProxyModel implements Plugin, ReturnGate {

    static final String OPTION = "reflection-annotations";

    static final String TYPES_OPTION = "reflection-type-annotations";

    /**
     * The name of the file with every annotation of the world's classes
     * ({@link AnnotationTable#rows}) in the output directory.
     */
    static final String FILE = "annotations.tsv";

    private static final Logger logger = LoggerFactory.getLogger(AnnotationProxyModel.class);

    private static final Descriptor ANSWER_DESC = () -> "AnnotationsAnswerObj";

    private static final String REFLECT = "java.lang.reflect.";

    private static final String PARSER = "sun.reflect.annotation.AnnotationParser";

    private static final String TYPE_PARSER = "sun.reflect.annotation.TypeAnnotationParser";

    /**
     * The classes whose methods are answered.
     */
    private static final Set<String> ELEMENTS = Set.of(ClassNames.CLASS, "java.lang.Package",
            REFLECT + "AnnotatedElement", REFLECT + "AccessibleObject", REFLECT + "Executable",
            ClassNames.METHOD, ClassNames.CONSTRUCTOR, ClassNames.FIELD, REFLECT + "RecordComponent",
            REFLECT + "Parameter");

    /**
     * What a call asks for.
     */
    private enum Question {
        ONE("getAnnotation", 1), ONE_DECLARED("getDeclaredAnnotation", 1),
        ALL("getAnnotations", 0), ALL_DECLARED("getDeclaredAnnotations", 0),
        BY_TYPE("getAnnotationsByType", 1), BY_TYPE_DECLARED("getDeclaredAnnotationsByType", 1),
        PARAMETERS("getParameterAnnotations", 0), DEFAULT("getDefaultValue", 0);

        private final String method;

        private final int arguments;

        Question(String method, int arguments) {
            this.method = method;
            this.arguments = arguments;
        }

        private boolean isDeclared() {
            return this == ONE_DECLARED || this == ALL_DECLARED || this == BY_TYPE_DECLARED;
        }

        private static @Nullable Question of(JMethod method) {
            for (Question each : values()) {
                if (each.method.equals(method.getName()) && each.arguments == method.getParamCount()
                        && !method.isStatic()) {
                    return each;
                }
            }
            return null;
        }
    }

    /**
     * What an element gives.
     *
     * @param all    its annotations
     * @param byType by the type that can be asked for: the annotations of
     *               the type, those in a container included
     */
    private record Annotations(Set<Written> all, Map<String, Set<Written>> byType) {

        private Annotations() {
            this(Sets.newLinkedSet(), Maps.newLinkedHashMap());
        }

        private void add(Annotations other) {
            all.addAll(other.all);
            other.byType.forEach((type, found) ->
                    byType.computeIfAbsent(type, t -> Sets.newLinkedSet()).addAll(found));
        }
    }

    /**
     * An answered call.
     *
     * @param available what its receivers have
     * @param asked     the types asked for; null stands for every type
     */
    private record Call(CSCallSite site, Question question, Annotations available,
                        Set<@Nullable String> asked) {
    }

    /**
     * The allocation of an array that a call gives.
     */
    private record Answer(Invoke call, Type type) {

        @Override
        public String toString() {
            return type + " at " + call.getContainer() + "[" + call.getIndex() + "]";
        }
    }

    /**
     * A call of the handler from a member of an annotation's proxy class.
     */
    private record MemberCall(CSCallSite site, String member) {
    }

    private final Solver solver;

    private final CSManager csManager;

    private final ClassHierarchy hierarchy;

    private final MetaObjHelper helper;

    private final AnnotationTable table;

    private final AnnotationObjects objects;

    private final MapPuts values;

    private final MapPuts annotations;

    private final JClass annotationClass;

    private final @Nullable JClass elementClass;

    private final JClass handlerClass;

    private final ArrayType array;

    private final Map<CSVar, List<Call>> byReceiver = Maps.newMap();

    private final Map<CSVar, List<Call>> byArgument = Maps.newMap();

    private final Set<CSCallSite> answered = Sets.newSet();

    /**
     * The calls whose receivers or handlers are not all known here: they get
     * what the called method returns, too.
     */
    private final Set<CSCallSite> released = Sets.newSet();

    private final Map<CSVar, List<MemberCall>> byHandler = Maps.newMap();

    /**
     * The results of the parser in the body of {@code getDefaultValue}, by
     * the method object that the body runs for.
     */
    private final Map<CSVar, CSVar> parsedDefaults = Maps.newMap();

    /**
     * Whether the invoke statement calls the handler from a member.
     */
    private final Map<Invoke, Boolean> memberCalls = Maps.newMap();

    /**
     * What an object gives, by its allocation and whether only what is
     * declared is asked for.
     */
    private final Map<List<Object>, Annotations> known = Maps.newMap();

    /**
     * The maps of the parser, by kind of element.
     */
    private final Map<String, CSObj> maps = Maps.newMap();

    /**
     * The type annotations of all classes, once they are asked for.
     */
    private @Nullable Set<Written> onTypes;

    private final Set<String> open = Sets.newLinkedSet();

    AnnotationProxyModel(Solver solver, MetaObjHelper helper, ProxyModel proxies, AnnotationTable table,
                         boolean merged) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.hierarchy = solver.getHierarchy();
        this.helper = helper;
        this.table = table;
        String result = PARSER + ": java.";
        this.values = new MapPuts(solver, "<" + result + "lang.annotation.Annotation parseAnnotation2("
                + "java.nio.ByteBuffer,jdk.internal.reflect.ConstantPool,java.lang.Class,boolean,java.lang.Class[])>");
        this.annotations = new MapPuts(solver, "<" + result + "util.Map parseAnnotations2("
                + "byte[],jdk.internal.reflect.ConstantPool,java.lang.Class,java.lang.Class[])>");
        this.objects = new AnnotationObjects(solver, helper, proxies, table, merged, values);
        this.annotationClass = Objects.requireNonNull(hierarchy.getJREClass(ClassNames.ANNOTATION));
        this.elementClass = hierarchy.getJREClass(REFLECT + "AnnotatedElement");
        this.handlerClass = Objects.requireNonNull(hierarchy.getJREClass(AnnotationObjects.HANDLER));
        this.array = solver.getTypeSystem().getArrayType(annotationClass.getType(), 1);
    }

    /**
     * @param table the one of the world ({@link AnnotationTable#RESULT_KEY});
     *              null for a world that another run made and stored
     * @param mode  merged or apart ({@link AnnotationObjects})
     */
    static AnnotationProxyModel of(Solver solver, MetaObjHelper helper, @Nullable ProxyModel proxies,
                                   @Nullable AnnotationTable table, String mode) {
        if (proxies == null) {
            throw new ConfigException(OPTION + " needs " + ProxyModel.OPTION);
        }
        if (!Set.of("merged", "apart").contains(mode)) {
            throw new ConfigException(OPTION + ": merged, apart or none, not " + mode);
        }
        if (table == null) {
            throw new ConfigException(OPTION + ": the world was made without its annotations");
        }
        return new AnnotationProxyModel(solver, helper, proxies, table, mode.equals("merged"));
    }

    // ---------- which returns are held back ----------

    @Override
    public boolean covers(Invoke invoke) {
        if (parsesDefault(invoke)) {
            return true;
        }
        if (invoke.isDynamic() || !(invoke.getInvokeExp() instanceof InvokeInstanceExp)
                || invoke.getResult() == null) {
            return false;
        }
        if (isMemberCall(invoke)) {
            return true;
        }
        JMethod target = invoke.getMethodRef().resolveNullable();
        return target != null && isAnswered(target);
    }

    @Override
    public boolean holds(CSCallSite site, JMethod callee) {
        Invoke invoke = site.getCallSite();
        if (parsesDefault(invoke)) {
            return true;
        }
        return covers(invoke) && !released.contains(site)
                && (isMemberCall(invoke) ? isHandler(callee) : isAnswered(callee));
    }

    /**
     * @return whether the body of {@code getDefaultValue} parses the default
     * value here: it gets the value ({@link #watchDefaults}), not all that
     * the parser can make of bytes that are not known
     */
    private static boolean parsesDefault(Invoke invoke) {
        if (!invoke.isStatic() || invoke.getResult() == null
                || !invoke.getMethodRef().getName().equals("parseMemberValue")
                || !invoke.getMethodRef().getDeclaringClass().getName().equals(PARSER)) {
            return false;
        }
        JMethod container = invoke.getContainer();
        return container.getDeclaringClass().getName().equals(ClassNames.METHOD)
                && Question.of(container) == Question.DEFAULT;
    }

    private static boolean isAnswered(JMethod method) {
        return ELEMENTS.contains(method.getDeclaringClass().getName()) && Question.of(method) != null;
    }

    private boolean isHandler(JMethod method) {
        return method.getDeclaringClass().equals(handlerClass) && method.getName().equals("invoke");
    }

    private boolean isMemberCall(Invoke invoke) {
        JClass container = invoke.getContainer().getDeclaringClass();
        return ProxyClasses.isMade(container)
                && memberCalls.computeIfAbsent(invoke, i -> memberOf(i) != null);
    }

    /**
     * @return the member of the annotation, or {@code annotationType}, whose
     * method of the proxy class calls the handler here
     */
    private @Nullable String memberOf(Invoke invoke) {
        JMethod method = invoke.getContainer();
        List<JClass> interfaces = List.copyOf(method.getDeclaringClass().getInterfaces());
        if (interfaces.size() != 1 || !interfaces.get(0).getInterfaces().contains(annotationClass)
                || !invoke.getMethodRef().getDeclaringClass().getName().equals("java.lang.reflect.InvocationHandler")
                || method.getParamCount() != 0) {
            return null;
        }
        String type = interfaces.get(0).getName().replace('.', '/');
        return method.getName().equals("annotationType") || table.resultOf(type, method.getName()) != null
                ? method.getName() : null;
    }

    private void release(CSCallSite site) {
        if (released.add(site)) {
            solver.releaseReturns(site);
        }
    }

    // ---------- the calls ----------

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        values.onNewCSMethod(csMethod);
        annotations.onNewCSMethod(csMethod);
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        JMethod callee = edge.getCallee().getMethod();
        CSCallSite site = edge.getCallSite();
        if (callee.getDeclaringClass().getName().equals(PARSER)) {
            if (parsesDefault(site.getCallSite())) {
                watchDefaults(site);
            } else {
                giveAllOfKind(site, callee);
            }
        } else if (edge.getKind() == CallKind.OTHER) {
            return; // the caller gets what the method returns
        } else if (isHandler(callee) && holds(site, callee)) {
            watchHandler(site);
        } else if (Question.of(callee) != null) {
            if (holds(site, callee)) {
                watchElement(site, Question.of(callee));
            } else if (elementClass != null && !isAnswered(callee)
                    && EncapsulatedFields.isJdk(callee.getDeclaringClass())
                    && hierarchy.isSubclass(elementClass, callee.getDeclaringClass())
                    && !isParsedFromTypes(callee.getDeclaringClass())) {
                leaveOpen("no rule for " + callee, site.getCallSite());
            }
        }
    }

    private void watchHandler(CSCallSite site) {
        if (answered.add(site)) {
            Invoke invoke = site.getCallSite();
            CSVar handlers = csManager.getCSVar(site.getContext(),
                    ((InvokeInstanceExp) invoke.getInvokeExp()).getBase());
            MemberCall call = new MemberCall(site, invoke.getContainer().getName());
            byHandler.computeIfAbsent(handlers, v -> new ArrayList<>()).add(call);
            forEachKnown(handlers, handler -> giveMember(call, handler));
        }
    }

    /**
     * The direct calls of {@code getDefaultValue} are answered at the call
     * ({@link #give}); every other way in returns what the body gets here.
     */
    private void watchDefaults(CSCallSite site) {
        Invoke invoke = site.getCallSite();
        if (answered.add(site)) {
            CSVar methods = csManager.getCSVar(site.getContext(),
                    Objects.requireNonNull(invoke.getContainer().getIR().getThis()));
            CSVar result = resultOf(site);
            parsedDefaults.put(methods, result);
            forEachKnown(methods, method -> giveDefault(result, method));
        }
    }

    private void watchElement(CSCallSite site, Question question) {
        if (answered.add(site)) {
            InvokeInstanceExp exp = (InvokeInstanceExp) site.getCallSite().getInvokeExp();
            Call call = new Call(site, question, new Annotations(), Sets.newLinkedSet());
            if (question.arguments == 1) {
                CSVar types = csManager.getCSVar(site.getContext(), exp.getArg(0));
                byArgument.computeIfAbsent(types, v -> new ArrayList<>()).add(call);
                forEachKnown(types, type -> ask(call, type));
            }
            CSVar elements = csManager.getCSVar(site.getContext(), exp.getBase());
            byReceiver.computeIfAbsent(elements, v -> new ArrayList<>()).add(call);
            forEachKnown(elements, element -> give(call, element));
        }
    }

    private static void forEachKnown(CSVar variable, Consumer<CSObj> action) {
        PointsToSet known = variable.getPointsToSet();
        if (known != null) {
            List.copyOf(known.getObjects()).forEach(action);
        }
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        for (Call call : List.copyOf(byArgument.getOrDefault(csVar, List.of()))) {
            pts.forEach(type -> ask(call, type));
        }
        for (Call call : List.copyOf(byReceiver.getOrDefault(csVar, List.of()))) {
            pts.forEach(element -> give(call, element));
        }
        for (MemberCall call : List.copyOf(byHandler.getOrDefault(csVar, List.of()))) {
            pts.forEach(handler -> giveMember(call, handler));
        }
        CSVar parsed = parsedDefaults.get(csVar);
        if (parsed != null) {
            pts.forEach(method -> giveDefault(parsed, method));
        }
    }

    // ---------- the value of a member ----------

    private void giveMember(MemberCall call, CSObj handler) {
        CSVar result = resultOf(call.site());
        Pointer given = objects.givenBy(handler, call.member());
        if (given == null) {
            if (handler.getObject().getType().equals(handlerClass.getType())) {
                release(call.site());
            }
        } else if (call.member().equals("annotationType")) {
            solver.addPointsTo(result, Objects.requireNonNull(objects.typeOf(handler)));
        } else {
            solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, given, result));
        }
    }

    private CSVar resultOf(CSCallSite site) {
        Var result = Objects.requireNonNull(site.getCallSite().getResult());
        return csManager.getCSVar(site.getContext(), result);
    }

    // ---------- the annotations of an element ----------

    private void ask(Call call, CSObj object) {
        Type type = CSObjs.toTypeOrArray(object);
        String asked = type instanceof ClassType classType && !helper.isUnknownClass(object)
                ? classType.getName().replace('.', '/') : null;
        if (type != null && asked == null) {
            return; // a primitive type or an array
        }
        if (call.asked().add(asked)) {
            if (asked != null) {
                giveOfType(call, asked, call.available().byType().getOrDefault(asked, Set.of()));
            } else {
                call.available().byType().forEach((each, found) -> giveOfType(call, each, found));
            }
        }
    }

    private void give(Call call, CSObj element) {
        if (call.question() == Question.DEFAULT) {
            giveDefault(resultOf(call.site()), element);
            return;
        }
        Annotations found = annotationsOf(element, call.question());
        if (found == null) {
            if (!(element.getObject().getType() instanceof ClassType type) || type.getJClass() == null
                    || EncapsulatedFields.isJdk(type.getJClass()) && !isParsedFromTypes(type.getJClass())) {
                leaveOpen("an unknown element " + element.getObject(), call.site().getCallSite());
            }
            release(call.site());
            return;
        }
        if (CSObjs.toTypeOrArray(element) instanceof ClassType type && type.getJClass() == null) {
            leaveOpen("the world has no class " + type.getName(), call.site().getCallSite());
        }
        call.available().add(found);
        switch (call.question()) {
            case ALL, ALL_DECLARED -> solver.addPointsTo(resultOf(call.site()),
                    arrayOf(call.site(), array, found.all()));
            case PARAMETERS -> {
                CSObj inner = arrayOf(call.site(), array, found.all());
                CSObj outer = arrayOf(call.site(), solver.getTypeSystem().getArrayType(array.baseType(), 2), Set.of());
                solver.addPointsTo(csManager.getArrayIndex(outer), inner);
                solver.addPointsTo(resultOf(call.site()), outer);
            }
            default -> found.byType().forEach((type, each) -> {
                if (call.asked().contains(null) || call.asked().contains(type)) {
                    giveOfType(call, type, each);
                }
            });
        }
    }

    /**
     * @param found the annotations of {@code type}, those in its container
     *              included
     */
    private void giveOfType(Call call, String type, Set<Written> found) {
        CSVar result = resultOf(call.site());
        if (call.question() == Question.BY_TYPE || call.question() == Question.BY_TYPE_DECLARED) {
            JClass jclass = hierarchy.getClass(type.replace('/', '.'));
            if (!MetaObjHelper.isPhantom(jclass)) {
                solver.addPointsTo(result, arrayOf(call.site(),
                        solver.getTypeSystem().getArrayType(jclass.getType(), 1), found));
            }
        } else {
            call.available().all().stream().filter(a -> a.type().equals(type)).toList().forEach(a -> {
                CSObj annotation = objects.of(a);
                if (annotation != null) {
                    solver.addPointsTo(result, annotation);
                }
            });
        }
    }

    /**
     * @return the array that the call gives, which holds {@code elements}, too
     */
    private CSObj arrayOf(CSCallSite site, ArrayType type, Set<Written> elements) {
        Invoke invoke = site.getCallSite();
        Obj object = solver.getHeapModel().getMockObj(ANSWER_DESC, new Answer(invoke, type), type,
                invoke.getContainer());
        CSObj result = csManager.getCSObj(site.getContext(), object);
        for (Written each : List.copyOf(elements)) {
            CSObj annotation = objects.of(each);
            if (annotation != null) {
                solver.addPointsTo(csManager.getArrayIndex(result), annotation);
            }
        }
        return result;
    }

    private void giveDefault(CSVar result, CSObj element) {
        JMethod method = CSObjs.toMethod(element);
        Stream<JMethod> methods = method != null ? Stream.of(method)
                : hierarchy.allClasses().filter(c -> c.getInterfaces().contains(annotationClass))
                .flatMap(c -> c.getDeclaredMethods().stream());
        methods.filter(m -> m.getDeclaringClass().getInterfaces().contains(annotationClass)).toList().forEach(m -> {
            Pointer value = objects.defaultOf(m.getDeclaringClass().getName().replace('.', '/'), m.getName());
            if (value != null) {
                solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, value, result));
            }
        });
    }

    /**
     * @return what the element that {@code object} stands for has, all of
     * its kind if it is not known; null if it is of no kind that has a rule
     */
    private @Nullable Annotations annotationsOf(CSObj object, Question question) {
        Object allocation = object.getObject().getAllocation();
        String type = object.getObject().getType().getName();
        boolean isDeclared = question.isDeclared();
        boolean areParameters = question == Question.PARAMETERS;
        if (allocation instanceof ClassMember member) {
            return areParameters ? parametersOf(List.of(member)) : ofMembers(List.of(member));
        } else if (type.equals(ClassNames.CLASS)) {
            Type named = CSObjs.toTypeOrArray(object); // an array class has no annotations
            if (named != null && !helper.isUnknownClass(object)) {
                return named instanceof ClassType known && !MetaObjHelper.isPhantom(known.getJClass())
                        ? ofClasses(List.of(known.getJClass()), isDeclared) : new Annotations();
            }
            return ofKind(type, isDeclared, () -> ofClasses(hierarchy.allClasses().toList(), isDeclared));
        } else if (type.equals("java.lang.Package")) {
            return ofKind(type, isDeclared, () -> ofClasses(hierarchy.allClasses()
                    .filter(c -> c.getName().endsWith(".package-info")).toList(), isDeclared));
        } else if (type.equals(REFLECT + "RecordComponent")) {
            return allocation instanceof JClass record ? ofComponents(Stream.of(record))
                    : ofKind(type, false, () -> ofComponents(hierarchy.allClasses()));
        }
        if (type.equals(REFLECT + "Parameter")) {
            return ofAllParameters();
        }
        Function<JClass, Stream<? extends ClassMember>> members = membersOf(type);
        if (members == null) {
            return null;
        }
        JClass owner = allocation instanceof MethodInfo info ? info.clazz() : null;
        // a method that is found by getMethod may be one of a superclass
        boolean isOfOwner = owner != null && !((MethodInfo) allocation).isFromGetMethod();
        return ofKind(isOfOwner ? List.of(type, owner) : type, areParameters, () -> {
            List<? extends ClassMember> all = (isOfOwner ? Stream.of(owner) : hierarchy.allClasses())
                    .flatMap(members).toList();
            return areParameters ? parametersOf(all) : ofMembers(all);
        });
    }

    private static @Nullable Function<JClass, Stream<? extends ClassMember>> membersOf(String type) {
        return switch (type) {
            case ClassNames.METHOD -> c -> c.getDeclaredMethods().stream().filter(m -> !m.isConstructor());
            case ClassNames.CONSTRUCTOR -> c -> c.getDeclaredMethods().stream().filter(JMethod::isConstructor);
            case ClassNames.FIELD -> c -> c.getDeclaredFields().stream();
            default -> null;
        };
    }

    private Annotations ofKind(Object kind, boolean flag, Supplier<Annotations> all) {
        List<Object> key = List.of(kind, flag);
        Annotations result = known.get(key);
        if (result == null) {
            result = all.get();
            known.put(key, result);
        }
        return result;
    }

    private Annotations ofClasses(List<JClass> classes, boolean isDeclared) {
        Annotations result = new Annotations();
        for (JClass each : classes) {
            String name = each.getName().replace('.', '/');
            List<Written> all = isDeclared ? table.declaredOfClass(name) : table.ofClass(name);
            result.all().addAll(all);
            // the types that a superclass could answer, too
            for (String type : table.typesToAsk(name, !isDeclared)) {
                List<Written> found = isDeclared ? table.byType(all, type) : table.byTypeOfClass(name, type);
                if (!found.isEmpty()) {
                    result.byType().computeIfAbsent(type, t -> Sets.newLinkedSet()).addAll(found);
                }
            }
        }
        return result;
    }

    private Annotations ofMembers(List<? extends ClassMember> members) {
        Annotations result = new Annotations();
        for (ClassMember each : members) {
            String owner = each.getDeclaringClass().getName().replace('.', '/');
            addTo(result, each instanceof JMethod method
                    ? table.ofMethod(owner, method.getName(), BytecodeDescriptors.toBytecodeDescriptor(method))
                    : table.ofField(owner, each.getName(),
                    BytecodeDescriptors.toBytecodeDescriptor(((JField) each).getType())));
        }
        return result;
    }

    private Annotations parametersOf(List<? extends ClassMember> members) {
        Annotations result = new Annotations();
        for (ClassMember each : members) {
            if (each instanceof JMethod method) {
                table.ofParameters(each.getDeclaringClass().getName().replace('.', '/'), method.getName(),
                        BytecodeDescriptors.toBytecodeDescriptor(method)).forEach(one -> addTo(result, one));
            }
        }
        return result;
    }

    private Annotations ofAllParameters() {
        return ofKind("parameters", true, () -> parametersOf(hierarchy.allClasses()
                .flatMap(c -> c.getDeclaredMethods().stream()).toList()));
    }

    private Annotations ofComponents(Stream<JClass> records) {
        Annotations result = new Annotations();
        records.forEach(record -> table.ofComponents(record.getName().replace('.', '/'))
                .forEach(one -> addTo(result, one)));
        return result;
    }

    private void addTo(Annotations result, List<Written> annotations) {
        result.all().addAll(annotations);
        for (String type : table.typesToAsk(annotations)) {
            result.byType().computeIfAbsent(type, t -> Sets.newLinkedSet())
                    .addAll(table.byType(annotations, type));
        }
    }

    // ---------- the parser ----------

    /**
     * @return whether all annotations of the objects of this class of the JDK
     * come from {@link #TYPE_PARSER}, whose calls are answered
     */
    private boolean isParsedFromTypes(JClass type) {
        return table.isWithTypes() && Stream.of("AnnotatedType", "TypeVariable")
                .map(name -> hierarchy.getJREClass(REFLECT + name))
                .anyMatch(kind -> kind != null && hierarchy.isSubclass(kind, type));
    }

    /**
     * One call of the parser gives one type annotation of any class.
     */
    private void giveTypeAnnotations(CSVar target) {
        if (onTypes == null) {
            onTypes = Sets.newLinkedSet();
            hierarchy.allClasses().forEach(c -> onTypes.addAll(table.onTypesIn(c.getName().replace('.', '/'))));
        }
        for (Written each : onTypes) {
            CSObj annotation = objects.of(each);
            if (annotation != null) {
                solver.addPointsTo(target, annotation);
            }
        }
    }

    /**
     * A call of the parser from code that has no rule of its own gets the
     * annotations of all elements that the caller can ask for.
     */
    private void giveAllOfKind(CSCallSite site, JMethod callee) {
        Var result = site.getCallSite().getResult();
        String name = callee.getName();
        if (result == null || !name.startsWith("parse") || site.getCallSite().getContainer().getDeclaringClass()
                .equals(callee.getDeclaringClass())) {
            return;
        }
        String caller = site.getCallSite().getContainer().getDeclaringClass().getName();
        if (table.isWithTypes() && caller.equals(TYPE_PARSER)
                && callee.getReturnType().equals(annotationClass.getType())) {
            giveTypeAnnotations(csManager.getCSVar(site.getContext(), result));
            return;
        }
        if (!Set.of("parseAnnotations", "parseSelectAnnotations", "parseParameterAnnotations").contains(name)) {
            leaveOpen("no rule for what is parsed here", site.getCallSite()); // a type annotation
            return;
        }
        CSVar target = csManager.getCSVar(site.getContext(), result);
        if (name.equals("parseParameterAnnotations")) {
            Annotations all = ofAllParameters();
            CSObj outer = arrayOf(site, solver.getTypeSystem().getArrayType(array.baseType(), 2), Set.of());
            solver.addPointsTo(csManager.getArrayIndex(outer), arrayOf(site, array, all.all()));
            solver.addPointsTo(target, outer);
            return;
        }
        String kind = name.equals("parseSelectAnnotations") ? "the retention of types" : switch (caller) {
            case ClassNames.CLASS -> "classes";
            case ClassNames.FIELD -> "fields";
            case REFLECT + "Executable" -> "methods and constructors";
            case REFLECT + "RecordComponent" -> "record components";
            default -> "all elements";
        };
        CSObj map = maps.get(kind);
        if (map == null) {
            map = objects.mapOf(kind, allOf(kind), annotations);
            maps.put(kind, map);
        }
        solver.addPointsTo(target, map);
    }

    private Set<Written> allOf(String kind) {
        Set<Written> result = Sets.newLinkedSet();
        if (kind.equals("the retention of types")) {
            ofClasses(hierarchy.allClasses().filter(c -> c.getInterfaces().contains(annotationClass)).toList(), true)
                    .all().stream().filter(a -> a.type().equals("java/lang/annotation/Retention")
                            || a.type().equals("java/lang/annotation/Inherited")).forEach(result::add);
            return result;
        }
        boolean isAll = kind.equals("all elements");
        if (isAll || kind.equals("classes")) {
            result.addAll(ofClasses(hierarchy.allClasses().toList(), true).all());
        }
        if (isAll || kind.equals("fields")) {
            result.addAll(ofMembers(hierarchy.allClasses().flatMap(c -> c.getDeclaredFields().stream()).toList()).all());
        }
        if (isAll || kind.equals("methods and constructors")) {
            result.addAll(ofMembers(hierarchy.allClasses().flatMap(c -> c.getDeclaredMethods().stream()).toList()).all());
        }
        if (isAll || kind.equals("record components")) {
            result.addAll(ofComponents(hierarchy.allClasses()).all());
        }
        return result;
    }

    // ---------- the end ----------

    private void leaveOpen(String reason, Invoke place) {
        if (open.add(reason + " at " + place.getContainer())) {
            logger.warn("[annotation OPEN] {}: {}", place, reason);
        }
    }

    @Override
    public void onFinish() {
        if (values.missing() + annotations.missing() > 0) {
            logger.warn("[annotation OPEN] {} values and {} annotations are in no map: the parser is not reached",
                    values.missing(), annotations.missing());
        }
        List<String> rows = table.rows(hierarchy.allClasses().filter(c -> !c.isPhantom()
                && !ProxyClasses.isMade(c)).map(c -> c.getName().replace('.', '/')).sorted().toList());
        Path file = World.get().getOptions().getOutputDir().toPath().resolve(FILE);
        String digest;
        try {
            try (Writer writer = Files.newBufferedWriter(file, StandardCharsets.UTF_8)) {
                for (String row : rows) {
                    writer.write(row);
                    writer.write('\n'); // the same bytes on every system
                }
            }
            digest = MixerPremise.sha256(file);
        } catch (IOException e) {
            throw new UncheckedIOException(OPTION + ": cannot write " + file, e);
        }
        // a later reader compares the file with this line: rows can be cut or replaced
        if (onTypes != null) {
            logger.info("{}: {} different type annotations given", TYPES_OPTION, onTypes.size());
        }
        logger.info("{}: {} objects, {} calls answered, {} places open, {} rows with SHA-256 {} in {}", OPTION,
                objects.count(), answered.size(), open.size(), rows.size(), digest, file);
    }
}
