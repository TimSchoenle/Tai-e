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
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.ArrayAccess;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Option {@code proxy-classes}: the objects that
 * {@code Proxy.newProxyInstance(loader, interfaces, handler)} gives. The JVM
 * makes their class at run time, so that the analysis has no body for it, and
 * every call on such an object would be lost.
 * <p>
 * The call gets an object of a made class ({@link ProxyClasses}) whose field
 * {@code h} holds the handler; everything else follows from the bodies of
 * that class. The interfaces are read from the code that makes the array: of
 * a constant length, each element stored once, and the array used only by the
 * call. Then every combination of classes that arrive in the elements has a
 * class of its own. A class that arrives later adds combinations and changes
 * none, so the result does not depend on the order of the solve, as long as no
 * call has more than {@value #MOST} combinations (which is an open row).
 * <p>
 * With option {@code class-tests} a class arrives only if it passes the tests
 * that stand before the call on every path ({@link ClassTests}): a parameter
 * that is never assigned holds the same class in the array and in the test.
 * <p>
 * What the rule does not cover is in the result ({@link ProxyPlaces}) and
 * logged: an array of another shape, an element that holds an unknown class
 * or none, more than {@value #MOST} combinations, a call of
 * {@code newProxyInstance} by reflection or through a function, a lookup of a
 * {@code MethodHandle} to it by its constant name or by its {@code Method},
 * and every call of the methods {@link #WITHOUT_RULE}. An interface that the class loader of the
 * call would not find gets its class nevertheless. Not seen: such a lookup
 * whose name is no constant or whose {@code Method} is unknown, as the calls through any handle that this
 * analysis does not follow.
 */
final class ProxyModel implements Plugin {

    static final String OPTION = "proxy-classes";

    private static final Logger logger = LoggerFactory.getLogger(ProxyModel.class);

    private static final Descriptor PROXY_DESC = () -> "ProxyObj";

    private static final String NEW_PROXY_INSTANCE = "<" + ProxyClasses.PROXY
            + ": java.lang.Object newProxyInstance(java.lang.ClassLoader,java.lang.Class[],"
            + "java.lang.reflect.InvocationHandler)>";

    private static final String HANDLE = "a handle to newProxyInstance";

    private static final String LOOKUP = "java.lang.invoke.MethodHandles$Lookup";

    /**
     * Other ways to a class made at run time that implements given
     * interfaces, or to a default method of one.
     */
    static final List<String> WITHOUT_RULE = List.of(
            "<" + ProxyClasses.PROXY + ": java.lang.Class getProxyClass("
                    + "java.lang.ClassLoader,java.lang.Class[])>",
            "<java.lang.reflect.InvocationHandler: java.lang.Object invokeDefault("
                    + "java.lang.Object,java.lang.reflect.Method,java.lang.Object[])>",
            "<java.lang.invoke.MethodHandleProxies: java.lang.Object asInterfaceInstance("
                    + "java.lang.Class,java.lang.invoke.MethodHandle)>");

    /**
     * The most combinations of interfaces of one call in one context.
     */
    private static final int MOST = 10_000;

    private final Solver solver;

    private final CSManager csManager;

    private final MetaObjHelper helper;

    private final ProxyClasses classes;

    private final JMethod newProxyInstance;

    private final JField handlerField;

    private final @Nullable ClassTests tests;

    private final Set<JMethod> withoutRule = Sets.newSet();

    /**
     * The variables stored into the array of each call, or an empty list if
     * the array has no fixed shape.
     */
    private final Map<Invoke, List<Var>> shapes = Maps.newMap();

    private final Set<CSCallSite> calls = Sets.newLinkedSet();

    /**
     * The reached calls of {@code Lookup.unreflect}.
     */
    private final Set<Invoke> unreflects = Sets.newLinkedSet();

    /**
     * The calls that wait for the classes of a variable.
     */
    private final Map<CSVar, List<Call>> waiting = Maps.newMap();

    private final List<Call> found = new ArrayList<>();

    private final Map<JClass, ProxyPlaces.ProxyClass> made = Maps.newLinkedHashMap();

    private final Set<ProxyPlaces.Row> rows = Sets.newLinkedSet();

    /**
     * A reached call whose array has a fixed shape.
     *
     * @param passed   the tests that the class in each element has passed
     * @param elements the classes that have arrived in each element
     */
    private record Call(CSCallSite site, List<CSVar> sources, List<Set<ClassTest>> passed,
                        List<Set<JClass>> elements, Set<List<JClass>> combinations) {
    }

    private ProxyModel(Solver solver, MetaObjHelper helper, JMethod newProxyInstance,
                       JField handlerField, @Nullable ClassTests tests) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.helper = helper;
        this.classes = new ProxyClasses(solver.getHierarchy(), solver.getTypeSystem());
        this.newProxyInstance = newProxyInstance;
        this.handlerField = handlerField;
        this.tests = tests;
        for (String signature : WITHOUT_RULE) {
            JMethod method = solver.getHierarchy().getMethod(signature);
            if (method != null) {
                withoutRule.add(method);
            } else {
                logger.info("{}: this JDK has no {}", OPTION, signature);
            }
        }
    }

    /**
     * @param tests the tests of a class that count, or null for none
     * @throws IllegalStateException if the JDK of the world has no such
     *                               method or field
     */
    static ProxyModel of(Solver solver, MetaObjHelper helper, @Nullable ClassTests tests) {
        JMethod method = solver.getHierarchy().getMethod(NEW_PROXY_INSTANCE);
        JField field = solver.getHierarchy().getField("<" + ProxyClasses.PROXY
                + ": java.lang.reflect.InvocationHandler h>");
        if (method == null || field == null) {
            throw new IllegalStateException(OPTION + ": no " + NEW_PROXY_INSTANCE
                    + " or no field h in this JDK");
        }
        return new ProxyModel(solver, helper, method, field, tests);
    }

    @Override
    public void onNewMethod(JMethod method) {
        method.getIR().invokes(false).forEach(invoke -> {
            MethodRef called = invoke.getMethodRef();
            if (!called.getDeclaringClass().getName().equals(LOOKUP)) {
                return;
            }
            if (called.getName().equals("unreflect")) {
                unreflects.add(invoke);
            } else if (called.getName().equals("findStatic")
                    && invoke.getInvokeExp().getArg(1).isConst()
                    && invoke.getInvokeExp().getArg(1).getConstValue() instanceof StringLiteral name
                    && name.getString().equals(newProxyInstance.getName())) {
                open(invoke, HANDLE);
            }
        });
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        JMethod callee = edge.getCallee().getMethod();
        CSCallSite site = edge.getCallSite();
        if (withoutRule.contains(callee)) {
            open(site.getCallSite(), "no rule for " + callee);
        } else if (callee.equals(newProxyInstance)) {
            if (edge.getKind() == CallKind.OTHER) {
                open(site.getCallSite(), "called by reflection or through a function");
            } else if (calls.add(site)) {
                watch(site);
            }
        }
    }

    private void watch(CSCallSite site) {
        Invoke invoke = site.getCallSite();
        List<Var> elements = shapes.computeIfAbsent(invoke, ProxyModel::elementsOf);
        if (elements.isEmpty()) {
            open(invoke, "the array of interfaces has no fixed shape");
            return;
        }
        Context context = site.getContext();
        List<CSVar> sources = elements.stream().map(v -> csManager.getCSVar(context, v)).toList();
        List<Set<ClassTest>> passed = elements.stream().map(v -> tests == null
                ? Set.<ClassTest>of() : tests.passedByParamBefore(invoke, v)).toList();
        Call call = new Call(site, sources, passed,
                elements.stream().map(v -> Sets.<JClass>newLinkedSet()).toList(), Sets.newSet());
        found.add(call);
        for (CSVar source : sources.stream().distinct().toList()) {
            waiting.computeIfAbsent(source, v -> new ArrayList<>()).add(call);
            PointsToSet known = source.getPointsToSet();
            if (known != null) {
                arrive(call, source, known);
            }
        }
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        List<Call> here = waiting.get(csVar);
        if (here != null) {
            here.forEach(call -> arrive(call, csVar, pts));
        }
    }

    private void arrive(Call call, CSVar source, PointsToSet pts) {
        Invoke invoke = call.site().getCallSite();
        List<JClass> interfaces = new ArrayList<>();
        for (CSObj object : pts) {
            Type type = CSObjs.toTypeOrArray(object); // any array is refused
            JClass jclass = CSObjs.toClass(object);
            if (type == null) {
                open(invoke, "an unknown class");
            } else if (jclass == null || !type.equals(jclass.getType())) {
                rows.add(new ProxyPlaces.Row(invoke, ProxyPlaces.Kind.REFUSED,
                        type + " is not an interface"));
            } else if (jclass.isPhantom()) {
                open(invoke, "missing class " + type);
            } else {
                interfaces.add(jclass);
            }
        }
        boolean isNew = false;
        for (int i = 0; i < call.sources().size(); i++) {
            if (call.sources().get(i).equals(source)) {
                Set<ClassTest> passed = call.passed().get(i);
                isNew |= call.elements().get(i).addAll(interfaces.stream()
                        .filter(c -> passed.stream().allMatch(test -> test.passes(c.getType()))).toList());
            }
        }
        if (isNew) {
            long count = call.elements().stream().mapToLong(Set::size)
                    .reduce(1, (a, b) -> Math.min(a * b, MOST + 1L));
            if (count > MOST) {
                open(invoke, "more than " + MOST + " combinations of interfaces");
            } else {
                combine(call, new ArrayList<>());
            }
        }
    }

    private void combine(Call call, List<JClass> chosen) {
        if (chosen.size() == call.elements().size()) {
            List<JClass> interfaces = List.copyOf(chosen);
            if (call.combinations().add(interfaces)) {
                make(call.site(), interfaces);
            }
            return;
        }
        for (JClass each : List.copyOf(call.elements().get(chosen.size()))) {
            chosen.add(each);
            combine(call, chosen);
            chosen.remove(chosen.size() - 1);
        }
    }

    private void make(CSCallSite site, List<JClass> interfaces) {
        Invoke invoke = site.getCallSite();
        ProxyClasses.Made result = use(interfaces);
        if (result.type() == null) {
            rows.add(new ProxyPlaces.Row(invoke, ProxyPlaces.Kind.REFUSED, result.refusal()));
            return;
        }
        JClass type = result.type().getJClass();
        rows.add(new ProxyPlaces.Row(invoke, ProxyPlaces.Kind.MADE, type.getName()));
        Obj object = solver.getHeapModel().getMockObj(
                PROXY_DESC, invoke, result.type(), invoke.getContainer());
        Context context = site.getContext();
        CSMethod container = csManager.getCSMethod(context, invoke.getContainer());
        CSObj csObject = csManager.getCSObj(
                solver.getContextSelector().selectHeapContext(container, object), object);
        solver.addPFGEdge(csManager.getCSVar(context, invoke.getInvokeExp().getArg(2)),
                csManager.getInstanceField(csObject, handlerField), FlowKind.INSTANCE_STORE);
        Var variable = invoke.getResult();
        if (variable != null) {
            solver.addVarPointsTo(context, variable, csObject);
        }
    }

    /**
     * Makes the class of these interfaces ready for objects of it.
     *
     * @return the class, or why the JVM makes none
     */
    ProxyClasses.Made use(List<JClass> interfaces) {
        ProxyClasses.Made result = classes.of(interfaces);
        if (result.type() != null && !made.containsKey(result.type().getJClass())) {
            JClass type = result.type().getJClass();
            made.put(type, new ProxyPlaces.ProxyClass(type, interfaces, result.methods()));
            solver.initializeClass(type);
            result.methods().forEach((field, method) -> solver.addPointsTo(
                    csManager.getStaticField(field), helper.getMetaObj(method)));
        }
        return result;
    }

    /**
     * @return where the handler of the proxy {@code object} lies
     */
    Pointer handlerOf(CSObj object) {
        return csManager.getInstanceField(object, handlerField);
    }

    private void open(Invoke place, String reason) {
        rows.add(new ProxyPlaces.Row(place, ProxyPlaces.Kind.OPEN, reason));
    }

    @Override
    public void onFinish() {
        for (Call call : found) {
            if (call.elements().stream().anyMatch(Set::isEmpty)) {
                open(call.site().getCallSite(), "no interface arrives in context "
                        + call.site().getContext());
            }
        }
        for (Invoke invoke : unreflects) {
            Var method = invoke.getInvokeExp().getArg(0);
            if (csManager.getCSVarsOf(method).stream()
                    .flatMap(v -> v.objects())
                    .anyMatch(o -> newProxyInstance.equals(CSObjs.toMethod(o)))) {
                open(invoke, HANDLE);
            }
        }
        List<ProxyPlaces.Row> sorted = rows.stream()
                .sorted(Comparator.comparing((ProxyPlaces.Row r) -> r.place().toString())
                        .thenComparing(ProxyPlaces.Row::kind)
                        .thenComparing(ProxyPlaces.Row::detail)).toList();
        solver.getResult().storeResult(ProxyPlaces.KEY, new ProxyPlaces(
                made.values().stream().sorted(Comparator.comparing(c -> c.type().getName())).toList(),
                sorted));
        logger.info("{}: {} classes, {} calls", OPTION, made.size(), calls.size());
        sorted.stream().filter(r -> r.kind() != ProxyPlaces.Kind.MADE).forEach(r ->
                logger.warn("[proxy {}] {}: {}", r.kind(), r.place(), r.detail()));
    }

    /**
     * @return the variable stored into each element of the array of
     * interfaces, or an empty list if the array is not made in this method
     * with a constant length, is used otherwise than by the call and one
     * store for each element, or is empty
     */
    static List<Var> elementsOf(Invoke call) {
        Var array = call.getInvokeExp().getArg(1);
        Var length = null;
        List<StoreArray> stores = new ArrayList<>();
        for (Stmt stmt : call.getContainer().getIR()) {
            if (stmt instanceof DefinitionStmt<?, ?> definition && array.equals(definition.getLValue())) {
                if (length != null || !(stmt instanceof New made)
                        || !(made.getRValue() instanceof NewArray newArray)) {
                    return List.of();
                }
                length = newArray.getLength();
            } else if (stmt instanceof StoreArray store && store.getArrayAccess().getBase().equals(array)
                    && !store.getRValue().equals(array)) {
                stores.add(store);
            } else if (stmt != call && uses(stmt, array)) {
                return List.of();
            }
        }
        Integer size = length == null ? null : constantOf(length);
        if (size == null || size != stores.size()) {
            return List.of();
        }
        Var[] elements = new Var[size];
        for (StoreArray store : stores) {
            ArrayAccess access = store.getArrayAccess();
            Integer index = constantOf(access.getIndex());
            if (index == null || index < 0 || index >= size || elements[index] != null) {
                return List.of();
            }
            elements[index] = store.getRValue();
        }
        return Arrays.asList(elements);
    }

    private static boolean uses(Stmt stmt, Var var) {
        return stmt.getUses().contains(var);
    }

    private static @Nullable Integer constantOf(Var var) {
        return var.isConst() && var.getConstValue() instanceof IntLiteral literal
                ? literal.getValue() : null;
    }
}
