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
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Collection;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * Models the methods of {@code java.lang.Class} that lead from one class to
 * others, whose answers the virtual machine makes. A call on a known class
 * gives the class objects of at least the classes the JVM gives; a call on
 * the unknown class gives the unknown class. The calls that ask the unknown
 * class, or a phantom class, for its members or objects are reported
 * ({@link UnresolvedReflection}).
 * <p>
 * The bodies of {@code java.lang.Class} call these methods for all their
 * receivers at once, so the calls in them are not modelled: the methods that
 * return such an answer are modelled themselves, at their calls.
 */
public class ClassObjModel extends AnalysisModelPlugin {

    /**
     * Descriptor for the arrays that the modelled methods return.
     */
    private static final Descriptor CLASS_ARRAY_DESC = () -> "ClassArrayObj";

    /**
     * Descriptor for the object that {@code Unsafe.allocateInstance} gives
     * for a class.
     */
    private static final Descriptor ALLOCATED_DESC = () -> "UnsafeAllocatedObj";

    private final MetaObjHelper helper;

    private final Set<Invoke> invokesWithLog;

    private final UnresolvedReflection unresolved;

    private final JClass classClass;

    /**
     * The premise of option {@code reflection-client-jars} (S118-P9), or
     * {@code null} when it is off.
     */
    private final @Nullable MixerPremise mixer;

    /**
     * The answers of each method, by its name and the receiver's type.
     */
    private final Map<String, Map<Type, Set<Obj>>> answers = Maps.newHybridMap();

    /**
     * The checked calls of option {@code service-loader-providers}, or
     * {@code null} when it is off or its model stands down.
     */
    private final @Nullable ForNameGuards guards;

    ClassObjModel(Solver solver, MetaObjHelper helper, Set<Invoke> invokesWithLog,
                  UnresolvedReflection unresolved, @Nullable ForNameGuards guards) {
        super(solver);
        this.helper = helper;
        this.invokesWithLog = invokesWithLog;
        this.unresolved = unresolved;
        this.guards = guards;
        this.classClass = helper.clazz.getJClass();
        this.mixer = MixerPremise.forSolver(solver);
    }

    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.Class getSuperclass()>",
            "<java.lang.Class: java.lang.reflect.Type getGenericSuperclass()>",
            "<java.lang.Class: java.lang.Class[] getInterfaces()>",
            "<java.lang.Class: java.lang.reflect.Type[] getGenericInterfaces()>",
            "<java.lang.Class: java.lang.Class getDeclaringClass()>",
            "<java.lang.Class: java.lang.Class getEnclosingClass()>",
            "<java.lang.Class: java.lang.Class getNestHost()>",
            "<java.lang.Class: java.lang.Class[] getNestMembers()>",
            "<java.lang.Class: java.lang.Class[] getPermittedSubclasses()>",
            "<java.lang.Class: java.lang.Class[] getDeclaredClasses()>",
            "<java.lang.Class: java.lang.Class[] getClasses()>",
            "<java.lang.Class: java.lang.Class getComponentType()>",
            "<java.lang.Class: java.lang.Class componentType()>",
            "<java.lang.Class: java.lang.Class arrayType()>",
            "<java.lang.invoke.TypeDescriptor$OfField: java.lang.invoke.TypeDescriptor$OfField componentType()>",
            "<java.lang.invoke.TypeDescriptor$OfField: java.lang.invoke.TypeDescriptor$OfField arrayType()>"},
            argIndexes = {BASE})
    public void relatedClasses(Context context, Invoke invoke, PointsToSet classes) {
        Var result = invoke.getResult();
        if (result == null || isInClass(invoke)) {
            return;
        }
        String api = invoke.getMethodRef().getName();
        Type returnType = invoke.getMethodRef().getReturnType();
        for (CSObj classObj : classes) {
            Type type = CSObjs.toType(classObj);
            if (type != null) {
                answers.computeIfAbsent(api, k -> Maps.newMap())
                        .computeIfAbsent(type, t -> answer(api, t))
                        .forEach(answer -> addAnswer(context, invoke, result, returnType, answer));
            } else if (helper.isUnknownClass(classObj)) {
                addAnswer(context, invoke, result, returnType, helper.getUnknownClass());
            }
        }
    }

    /**
     * Class.forName and ClassLoader.loadClass give the unknown class, unless
     * the name is the string constant of a class of the world whose members
     * are known: any other name can be that of a class that only exists when
     * the program runs.
     */
    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.Class forName(java.lang.String)>",
            "<java.lang.Class: java.lang.Class forName(java.lang.String,boolean,java.lang.ClassLoader)>",
            "<java.lang.ClassLoader: java.lang.Class loadClass(java.lang.String)>"},
            argIndexes = {0})
    @InvokeHandler(signature = InferenceModel.FOR_NAME_OF_MODULE, argIndexes = {1})
    public void classForName(Context context, Invoke invoke, PointsToSet names) {
        if (isInClass(invoke) || invokesWithLog.contains(invoke)) {
            return;
        }
        for (CSObj name : names) {
            if (!helper.isKnownClass(CSObjs.toString(name))) {
                // option service-loader-providers: a result used only behind
                // bound.isAssignableFrom (ForNameGuards) is a bounded unknown
                JClass bound = guards == null ? null : guards.boundOf(invoke);
                if (bound == null) {
                    addUnknown(context, invoke, invoke.getMethodRef().getReturnType());
                } else {
                    addBoundedUnknown(context, invoke, invoke.getMethodRef().getReturnType(), bound);
                }
                return;
            }
        }
    }

    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.reflect.Method[] getMethods()>",
            "<java.lang.Class: java.lang.reflect.Method[] getDeclaredMethods()>",
            "<java.lang.Class: java.lang.reflect.Constructor getConstructor(java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Constructor getDeclaredConstructor(java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Constructor[] getConstructors()>",
            "<java.lang.Class: java.lang.reflect.Constructor[] getDeclaredConstructors()>",
            "<java.lang.Class: java.lang.reflect.Field[] getFields()>",
            "<java.lang.Class: java.lang.reflect.Field[] getDeclaredFields()>",
            "<java.lang.Class: java.lang.reflect.RecordComponent[] getRecordComponents()>",
            "<java.lang.Class: java.lang.Object[] getEnumConstants()>",
            "<java.lang.Class: java.lang.Object newInstance()>"},
            argIndexes = {BASE})
    public void members(Context context, Invoke invoke, PointsToSet classes) {
        reportUnknownOrPhantom(invoke, classes);
    }

    /**
     * The method or constructor around a local or anonymous class.
     */
    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.reflect.Method getEnclosingMethod()>",
            "<java.lang.Class: java.lang.reflect.Constructor getEnclosingConstructor()>"},
            argIndexes = {BASE})
    public void enclosingMember(Context context, Invoke invoke, PointsToSet classes) {
        reportUnknownOrPhantom(invoke, classes);
        Var result = invoke.getResult();
        if (result == null || invokesWithLog.contains(invoke)) {
            return;
        }
        boolean constructor = invoke.getMethodRef().getName().equals("getEnclosingConstructor");
        for (CSObj classObj : classes) {
            if (CSObjs.toType(classObj) instanceof ClassType type) {
                JMethod around = type.getJClass().getEnclosingMethod();
                if (around != null && around.isConstructor() == constructor) {
                    solver.addVarPointsTo(context, result, helper.getMetaObj(around));
                }
            }
        }
    }

    /**
     * A lookup by a name that is no string constant finds nothing.
     */
    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.reflect.Method getMethod(java.lang.String,java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Method getDeclaredMethod(java.lang.String,java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Field getField(java.lang.String)>",
            "<java.lang.Class: java.lang.reflect.Field getDeclaredField(java.lang.String)>"},
            argIndexes = {BASE, 0})
    public void namedMembers(Context context, Invoke invoke, PointsToSet classes, PointsToSet names) {
        reportUnknownOrPhantom(invoke, classes);
        if (invokesWithLog.contains(invoke)) {
            return;
        }
        for (CSObj name : names) {
            if (CSObjs.toString(name) == null) {
                unresolved.add(invoke);
                return;
            }
        }
    }

    /**
     * A phantom class has known arrays: they need no member of it.
     */
    @InvokeHandler(signature = {
            "<java.lang.reflect.Array: java.lang.Object newInstance(java.lang.Class,int)>",
            "<java.lang.reflect.Array: java.lang.Object newInstance(java.lang.Class,int[])>"},
            argIndexes = {0})
    public void arrays(Context context, Invoke invoke, PointsToSet classes) {
        reportUnknown(invoke, classes);
    }

    /**
     * {@code Unsafe.allocateInstance} gives an object of each class of its
     * argument that the JVM allocates, without running a constructor, and
     * initializes the class. One object stands for all the objects of a
     * class it allocates, at every call and in every context; its fields
     * hold what the program writes into them (no constructor ran, so a
     * field starts as null). An abstract class, an interface and a
     * primitive type give no object (InstantiationException), nor do an
     * array class and {@code java.lang.Class}: the JVM throws for both
     * (pinned on the client's JDK by the consumer's
     * UnsafeAllocateInstanceJdkTest). A call on an unknown or a phantom
     * class is reported: its objects are not known. Under option
     * {@code reflection-client-jars} (S118-P9) a call from a class outside
     * the client jars gives no object of, and initializes no, client class.
     */
    @InvokeHandler(signature = {
            "<sun.misc.Unsafe: java.lang.Object allocateInstance(java.lang.Class)>",
            "<jdk.internal.misc.Unsafe: java.lang.Object allocateInstance(java.lang.Class)>"},
            argIndexes = {0})
    public void objects(Context context, Invoke invoke, PointsToSet classes) {
        reportUnknownOrPhantom(invoke, classes);
        Var result = invoke.getResult();
        for (CSObj classObj : classes) {
            if (CSObjs.toType(classObj) instanceof ClassType type && !MetaObjHelper.isPhantom(type.getJClass())
                    && isAllocatable(type.getJClass())
                    && (mixer == null || !mixer.dropsClass(invoke, type.getJClass()))) {
                solver.initializeClass(type.getJClass());
                if (result != null) {
                    solver.addVarPointsTo(context, result,
                            heapModel.getMockObj(ALLOCATED_DESC, type, type));
                }
            }
        }
    }

    /**
     * @return whether {@code obj} is the object that
     * {@code Unsafe.allocateInstance} gives for its class
     */
    public static boolean isAllocated(Obj obj) {
        return obj instanceof MockObj mockObj && mockObj.getDescriptor().equals(ALLOCATED_DESC);
    }

    private boolean isAllocatable(JClass jclass) {
        return !jclass.isPhantom() && !jclass.isAbstract() && !jclass.isInterface()
                && !jclass.equals(classClass);
    }

    private void reportUnknown(Invoke invoke, PointsToSet classes) {
        reportIfAny(invoke, classes, helper::isUnknownClass);
    }

    /**
     * Reports a call that finds nothing of a phantom class too.
     */
    private void reportUnknownOrPhantom(Invoke invoke, PointsToSet classes) {
        reportIfAny(invoke, classes,
                classObj -> helper.isUnknownClass(classObj) || helper.isPhantomClass(classObj));
    }

    private void reportIfAny(Invoke invoke, PointsToSet classes, Predicate<CSObj> isReported) {
        if (invokesWithLog.contains(invoke)) {
            return;
        }
        for (CSObj classObj : classes) {
            if (isReported.test(classObj)) {
                unresolved.add(invoke);
                return;
            }
        }
    }

    /**
     * A modelled method can run without a call statement that names it (a
     * method reference, a reflective call, a method handle): such a call
     * is reported, and gives the unknown class if it gives a class.
     */
    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        JMethod callee = edge.getCallee().getMethod();
        if (!handlers.containsKey(callee)) {
            return;
        }
        Invoke invoke = edge.getCallSite().getCallSite();
        if (invoke.isDynamic() || !isModelled(invoke)) {
            if (givesClass(callee)) {
                addUnknown(edge.getCallSite().getContext(), invoke, callee.getReturnType());
            } else {
                unresolved.add(invoke);
            }
        }
    }

    private static boolean givesClass(JMethod callee) {
        return switch (callee.getReturnType().getName()) {
            case "java.lang.Class", "java.lang.Class[]",
                    "java.lang.reflect.Type", "java.lang.reflect.Type[]",
                    "java.lang.invoke.TypeDescriptor$OfField" -> true;
            default -> false;
        };
    }

    private boolean isModelled(Invoke invoke) {
        JMethod target = invoke.getMethodRef().resolveNullable();
        return target != null && handlers.containsKey(target);
    }

    private boolean isInClass(Invoke invoke) {
        return invoke.getContainer().getDeclaringClass().equals(classClass);
    }

    private void addUnknown(Context context, Invoke invoke, Type type) {
        unresolved.add(invoke);
        Var result = invoke.getResult();
        if (result != null) {
            addAnswer(context, invoke, result, type, helper.getUnknownClass());
        }
    }

    /**
     * Option {@code service-loader-providers}: as {@link #addUnknown}, with
     * the unknown class bounded by {@code bound} ({@link ForNameGuards}).
     */
    private void addBoundedUnknown(Context context, Invoke invoke, Type type, JClass bound) {
        unresolved.add(invoke);
        Var result = invoke.getResult();
        if (result != null) {
            addAnswer(context, invoke, result, type, helper.getBoundedUnknownClass(bound));
        }
    }

    /**
     * Adds {@code answer} to what the call gives: the class itself, or an
     * array, one per call site and context, that holds it.
     */
    private void addAnswer(Context context, Invoke invoke, Var result, Type type, Obj answer) {
        if (type instanceof ArrayType) {
            CSObj array = csManager.getCSObj(context, heapModel.getMockObj(
                    CLASS_ARRAY_DESC, invoke, type, invoke.getContainer()));
            solver.addPointsTo(csManager.getArrayIndex(array), answer);
            solver.addVarPointsTo(context, result, array);
        } else {
            solver.addVarPointsTo(context, result, answer);
        }
    }

    /**
     * @return at least the classes that method {@code api} of the class of
     * {@code type} gives, as objects
     */
    private Set<Obj> answer(String api, Type type) {
        Set<Obj> objs = Sets.newLinkedSet();
        if (type instanceof ClassType classType) {
            JClass jclass = classType.getJClass();
            if (MetaObjHelper.isPhantom(jclass)) {
                objs.add(helper.getUnknownClass());
            } else {
                addRelated(api, jclass, objs);
            }
        } else if (type instanceof ArrayType arrayType) {
            switch (api) {
                case "getSuperclass", "getGenericSuperclass" ->
                        objs.add(helper.getMetaObj(typeSystem.objectType()));
                case "getInterfaces", "getGenericInterfaces" -> {
                    objs.add(helper.getMetaObj(typeSystem.getClassType("java.lang.Cloneable")));
                    objs.add(helper.getMetaObj(typeSystem.getClassType("java.io.Serializable")));
                }
                case "getComponentType", "componentType" ->
                        objs.add(helper.getMetaObj(arrayType.elementType()));
                default -> addOfAnyType(api, type, objs);
            }
        } else {
            addOfAnyType(api, type, objs);
        }
        return objs;
    }

    private void addOfAnyType(String api, Type type, Set<Obj> objs) {
        switch (api) {
            case "getNestHost", "getNestMembers" -> objs.add(helper.getMetaObj(type));
            // an array type for each dimension would not end
            case "arrayType" -> objs.add(helper.getUnknownClass());
            default -> {
            }
        }
    }

    private void addRelated(String api, JClass jclass, Set<Obj> objs) {
        switch (api) {
            case "getSuperclass", "getGenericSuperclass" -> {
                if (!jclass.isInterface() && !jclass.getType().equals(typeSystem.objectType())) {
                    add(jclass.getSuperClass(), objs);
                }
            }
            case "getInterfaces", "getGenericInterfaces" ->
                    jclass.getInterfaces().forEach(iface -> add(iface, objs));
            case "getDeclaringClass", "getEnclosingClass" -> {
                if (jclass.hasOuterClass()) {
                    add(jclass.getOuterClass(), objs);
                }
            }
            case "getNestHost" -> add(outermost(jclass), objs);
            case "getNestMembers" -> addWithInner(outermost(jclass), objs);
            case "getPermittedSubclasses" -> {
                addAll(hierarchy.getDirectSubclassesOf(jclass), objs);
                addAll(hierarchy.getDirectSubinterfacesOf(jclass), objs);
                // a class made by Proxy is never a permitted one
                addAll(hierarchy.getDirectImplementorsOf(jclass).stream()
                        .filter(c -> !ProxyClasses.isMade(c)).toList(), objs);
            }
            case "getDeclaredClasses" -> addAll(hierarchy.getDirectInnerClassesOf(jclass), objs);
            case "getClasses" -> {
                for (JClass c = jclass; c != null; c = c.getSuperClass()) {
                    addAll(hierarchy.getDirectInnerClassesOf(c), objs);
                }
            }
            case "getComponentType", "componentType" -> {
            }
            case "arrayType" -> objs.add(helper.getUnknownClass());
            default -> throw new AnalysisException("Unexpected API " + api);
        }
    }

    private void addWithInner(JClass jclass, Set<Obj> objs) {
        add(jclass, objs);
        hierarchy.getDirectInnerClassesOf(jclass).forEach(inner -> addWithInner(inner, objs));
    }

    private static JClass outermost(JClass jclass) {
        JClass outermost = jclass;
        while (outermost.hasOuterClass() && outermost.getOuterClass() != null) {
            outermost = outermost.getOuterClass();
        }
        return outermost;
    }

    private void addAll(Collection<JClass> classes, Set<Obj> objs) {
        classes.forEach(c -> add(c, objs));
    }

    /**
     * @param jclass null if the class is missing
     */
    private void add(@Nullable JClass jclass, Set<Obj> objs) {
        objs.add(jclass == null ? helper.getUnknownClass() : helper.getMetaObj(jclass));
    }
}
