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
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.gson.GsonReflectGuards;
import pascal.taie.analysis.pta.gson.GsonReflectGuards2;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.classes.Reflections;
import pascal.taie.language.type.ClassType;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Stream;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

public class StringBasedModel extends InferenceModel {

    private static final Logger logger = LoggerFactory.getLogger(StringBasedModel.class);

    /**
     * Option {@code reflection-members}: model the field lookups and the
     * member arrays below (px/s115-rmp). Off keeps upstream's results.
     */
    private final boolean members;

    private final Map<JClass, Map<String, List<Obj>>> declaredFieldObjs = Maps.newMap();

    private final Map<JClass, Map<String, List<Obj>>> publicFieldObjs = Maps.newMap();

    private final Map<String, Map<JClass, List<Obj>>> memberObjsByApi = Maps.newHybridMap();

    private final Map<CSCallSite, FieldLookupSite> fieldLookupSites = Maps.newMap();

    /**
     * The lazy members (option {@code reflection-members-lazy}), or
     * {@code null} when every member object is concrete.
     */
    private final @Nullable LazyMembers lazy;

    /**
     * The parameter types the member lookups ask for; present only with
     * option {@code reflection-exact-params}.
     */
    private final @Nullable ExactParameters exactParameters;

    /**
     * The fields core reflection never returns.
     */
    private final JdkMemberFilter memberFilter;

    /**
     * The rule of option {@code reflection-record-constructors}, or
     * {@code null} when it is off.
     */
    private final @Nullable RecordConstructors recordConstructors;

    /**
     * The guards of option {@code gson-reflect-guards}, read at the start
     * of the solve, or {@code null} when the option is off or stood down.
     */
    private @Nullable GsonReflectGuards gsonGuards;

    /**
     * The guards of option {@code gson-reflect-guards-2}, read at the start
     * of the solve, or {@code null} when the option is off or stood down.
     */
    private @Nullable GsonReflectGuards2 gsonGuards2;

    /**
     * The hold of option {@code reflection-getters-model-return}, or
     * {@code null} when it is off.
     */
    private final @Nullable GetterReturnHold returnHold;

    /**
     * The filters of option {@code class-tests}, or {@code null} when it is
     * off: a class that cannot come to a lookup is not asked for its members.
     */
    private final @Nullable TestedClasses testedClasses;

    private final ArrayClassLookups arrayLookups = new ArrayClassLookups();

    private @Nullable List<JClass> annotationTypes;

    StringBasedModel(Solver solver, MetaObjHelper helper, Set<Invoke> invokesWithLog,
                     @Nullable LazyMembers lazy, @Nullable ExactParameters exactParameters,
                     JdkMemberFilter memberFilter, @Nullable RecordConstructors recordConstructors,
                     @Nullable GetterReturnHold returnHold) {
        super(solver, helper, invokesWithLog);
        members = solver.getOptions().getBoolean("reflection-members");
        this.lazy = lazy;
        this.exactParameters = exactParameters;
        this.memberFilter = memberFilter;
        this.recordConstructors = recordConstructors;
        this.returnHold = returnHold;
        testedClasses = solver.getTestedClasses();
    }

    private PointsToSet tested(Invoke invoke, PointsToSet classObjs) {
        return testedClasses == null ? classObjs : testedClasses.receiversOf(invoke, classObjs);
    }

    @Override
    public void onStart() {
        gsonGuards = solver.getGsonReflectGuards();
        gsonGuards2 = solver.getGsonReflectGuards2();
    }

    @Override
    public void onPhaseFinish() {
        if (recordConstructors != null) {
            recordConstructors.onPhaseFinish();
        }
    }

    @Override
    protected boolean mayReturn(Invoke invoke, JMethod member) {
        return exactParameters == null || exactParameters.mayReturn(invoke, member);
    }

    @Override
    public void onFinish() {
        super.onFinish();
        if (recordConstructors != null) {
            recordConstructors.tell(solver.getLeftOut());
        }
        if (exactParameters != null) {
            logger.info("Member lookups: {} members of other parameter types refused",
                    exactParameters.refused());
            Decisions.add(solver.getResult(), ExactParameters.KIND, exactParameters.decisions());
        }
    }

    /**
     * Hands out the placeholder of {@code summary} in {@code result} the
     * first time it has a member.
     */
    private void publish(Context context, Var result, MemberSummary summary) {
        if (summary.publish()) {
            solver.addVarPointsTo(context, result, summary.getObj());
        }
    }

    /**
     * Class.getField and Class.getDeclaredField of a known class and a
     * string constant name: the meta objects of the fields of that name, so
     * that Field.get and Field.set move objects (px/s115-rmp; upstream
     * creates field meta objects only from a reflection log). getField
     * resolves a public field of the class or of any supertype; every such
     * field of the name is taken, a superset of the one the JVM picks.
     */
    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.reflect.Field getField(java.lang.String)>",
            "<java.lang.Class: java.lang.reflect.Field getDeclaredField(java.lang.String)>"},
            argIndexes = {BASE, 0})
    public void classGetField(Context context, Invoke invoke,
                              PointsToSet classObjs, PointsToSet nameObjs) {
        Var result = invoke.getResult();
        if (!members || result == null || invokesWithLog.contains(invoke)) {
            return;
        }
        boolean declared = isDeclaredLookup(invoke, "getDeclaredField", "getField");
        FieldLookupSite site = fieldLookupSites.computeIfAbsent(
                csManager.getCSCallSite(context, invoke),
                k -> new FieldLookupSite(new SeenObjs(solver.makePointsToSet()),
                        new SeenObjs(solver.makePointsToSet()),
                        Sets.newLinkedSet(), Sets.newLinkedSet()));
        MemberSummary summary = lazy == null ? null
                : lazy.summary(invoke, context, helper.field, (clazz, name) ->
                        fields(clazz, declared).filter(field -> field.getName().equals(name)), true);
        // new names first, so that the new classes below meet them
        Set<String> newNames = Sets.newLinkedSet();
        for (CSObj nameObj : site.nameObjs().unseen(nameObjs,
                SeenObjs.livePointsTo(solver, context, invoke, 0))) {
            String name = CSObjs.toString(nameObj);
            if (name != null && site.names().add(name)) {
                newNames.add(name);
            }
        }
        Set<JClass> newClasses = Sets.newLinkedSet();
        PointsToSet unseen = solver.makePointsToSet();
        site.classObjs().unseen(classObjs, SeenObjs.livePointsTo(solver, context, invoke, BASE))
                .forEach(unseen::addObject);
        for (CSObj classObj : tested(invoke, unseen)) {
            JClass clazz = CSObjs.toClass(classObj);
            if (clazz != null && !site.classes().contains(clazz)) {
                newClasses.add(clazz);
            }
        }
        // the lazy classes meet every name in the summary
        if (summary != null) {
            for (String name : newNames) {
                summary.addName(name);
            }
        }
        // old classes x new names, then new classes x all names
        if (!newNames.isEmpty()) {
            for (JClass clazz : site.classes()) {
                lookUpFields(context, result, fieldObjsByName(clazz, declared), newNames);
            }
        }
        for (JClass clazz : newClasses) {
            if (summary != null && summary.isLazy(clazz)) {
                summary.addClass(clazz);
            } else {
                site.classes().add(clazz);
                lookUpFields(context, result, fieldObjsByName(clazz, declared), site.names());
            }
        }
        if (summary != null) {
            publish(context, result, summary);
        }
    }

    /**
     * The state of one getField or getDeclaredField call site in one
     * context: the class and name objects taken, and the distinct classes
     * and names among them; with lazy members, {@code classes} holds only the
     * classes taken eagerly.
     */
    private record FieldLookupSite(SeenObjs classObjs, SeenObjs nameObjs,
                                   Set<JClass> classes, Set<String> names) {
    }

    /**
     * Adds the meta objects of the fields in {@code fieldObjs} named in
     * {@code names}, walking the smaller of the two.
     */
    private void lookUpFields(Context context, Var result,
                              Map<String, List<Obj>> fieldObjs, Collection<String> names) {
        if (names.size() <= fieldObjs.size()) {
            for (String name : names) {
                addFieldObjs(context, result, fieldObjs.get(name));
            }
        } else {
            fieldObjs.forEach((name, objs) -> {
                if (names.contains(name)) {
                    addFieldObjs(context, result, objs);
                }
            });
        }
    }

    private void addFieldObjs(Context context, Var result, @Nullable List<Obj> fieldObjs) {
        if (fieldObjs != null) {
            for (Obj fieldObj : fieldObjs) {
                solver.addVarPointsTo(context, result, fieldObj);
            }
        }
    }

    /**
     * The meta objects of {@link #fields}{@code (clazz, declared)} by field
     * name, computed once per class and lookup kind.
     */
    private Map<String, List<Obj>> fieldObjsByName(JClass clazz, boolean declared) {
        Map<JClass, Map<String, List<Obj>>> cache = declared ? declaredFieldObjs : publicFieldObjs;
        Map<String, List<Obj>> byName = cache.get(clazz);
        if (byName == null) {
            Map<String, List<Obj>> computed = Maps.newHybridMap();
            fields(clazz, declared).forEach(field ->
                    computed.computeIfAbsent(field.getName(), k -> new ArrayList<>())
                            .add(helper.getMetaObj(field)));
            cache.put(clazz, computed);
            byName = computed;
        }
        return byName;
    }

    /**
     * Class.get[Declared][Methods|Constructors|Fields]() of a known class:
     * an array (one per call site and context) whose elements are the meta
     * objects of every member the call returns (px/s115-rmp; upstream
     * string-constant inference left these arrays without elements).
     */
    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.reflect.Method[] getMethods()>",
            "<java.lang.Class: java.lang.reflect.Method[] getDeclaredMethods()>",
            "<java.lang.Class: java.lang.reflect.Constructor[] getConstructors()>",
            "<java.lang.Class: java.lang.reflect.Constructor[] getDeclaredConstructors()>",
            "<java.lang.Class: java.lang.reflect.Field[] getFields()>",
            "<java.lang.Class: java.lang.reflect.Field[] getDeclaredFields()>"},
            argIndexes = {BASE})
    public void classGetMembers(Context context, Invoke invoke, PointsToSet classObjs) {
        Var result = invoke.getResult();
        if (!members || result == null || invokesWithLog.contains(invoke)) {
            return;
        }
        CSObj array = csManager.getCSObj(context, helper.getMetaObjArray(invoke));
        ArrayIndex elements = csManager.getArrayIndex(array);
        String api = invoke.getMethodRef().getName();
        MemberSummary summary = lazy == null ? null
                : lazy.summary(invoke, context, memberType(api),
                        (clazz, name) -> members(clazz, api), false);
        GetterReturnHold hold = returnHold;
        CSCallSite site = hold == null ? null : csManager.getCSCallSite(context, invoke);
        tested(invoke, classObjs).forEach(classObj -> {
            if (MetaObjHelper.isUnknownAnnotation(classObj)) {
                // complete, as for a class of the world: the call keeps its hold
                for (JClass annotation : annotationTypes()) {
                    memberObjs(annotation, api).forEach(member -> solver.addPointsTo(elements, member));
                }
                solver.addVarPointsTo(context, result, array);
                return;
            }
            JClass clazz = CSObjs.toClass(classObj);
            boolean guarded = clazz != null && gsonGuardDrops(invoke, clazz);
            if (hold != null && site != null) {
                hold.take(site, classObj, clazz, guarded);
            }
            if (clazz != null && !guarded) {
                if (summary != null && summary.isLazy(clazz)) {
                    summary.addClass(clazz);
                    if (summary.publish()) {
                        solver.addPointsTo(elements, summary.getObj());
                    }
                } else {
                    for (Obj member : memberObjs(clazz, api)) {
                        solver.addPointsTo(elements, member);
                    }
                }
                solver.addVarPointsTo(context, result, array);
            }
        });
    }

    /**
     * @return the annotation types of the world
     */
    private List<JClass> annotationTypes() {
        if (annotationTypes == null) {
            annotationTypes = solver.getHierarchy().allClasses()
                    .filter(c -> Modifier.hasAnnotation(c.getModifiers()) && !c.isPhantom())
                    .toList();
        }
        return annotationTypes;
    }

    /**
     * @return the type of the member objects of member array API {@code api}
     */
    private ClassType memberType(String api) {
        return switch (api) {
            case "getMethods", "getDeclaredMethods" -> helper.method;
            case "getConstructors", "getDeclaredConstructors" -> helper.constructor;
            case "getFields", "getDeclaredFields" -> helper.field;
            default -> throw new AnalysisException("Unexpected member API " + api);
        };
    }

    /**
     * The meta objects of {@link #members}{@code (clazz, api)}, computed once
     * per class and API, as every context of every call site asks again.
     */
    private List<Obj> memberObjs(JClass clazz, String api) {
        Map<JClass, List<Obj>> cache = memberObjsByApi.computeIfAbsent(api, k -> Maps.newMap());
        List<Obj> objs = cache.get(clazz);
        if (objs == null) {
            objs = members(clazz, api).map(helper::getMetaObj).toList();
            cache.put(clazz, objs);
        }
        return objs;
    }

    private Stream<? extends ClassMember> members(JClass clazz, String api) {
        return switch (api) {
            case "getMethods" -> Reflections.getMethods(clazz);
            case "getDeclaredMethods" -> Reflections.getDeclaredMethods(clazz);
            case "getConstructors" -> Reflections.getConstructors(clazz);
            case "getDeclaredConstructors" -> Reflections.getDeclaredConstructors(clazz);
            case "getFields" -> fields(clazz, false);
            case "getDeclaredFields" -> fields(clazz, true);
            default -> throw new AnalysisException("Unexpected member API " + api);
        };
    }

    /**
     * The fields of {@code clazz}: its declared fields, or its public
     * fields and the public fields of every supertype; without the fields
     * core reflection never returns ({@link JdkMemberFilter}).
     */
    private Stream<JField> fields(JClass clazz, boolean declared) {
        Stream<JField> fields = declared ? clazz.getDeclaredFields().stream()
                : supertypes(clazz).stream()
                        .flatMap(type -> type.getDeclaredFields().stream())
                        .filter(JField::isPublic);
        return fields.filter(field -> !memberFilter.hides(field));
    }

    /** {@code clazz} and all its superclasses and superinterfaces, transitively. */
    private static Set<JClass> supertypes(JClass clazz) {
        Set<JClass> types = Sets.newLinkedSet();
        Deque<JClass> work = new ArrayDeque<>();
        work.add(clazz);
        while (!work.isEmpty()) {
            JClass type = work.poll();
            if (types.add(type)) {
                if (type.getSuperClass() != null) {
                    work.add(type.getSuperClass());
                }
                work.addAll(type.getInterfaces());
            }
        }
        return types;
    }

    /**
     * @return whether option {@code gson-reflect-guards} lets the member
     * lookup {@code invoke} give no member of {@code clazz}
     */
    private boolean gsonGuardDrops(Invoke invoke, JClass clazz) {
        if (gsonGuards == null || !gsonGuards.drops(invoke, clazz)) {
            return false;
        }
        solver.getLeftOut().add(GsonReflectGuards.OPTION, invoke, clazz);
        return true;
    }

    private static boolean isDeclaredLookup(Invoke invoke, String declared, String inherited) {
        String name = invoke.getMethodRef().getName();
        if (name.equals(declared)) {
            return true;
        }
        if (name.equals(inherited)) {
            return false;
        }
        throw new AnalysisException("Expected [" + declared + ", " + inherited + "], given " + invoke.getMethodRef());
    }

    /**
     * The class lookups by name. {@code Class.forName(Module, String)} takes
     * the name as argument 1. Its module is ignored: the class hierarchy has
     * at most one class of a name, and the module only decides whether the
     * JVM answers that class or null, so the class is a superset within the
     * closed world, the same limit as the other overloads. Like
     * {@code forName(String, false, ClassLoader)} and {@code loadClass}, the
     * lookup does not initialize the class, and it is initialized anyway.
     * A name that may name a class whose members are not known is
     * {@link ClassObjModel}'s too.
     */
    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.Class forName(java.lang.String)>",
            "<java.lang.Class: java.lang.Class forName(java.lang.String,boolean,java.lang.ClassLoader)>",
            "<java.lang.ClassLoader: java.lang.Class loadClass(java.lang.String)>"},
            argIndexes = {0})
    @InvokeHandler(signature = FOR_NAME_OF_MODULE, argIndexes = {1})
    public void classForName(Context context, Invoke invoke, PointsToSet nameObjs) {
        if (invokesWithLog.contains(invoke)) {
            return;
        }
        nameObjs.forEach(obj ->
                classForNameKnown(context, invoke, CSObjs.toString(obj)));
    }

    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.reflect.Constructor getConstructor(java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Constructor getDeclaredConstructor(java.lang.Class[])>"},
            argIndexes = {BASE})
    public void classGetConstructor(Context context, Invoke invoke, PointsToSet classObjs) {
        if (invokesWithLog.contains(invoke)) {
            return;
        }
        Var result = invoke.getResult();
        MemberSummary summary = lazy == null || result == null ? null
                : lazy.summary(invoke, context, helper.constructor,
                        (clazz, name) -> constructors(invoke, clazz)
                                .filter(constructor -> mayReturn(invoke, constructor)), false);
        tested(invoke, classObjs).forEach(obj -> {
            JClass clazz = CSObjs.toClass(obj);
            if (clazz != null && gsonGuards2 != null && gsonGuards2.drops(invoke, clazz)) {
                solver.getLeftOut().add(GsonReflectGuards2.OPTION, invoke, clazz);
                return;
            }
            if (summary != null && clazz != null && summary.isLazy(clazz)) {
                summary.addClass(clazz);
            } else if (recordConstructors == null || clazz == null || recordConstructors.admits(
                    context, invoke, clazz, () -> classGetConstructorKnown(context, invoke, clazz))) {
                classGetConstructorKnown(context, invoke, clazz);
            }
        });
        if (summary != null) {
            publish(context, result, summary);
        }
    }

    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.reflect.Method getMethod(java.lang.String,java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Method getDeclaredMethod(java.lang.String,java.lang.Class[])>"},
            argIndexes = {BASE, 0})
    public void classGetMethod(Context context, Invoke invoke,
                               PointsToSet classObjs, PointsToSet nameObjs) {
        if (invokesWithLog.contains(invoke)) {
            return;
        }
        Var result = invoke.getResult();
        MemberSummary summary = lazy == null || result == null ? null
                : lazy.summary(invoke, context, helper.method, (clazz, name) ->
                        methods(invoke, clazz, Objects.requireNonNull(name))
                                .filter(method -> mayReturn(invoke, method)), true);
        // the names of the string constants among nameObjs, in their order, resolved once
        // for every class object (a null name is a no-op for every class)
        List<String> names = new ArrayList<>();
        nameObjs.forEach(nameObj -> {
            String name = CSObjs.toString(nameObj);
            if (name != null) {
                names.add(name);
            }
        });
        if (summary != null) {
            // the lazy classes meet every name in the summary
            names.forEach(summary::addName);
        }
        GetterReturnHold hold = returnHold != null && returnHold.covers(invoke) ? returnHold : null;
        CSCallSite site = hold == null ? null : csManager.getCSCallSite(context, invoke);
        if (hold != null && site != null) {
            hold.takeNames(site, nameObjs);
        }
        // the names to ask array classes for; null until the first of them
        List<String> arrayNames = null;
        for (CSObj classObj : tested(invoke, classObjs)) {
            boolean array = CSObjs.isArrayClass(classObj);
            if (array) {
                if (arrayNames != null) {
                    // answered with the first one; an array class releases no hold
                    continue;
                }
                arrayNames = arrayLookups.unasked(csManager.getCSCallSite(context, invoke), names);
            }
            JClass clazz = CSObjs.toClass(classObj);
            boolean guarded = clazz != null && gsonGuardDrops(invoke, clazz);
            if (hold != null && site != null) {
                hold.take(site, classObj, clazz, guarded);
            }
            if (guarded) {
                continue;
            }
            if (summary != null && clazz != null && summary.isLazy(clazz)) {
                summary.addClass(clazz);
                continue;
            }
            for (String name : array ? arrayNames : names) {
                classGetMethodKnown(context, invoke, clazz, name);
            }
        }
        if (summary != null) {
            publish(context, result, summary);
        }
    }

    /**
     * Adds what the method lookup {@code invoke} gives for {@code clazz} and
     * {@code name}, a name that no string constant holds.
     */
    void lookUpMethod(Context context, Invoke invoke, JClass clazz, String name) {
        if (!invokesWithLog.contains(invoke) && !gsonGuardDrops(invoke, clazz)) {
            classGetMethodKnown(context, invoke, clazz, name);
        }
    }

    @InvokeHandler(signature = {
            "<java.lang.reflect.Method: java.lang.Class getDeclaringClass()>"
    }, argIndexes = {BASE})
    public void methodGetDeclaringClass(Context context, Invoke invoke, PointsToSet methodObjs) {
        if (invokesWithLog.contains(invoke)) {
            return;
        }
        methodObjs.forEach(methodObj -> MemberObjs.forEachMember(context, invoke, methodObj, member -> {
            if (member instanceof JMethod jMethod && !jMethod.isConstructor()) {
                classForNameKnown(context, invoke, jMethod.getDeclaringClass().getName());
            }
        }));
    }
}
