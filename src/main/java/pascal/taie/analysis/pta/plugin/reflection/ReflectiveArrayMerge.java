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

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.MergedArrayClasses;
import pascal.taie.analysis.pta.core.heap.MergedArrayObjs;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;
import java.util.function.Predicate;

/**
 * Option {@code reflective-array-merge:K} (s120 fx61): an
 * {@code Array.newInstance(Class, int)} call site, in one context, makes
 * one array object per reference component class for the first K component
 * classes that reach it there; every further component class joins one
 * merged array object of the site and context ({@link MergedArrayObjs}),
 * which the call's result gets once.
 * <p>
 * Which classes are the first K does not depend on the order in which the
 * solver works: the component classes that reach a site wait until the work
 * list is empty ({@link #placeWaiting}), and are then placed in the order of
 * their names. What has reached a site at an empty work list is the same for
 * every order of the work list. Two cases are left out: a run that the time
 * limit ends (its last work list was not empty), and Android mode, whose
 * imprecise-target threshold counts the arrays of a site over all contexts,
 * in the order the contexts arrived.
 * <p>
 * The classes that keep their own arrays are
 * members of the merged object as well, once there is one: {@code getClass}
 * on it answers for every component class of the site and context. Primitive
 * components keep their own arrays. Android mode's imprecise-target threshold, which drops a site's
 * arrays beyond it, is not applied to the merged object: it only adds
 * facts there.
 * <p>
 * The merged object stands for the arrays of its member classes (each
 * class that joined it at any context of the site): it is a coarser heap
 * abstraction of the same arrays. Its element slot takes every element
 * (the slot of an {@code Object[]}), a superset of what each array's slot
 * takes; a type check passes it whenever an array of some reference
 * component passes ({@link MergedArrayObjs#admits}), so every cast,
 * parameter and return filter that keeps one of its arrays keeps it. A
 * load from it is filtered by the type of the loaded variable
 * (DefaultSolver#processArrayLoad), as a real array holds only elements of
 * its own component.
 * {@code getClass} on it at a typed copy (the only array {@code getClass}
 * the reflection model answers, {@link ArrayCopyClassSites}) gives the
 * class object of every member's array type, also of the members that join
 * later ({@link #onGetClass}), so the typed copy is made for every member.
 * With option {@code reflective-array-merge-classes} any other answered
 * {@code getClass} gives one class object for all members
 * ({@link MergedArrayClasses}).
 * <p>
 * With option {@code reflective-array-merge-alone} a site above K makes no
 * array of its own beside its merged object: each class that waits when the
 * site first exceeds K joins. The merged object answers for those arrays
 * already, as told above: whatever gets one of them gets it as well, and it
 * holds and names at least what they do. A site that exceeds K only at a
 * later empty work list has its first arrays placed already, and keeps them
 * ({@link #storeMembers} logs their number). The component {@code Object}
 * then always has its own array and is no member: an {@code Object[]} is what
 * most code makes and passes on, and a merged object that stands for it could
 * not be told from it.
 */
final class ReflectiveArrayMerge {

    static final String OPTION = "reflective-array-merge";

    static final String ALONE_OPTION = "reflective-array-merge-alone";

    private static final Logger logger = LogManager.getLogger(ReflectiveArrayMerge.class);

    /**
     * The value of the option while it is off.
     */
    private static final int OFF = -1;

    private final int threshold;

    /**
     * Whether a site above the threshold makes only its merged object.
     */
    private final boolean alone;

    private final Solver solver;

    private final CSManager csManager;

    private final MetaObjHelper helper;

    private final ArrayType objectArray;

    private final @Nullable MergedArrayClasses classes;

    /**
     * The state of each {@code Array.newInstance} call site in each context.
     */
    private final Map<CSCallSite, Site> sites = Maps.newMap();

    /**
     * The component classes that reached a site since the last empty work
     * list, with the call that brought them.
     */
    private final Map<CSCallSite, Waiting> waiting = Maps.newLinkedHashMap();

    /**
     * The members of each merged object, over every context.
     */
    private final Map<Obj, Members> members = Maps.newMap();

    /**
     * The class objects that the results of {@code getClass} calls get for
     * the members that joined since the last {@link #giveJoined}.
     */
    private final Map<CSVar, List<CSObj>> joinedClasses = Maps.newLinkedHashMap();

    private ReflectiveArrayMerge(int threshold, boolean alone, Solver solver,
                                 MetaObjHelper helper) {
        this.threshold = threshold;
        this.alone = alone;
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.helper = helper;
        this.classes = solver.getMergedArrayClasses();
        TypeSystem typeSystem = solver.getTypeSystem();
        this.objectArray = typeSystem.getArrayType(typeSystem.objectType(), 1);
    }

    /**
     * @return the merge of the option's value, or {@code null} when it is
     * off
     * @throws ConfigException if the value is below -1, or if the option is
     *                         off and {@link #ALONE_OPTION} is on
     */
    static @Nullable ReflectiveArrayMerge of(Solver solver, MetaObjHelper helper) {
        int threshold = checkedThreshold(solver.getOptions().getInt(OPTION));
        boolean alone = solver.getOptions().getBoolean(ALONE_OPTION);
        if (threshold == OFF) {
            if (alone) {
                throw new ConfigException(ALONE_OPTION + " needs " + OPTION);
            }
            return null;
        }
        return new ReflectiveArrayMerge(threshold, alone, solver, helper);
    }

    /**
     * @return {@code value}: -1 when the option is off
     * @throws ConfigException if the value is below -1
     */
    static int checkedThreshold(int value) {
        if (value < OFF) {
            throw new ConfigException(OPTION + " must be -1 or at least 0, given " + value);
        }
        return value;
    }

    /**
     * @return whether the components of {@code invoke} may merge: only
     * {@code Array.newInstance(Class, int)}, which makes arrays of one
     * dimension
     */
    static boolean covers(Invoke invoke) {
        return invoke.getInvokeExp().getArgCount() == 2
                && !(invoke.getInvokeExp().getArg(1).getType() instanceof ArrayType);
    }

    /**
     * Keeps the reference component classes of one call of the site
     * {@code invoke} in {@code context} until {@link #placeWaiting}.
     */
    void await(Context context, Invoke invoke, Collection<ReferenceType> components) {
        waiting.computeIfAbsent(csManager.getCSCallSite(context, invoke),
                        k -> new Waiting(context, invoke, Sets.newSet()))
                .components.addAll(components);
    }

    /**
     * Places the waiting component classes, to be called when the work list
     * is empty: those of a site in the order of their names.
     *
     * @return whether any waited
     */
    boolean placeWaiting(Placer placer) {
        List<Waiting> calls = List.copyOf(waiting.values());
        waiting.clear();
        for (Waiting call : calls) {
            place(call.context, call.invoke, inNameOrder(call.components),
                    component -> placer.separate(call.context, call.invoke, component),
                    arrayType -> placer.joined(call.invoke, arrayType));
        }
        if (classes != null) {
            // may bring component classes that wait for the next placing
            classes.tellNewMembers();
        }
        return !calls.isEmpty();
    }

    /**
     * An array type makes its name anew each time it is asked, so every name
     * is asked once and not at each comparison.
     */
    private static List<ReferenceType> inNameOrder(Collection<ReferenceType> components) {
        List<Named> named = new ArrayList<>(components.size());
        for (ReferenceType component : components) {
            named.add(new Named(component.getName(), component));
        }
        named.sort(Comparator.comparing(Named::name));
        List<ReferenceType> sorted = new ArrayList<>(named.size());
        for (Named one : named) {
            sorted.add(one.component);
        }
        return sorted;
    }

    /**
     * @return whether component classes wait to be placed
     */
    boolean hasWaiting() {
        return !waiting.isEmpty();
    }

    /**
     * Makes the arrays and records the targets of the placed components.
     */
    interface Placer {

        void separate(Context context, Invoke invoke, ReferenceType component);

        void joined(Invoke invoke, ArrayType arrayType);
    }

    /**
     * Places the reference component classes of one call of the site
     * {@code invoke} in {@code context}: each class the site keeps
     * separate goes to {@code separate}, which makes its own array; each
     * other class joins the merged object of the site and context.
     *
     * @param components the reference component classes of the call
     * @param separate   makes the array of one component
     * @param joined     told the array type of each component that joins instead
     *                   of making its own array
     */
    private void place(Context context, Invoke invoke, Collection<ReferenceType> components,
                       Consumer<ReferenceType> separate, Consumer<ArrayType> joined) {
        Site site = sites.computeIfAbsent(csManager.getCSCallSite(context, invoke),
                k -> new Site());
        boolean joinAll = alone && site.merged == null && exceeds(site, components);
        for (ReferenceType component : components) {
            if (isKeptApart(component)) {
                if (!site.hasObjectArray) {
                    site.hasObjectArray = true;
                    giveJoined();
                    separate.accept(component);
                }
                continue;
            }
            if (site.separate.contains(component)) {
                continue;
            }
            CSObj merged = site.merged;
            if (merged == null && !joinAll && site.separate.size() < threshold) {
                site.separate.add(component);
                separate.accept(component);
            } else {
                if (merged == null) {
                    merged = newMerged(context, invoke);
                    site.merged = merged;
                    // the separate classes are members as well: getClass on
                    // the merged object must answer for every class of the site
                    for (ReferenceType kept : site.separate) {
                        join(merged.getObject(), solver.getTypeSystem().getArrayType(kept, 1));
                    }
                }
                ArrayType arrayType = solver.getTypeSystem().getArrayType(component, 1);
                join(merged.getObject(), arrayType);
                joined.accept(arrayType);
            }
        }
        giveJoined();
    }

    /**
     * Gives each result its class objects at once: a merged array has
     * thousands of members and of results, and the solver need not hear of
     * each pair by itself.
     */
    private void giveJoined() {
        joinedClasses.forEach(solver::addObjectsTo);
        joinedClasses.clear();
    }

    /**
     * @return whether the site has more than {@link #threshold} component
     * classes with {@code components}
     */
    private boolean exceeds(Site site, Collection<ReferenceType> components) {
        long added = components.stream().distinct()
                .filter(c -> !isKeptApart(c) && !site.separate.contains(c)).count();
        return site.separate.size() + added > threshold;
    }

    private boolean isKeptApart(ReferenceType component) {
        return alone && component.equals(objectArray.elementType());
    }

    private CSObj newMerged(Context context, Invoke invoke) {
        Obj obj = solver.getHeapModel().getMockObj(MergedArrayObjs.DESC,
                invoke, objectArray, invoke.getContainer());
        // the heap context of the separate arrays (ReflectiveActionModel)
        CSObj csObj = csManager.getCSObj(context, obj);
        Var result = invoke.getResult();
        if (result != null) {
            solver.addVarPointsTo(context, result, csObj);
        }
        return csObj;
    }

    private void join(Obj merged, ArrayType arrayType) {
        Members m = members.computeIfAbsent(merged, k -> new Members());
        if (m.types.add(arrayType)) {
            Obj classObj = helper.getMetaObj(arrayType);
            for (CSVar site : m.getClassSites) {
                joinedClassesOf(site).add(objectOf(classObj));
            }
            m.boundedSites.forEach((site, given) -> {
                if (given.test(arrayType)) {
                    joinedClassesOf(site).add(classOf(merged, arrayType));
                }
            });
        }
    }

    private List<CSObj> joinedClassesOf(CSVar site) {
        return joinedClasses.computeIfAbsent(site, k -> new ArrayList<>());
    }

    /**
     * {@code getClass} at a typed copy on the merged object {@code merged}:
     * {@code result} in {@code context} gets the class object of each
     * member's array type, now and when a member joins later.
     */
    void onGetClass(Context context, Var result, Obj merged) {
        Members m = members.computeIfAbsent(merged, k -> new Members());
        CSVar site = csManager.getCSVar(context, result);
        if (m.getClassSites.add(site)) {
            List<CSObj> given = new ArrayList<>(m.types.size());
            for (ArrayType type : m.types) {
                given.add(objectOf(helper.getMetaObj(type)));
            }
            solver.addObjectsTo(site, given);
        }
    }

    /**
     * As {@link #onGetClass(Context, Var, Obj)} at a call that is no typed
     * copy: only the array types that {@code given} accepts.
     */
    void onGetClass(Context context, Var result, Obj merged, Predicate<ArrayType> given) {
        Members m = members.computeIfAbsent(merged, k -> new Members());
        CSVar site = csManager.getCSVar(context, result);
        if (m.boundedSites.putIfAbsent(site, given) == null) {
            List<CSObj> accepted = new ArrayList<>();
            for (ArrayType type : m.types) {
                if (given.test(type)) {
                    accepted.add(classOf(merged, type));
                }
            }
            solver.addObjectsTo(site, accepted);
        }
    }

    /**
     * @return the class object that {@code getClass} on {@code merged} gives
     * for its member {@code type}
     */
    private CSObj classOf(Obj merged, ArrayType type) {
        if (classes == null) {
            return objectOf(helper.getMetaObj(type));
        }
        MergedArrayClasses.Merged ofAll = classes.of(merged);
        ofAll.add(type);
        return objectOf(ofAll.obj());
    }

    private CSObj objectOf(Obj obj) {
        return csManager.getCSObj(solver.getContextSelector().getEmptyContext(), obj);
    }

    /**
     * Stores the members of the merged objects in the result of the pointer
     * analysis ({@link MergedArrayMembers}), and logs how many arrays stand
     * beside them.
     */
    void storeMembers() {
        List<Site> merging = sites.values().stream().filter(site -> site.merged != null).toList();
        logger.info("{}: {} merged arrays, {} arrays of their own beside them", OPTION,
                merging.size(), merging.stream().mapToInt(site -> site.separate.size()).sum());
        Map<Obj, Set<ArrayType>> types = Maps.newMap();
        members.forEach((merged, m) -> types.put(merged, Collections.unmodifiableSet(m.types)));
        solver.getResult().storeResult(MergedArrayMembers.KEY, Collections.unmodifiableMap(types));
        if (classes != null) {
            solver.getResult().storeResult(MergedArrayClasses.KEY, classes.members());
            MergedArrayClasses.unread().stream().sorted().forEach(asker ->
                    logger.warn("[class of merged arrays not read] {}", asker));
        }
    }

    private record Waiting(Context context, Invoke invoke, Set<ReferenceType> components) {
    }

    private record Named(String name, ReferenceType component) {
    }

    private static final class Site {

        /**
         * The reference component classes with their own array at the site.
         */
        private final Set<ReferenceType> separate = Sets.newSet();

        /**
         * With {@link #alone}: whether the site has made its {@code Object[]}.
         */
        private boolean hasObjectArray;

        /**
         * The merged object of the site, once it is above the threshold.
         */
        private @Nullable CSObj merged;
    }

    private static final class Members {

        /**
         * The array types of the members, in joining order.
         */
        private final Set<ArrayType> types = Sets.newLinkedSet();

        /**
         * The results of the typed-copy {@code getClass} calls that got the
         * object, in order.
         */
        private final Set<CSVar> getClassSites = Sets.newLinkedSet();

        /**
         * The results of the other answered {@code getClass} calls that got
         * the object, in order, each with the array types it takes.
         */
        private final Map<CSVar, Predicate<ArrayType>> boundedSites = Maps.newLinkedHashMap();
    }
}
