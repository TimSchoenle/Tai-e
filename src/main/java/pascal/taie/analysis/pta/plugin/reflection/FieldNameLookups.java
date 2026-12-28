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

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.ClassType;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Objects;
import java.util.Set;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * Option {@code reflection-field-name-lookups}: a method lookup by the name
 * of a field, as a library does that calls the accessors of a record:
 * <pre>
 * Method accessor = raw.getMethod(field.getName());
 * </pre>
 * The text that {@code Field.getName} gives is no string constant of the
 * program, so the lookup finds nothing without the option. With it each such
 * call gives, in each context, one object that stands for the names of the
 * fields it is asked for. It flows as each other text does, through
 * variables, parameters and helpers. A lookup that it reaches gives, for
 * each class it asks and each of the fields that this class or a superclass
 * of it declares, the methods a lookup by the name of that field gives.
 * <p>
 * A text made out of a name (a prefix, another case) is another object and
 * gives nothing, nor does the name of a field of an unrelated class. A
 * method that may give back the text it was called on ({@code String.trim},
 * {@code String.concat} with an empty text) hands the name on, to all its
 * callers that are not told apart. The rule only adds members; the lookup stays reported as unresolved, as any
 * whose name is no constant.
 */
public final class FieldNameLookups extends AnalysisModelPlugin {

    static final String OPTION = "reflection-field-name-lookups";

    private static final Logger logger = LoggerFactory.getLogger(FieldNameLookups.class);

    private static final Descriptor NAME_DESC = () -> "FieldNameObj";

    private final StringBasedModel lookups;

    private final ClassType string;

    private final Map<CSCallSite, Names> namesOf = Maps.newMap();

    private final Map<CSCallSite, Lookup> lookupOf = Maps.newLinkedHashMap();

    FieldNameLookups(Solver solver, StringBasedModel lookups) {
        super(solver);
        this.lookups = lookups;
        this.string = Objects.requireNonNull(hierarchy.getJREClass(ClassNames.STRING)).getType();
    }

    /**
     * The fields that one call of {@code Field.getName} is asked for in one
     * context, and the lookups its object has reached.
     */
    private record Names(CSCallSite call, Set<JField> fields, Set<Lookup> reached) {

        @Override
        public boolean equals(Object o) {
            return o instanceof Names other && call.equals(other.call);
        }

        @Override
        public int hashCode() {
            return call.hashCode();
        }

        @Override
        public String toString() {
            return call.toString();
        }
    }

    /**
     * The classes and names one lookup has met in one context: each class
     * under itself and its superclasses, the names of the fields under the
     * class that declares them.
     */
    private record Lookup(Context context, Invoke invoke, Set<JClass> classes,
                          MultiMap<JClass, JClass> asked, MultiMap<JClass, String> names) {

        @Override
        public boolean equals(Object o) {
            return o instanceof Lookup other && invoke.equals(other.invoke)
                    && context.equals(other.context);
        }

        @Override
        public int hashCode() {
            return Objects.hash(context, invoke);
        }
    }

    @InvokeHandler(signature = "<java.lang.reflect.Field: java.lang.String getName()>",
            argIndexes = {BASE})
    public void fieldGetName(Context context, Invoke invoke, PointsToSet fieldObjs) {
        if (invoke.getResult() == null) {
            return;
        }
        Names names = namesOf.computeIfAbsent(csManager.getCSCallSite(context, invoke),
                call -> new Names(call, Sets.newLinkedSet(), Sets.newLinkedSet()));
        for (CSObj fieldObj : fieldObjs) {
            MemberObjs.forEachMember(context, invoke, fieldObj, member -> {
                if (member instanceof JField field && names.fields().add(field)) {
                    if (names.fields().size() == 1) {
                        Obj text = heapModel.getMockObj(NAME_DESC, names, string,
                                invoke.getContainer());
                        solver.addVarPointsTo(context, invoke.getResult(), text);
                    }
                    names.reached().forEach(lookup -> add(lookup, field));
                }
            });
        }
    }

    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.reflect.Method getMethod(java.lang.String,java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Method getDeclaredMethod(java.lang.String,java.lang.Class[])>"},
            argIndexes = {BASE, 0})
    public void classGetMethod(Context context, Invoke invoke,
                               PointsToSet classObjs, PointsToSet nameObjs) {
        CSCallSite site = csManager.getCSCallSite(context, invoke);
        for (CSObj nameObj : nameObjs) {
            if (CSObjs.hasDescriptor(nameObj, NAME_DESC)) {
                Lookup lookup = lookupOf.computeIfAbsent(site, k ->
                        new Lookup(context, invoke, Sets.newLinkedSet(),
                                Maps.newMultiMap(), Maps.newMultiMap()));
                Names names = (Names) nameObj.getObject().getAllocation();
                if (names.reached().add(lookup)) {
                    names.fields().forEach(field -> add(lookup, field));
                }
            }
        }
        // the classes count only once a name of a field is there; the name
        // then comes with all classes met so far
        Lookup lookup = lookupOf.get(site);
        if (lookup != null) {
            classObjs.forEach(classObj -> {
                JClass clazz = CSObjs.toClass(classObj);
                if (clazz != null) {
                    add(lookup, clazz);
                }
            });
        }
    }

    private void add(Lookup lookup, JField field) {
        JClass declaring = field.getDeclaringClass();
        if (lookup.names().put(declaring, field.getName())) {
            lookup.asked().get(declaring).forEach(clazz -> lookups.lookUpMethod(
                    lookup.context(), lookup.invoke(), clazz, field.getName()));
        }
    }

    private void add(Lookup lookup, JClass clazz) {
        if (lookup.classes().add(clazz)) {
            for (JClass c = clazz; c != null; c = c.getSuperClass()) {
                lookup.asked().put(c, clazz);
                lookup.names().get(c).forEach(name -> lookups.lookUpMethod(
                        lookup.context(), lookup.invoke(), clazz, name));
            }
        }
    }

    @Override
    public void onFinish() {
        logger.info("{}: {} calls of Field.getName, {} lookups reached: {}", OPTION,
                namesOf.size(), lookupOf.size(),
                lookupOf.values().stream().map(Lookup::invoke).distinct().toList());
    }
}
