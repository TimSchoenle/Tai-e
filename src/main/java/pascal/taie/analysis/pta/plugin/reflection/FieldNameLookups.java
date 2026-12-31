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
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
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
 * callers that are not told apart. Where the analysis has a call edge to
 * {@code getName} from a call that does not name it (a method reference,
 * {@code Method.invoke}), the call stands for the names of all fields that any
 * call is asked for. A method handle that is looked up and called gives no such
 * edge: its lookup is only reported.
 * <p>
 * The rule only adds members; the lookup stays reported as unresolved, as any
 * whose name is no constant. A lookup of a method or a field that no name or
 * no class reaches at all is reported too, as is one that an unknown name or
 * class reaches beside a known one ({@link ClassObjModel} reports the names).
 * Not seen: beside a known one, a source that gives no object at all, such as
 * the name of a method.
 */
public final class FieldNameLookups extends AnalysisModelPlugin {

    static final String OPTION = "reflection-field-name-lookups";

    private static final Logger logger = LoggerFactory.getLogger(FieldNameLookups.class);

    private static final Descriptor NAME_DESC = () -> "FieldNameObj";

    private static final Set<String> LOOKUPS = Set.of(
            "<java.lang.Class: java.lang.reflect.Method getMethod(java.lang.String,java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Method getDeclaredMethod(java.lang.String,java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Field getField(java.lang.String)>",
            "<java.lang.Class: java.lang.reflect.Field getDeclaredField(java.lang.String)>");

    private final StringBasedModel lookups;

    private final UnresolvedReflection unresolved;

    private final ClassType string;

    private final JMethod getName;

    /**
     * The calls that do not name {@code Field.getName}, under the variable
     * that holds the fields asked for.
     */
    private final MultiMap<CSVar, CSCallSite> indirect = Maps.newMultiMap();

    /**
     * The {@link #LOOKUPS} in each reachable method, without a context.
     */
    private final MultiMap<JMethod, Invoke> lookupsIn = Maps.newMultiMap();

    /**
     * The {@link #LOOKUPS} of the reachable methods.
     */
    private final Set<CSCallSite> reachable = Sets.newLinkedSet();

    private final Map<CSCallSite, Names> namesOf = Maps.newMap();

    private final Map<CSCallSite, Lookup> lookupOf = Maps.newLinkedHashMap();

    FieldNameLookups(Solver solver, StringBasedModel lookups, UnresolvedReflection unresolved) {
        super(solver);
        this.lookups = lookups;
        this.unresolved = unresolved;
        this.getName = Objects.requireNonNull(hierarchy.getJREMethod(
                "<java.lang.reflect.Field: java.lang.String getName()>"));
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

    @InvokeHandler(signature = {
            "<java.lang.reflect.Field: java.lang.String getName()>",
            "<java.lang.reflect.Member: java.lang.String getName()>"},
            argIndexes = {BASE})
    public void fieldGetName(Context context, Invoke invoke, PointsToSet fieldObjs) {
        addNames(context, invoke, fieldObjs);
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (!edge.getCallee().getMethod().equals(getName)) {
            return;
        }
        CSCallSite call = edge.getCallSite();
        JMethod named = call.getCallSite().isDynamic() ? null
                : call.getCallSite().getMethodRef().resolveNullable();
        if (named != null && handlers.containsKey(named)) {
            return;
        }
        CSVar fields = csManager.getCSVar(edge.getCallee().getContext(),
                Objects.requireNonNull(getName.getIR().getThis()));
        if (indirect.put(fields, call)) {
            addNames(call.getContext(), call.getCallSite(), solver.getPointsToSetOf(fields));
        }
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        super.onNewPointsToSet(csVar, pts);
        indirect.get(csVar).forEach(call ->
                addNames(call.getContext(), call.getCallSite(), pts));
    }

    @Override
    public void onNewStmt(Stmt stmt, JMethod container) {
        super.onNewStmt(stmt, container);
        if (stmt instanceof Invoke invoke && !invoke.isDynamic()) {
            JMethod target = invoke.getMethodRef().resolveNullable();
            if (target != null && LOOKUPS.contains(target.getSignature())) {
                lookupsIn.put(container, invoke);
            }
        }
    }

    /**
     * Comes after {@link #onNewStmt} of all statements of the method.
     */
    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        lookupsIn.get(csMethod.getMethod()).forEach(invoke ->
                reachable.add(csManager.getCSCallSite(csMethod.getContext(), invoke)));
    }

    private void addNames(Context context, Invoke invoke, PointsToSet fieldObjs) {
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
        for (CSCallSite call : reachable) {
            PointsToSet classes = pointsTo(call, BASE);
            if (pointsTo(call, 0).isEmpty() || classes.isEmpty()
                    || classes.objects().anyMatch(obj -> CSObjs.toTypeOrArray(obj) == null)) {
                unresolved.add(call.getCallSite());
            }
        }
        logger.info("{}: {} calls of Field.getName, {} lookups reached: {}", OPTION,
                namesOf.size(), lookupOf.size(),
                lookupOf.values().stream().map(Lookup::invoke).distinct().toList());
    }

    private PointsToSet pointsTo(CSCallSite call, int index) {
        return solver.getPointsToSetOf(csManager.getCSVar(call.getContext(),
                InvokeUtils.getVar(call.getCallSite(), index)));
    }
}
