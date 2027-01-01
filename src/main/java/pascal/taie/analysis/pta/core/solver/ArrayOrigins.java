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

package pascal.taie.analysis.pta.core.solver;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.StaticField;
import pascal.taie.analysis.pta.plugin.invokedynamic.LambdaCallEdge;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.BiFunction;
import java.util.stream.Collectors;

/**
 * Whether a variable may hold an array at run time that the analysis does
 * not know (for {@link ArrayReturnTypes}). The walk goes back from the
 * variable over what may assign it. A way ends well at a {@code new}, a
 * constant or {@code null}. It goes on at copies, casts, the arguments of the
 * callers, the values stored into a field, the returns of the called bodies,
 * and where an array has the class of another one of the same body. Everything
 * else is open: an element of an array, a body the analysis does not read or
 * a plugin answers, a call by reflection, a class from elsewhere for
 * {@code Array.newInstance}, a call without a target, a field that something
 * else than a variable is stored into, and a field that reading a serialized
 * object may fill ({@link #isReadFromStream}).
 * <p>
 * A way is left where the declared types on it admit no common object, as no
 * array comes that way.
 * <p>
 * The values stored into fields are those the solver connects
 * ({@link #edgeAdded}), so a store of a plugin is seen like one of a
 * statement. Not seen: an object that a plugin puts into a field without an
 * edge; the analysis knows that one. Not seen either is an unknown array for
 * which the solver has no edge and no call: one stored into a field of a base
 * that holds no object, one that a virtual call gets from an unknown receiver
 * while other receivers are known, and one stored by a setter method handle or
 * a plain {@code Unsafe.putReference}. Such an array is missing in the result
 * without {@link ArrayReturnTypes}, too.
 * <p>
 * Each walk ends, as it asks every {@link Asked} once and there are finitely
 * many. The places are the fields and the variables in the contexts the solve
 * has made. The bounds are types that the program declares ({@link #narrowed}
 * gives back one of its two arguments, never a new type) and those made from
 * them for the class of an array. Only these could grow without end, where a
 * loop takes {@code c = c.getComponentType()}: each step back adds a
 * dimension. So a class that may belong to arrays of more than
 * {@value #MAX_CLASS_DIMENSIONS} dimensions is open. The number is a choice
 * of this class: no body takes that many steps one after the other, so only a
 * loop comes there, and a higher number would cost steps and show nothing
 * more.
 */
final class ArrayOrigins {

    private static final int MAX_CLASS_DIMENSIONS = 16;

    private static final String CLONE = "<java.lang.Object: java.lang.Object clone()>";

    private static final String GET_CLASS = "<java.lang.Object: java.lang.Class getClass()>";

    private static final Set<String> COMPONENT = Set.of(
            "<java.lang.Class: java.lang.Class getComponentType()>",
            "<java.lang.Class: java.lang.Class componentType()>");

    private static final Set<String> COPIES = Set.of(
            "<java.util.Arrays: java.lang.Object[] copyOf(java.lang.Object[],int)>",
            "<java.util.Arrays: java.lang.Object[] copyOfRange(java.lang.Object[],int,int)>");

    private static final String NEW_ARRAY =
            "<java.lang.reflect.Array: java.lang.Object newInstance(java.lang.Class,int)>";

    /** Makes the objects that a stream gives; without it in reach no stream is read. */
    private static final String READS_OBJECT =
            "<java.io.ObjectInputStream: java.lang.Object readOrdinaryObject(boolean)>";

    private static final Set<String> READS_FIELDS = Set.of("defaultReadObject", "readFields");

    /**
     * A place on the way back.
     *
     * @param place   a {@link CSVar} or a {@link JField}
     * @param bound   the narrowest type declared on the way so far; for a
     *                class that of the arrays with elements of this class
     * @param isClass whether the place holds a class, not the array
     */
    private record Asked(Object place, Type bound, boolean isClass) {
    }

    private final Solver solver;

    private final CSManager csManager;

    private final TypeSystem typeSystem;

    private final ArrayReturnBodies bodies;

    /** The array type by call where it is a constant, null where not. */
    private final BiFunction<Invoke, JMethod, @Nullable ArrayType> constantType;

    private final boolean onlyApp;

    private final Type object;

    private final Map<JMethod, Map<Var, List<Stmt>>> definitions = Maps.newMap();

    /** The variables whose values are stored into a field. */
    private final Map<JField, Set<Var>> stored = Maps.newMap();

    /** The fields into which something else than the value of a variable comes. */
    private final Set<JField> storedOtherwise = Sets.newSet();

    private final Map<JField, Boolean> readFromStream = Maps.newMap();

    /** What the walks since {@link #reset} have shown to be known. */
    private final Set<Asked> known = Sets.newSet();

    /** The places from which a walk since {@link #reset} came to an open one. */
    private final Set<Asked> open = Sets.newSet();

    private int walks;

    private long visited;

    private long nanos;

    private Set<CSMethod> entries = Set.of();

    private boolean readsStreams;

    ArrayOrigins(Solver solver, ArrayReturnBodies bodies,
                 BiFunction<Invoke, JMethod, @Nullable ArrayType> constantType) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.typeSystem = solver.getTypeSystem();
        this.bodies = bodies;
        this.constantType = constantType;
        this.onlyApp = solver.getOptions().getBoolean("only-app");
        this.object = typeSystem.objectType();
    }

    /**
     * Takes an edge that is new in the pointer flow graph.
     */
    void edgeAdded(PointerFlowEdge edge) {
        Pointer target = edge.target();
        JField field = target instanceof InstanceField instance ? instance.getField()
                : target instanceof StaticField fixed ? fixed.getField() : null;
        if (field != null && admitsArray(field.getType())) {
            if (edge.source() instanceof CSVar from) {
                stored.computeIfAbsent(field, f -> Sets.newHybridSet()).add(from.getVar());
            } else {
                storedOtherwise.add(field);
            }
        }
    }

    private boolean admitsArray(Type type) {
        return type instanceof ArrayType array ? array.elementType() instanceof ReferenceType
                : typeSystem.isSubtype(type, typeSystem.getArrayType(object, 1));
    }

    /**
     * Forgets what earlier walks have shown, as the solve has gone on.
     */
    void reset() {
        known.clear();
        open.clear();
        entries = solver.getCallGraph().entryMethods().collect(Collectors.toUnmodifiableSet());
        JMethod reads = solver.getHierarchy().getJREMethod(READS_OBJECT);
        readsStreams = readsStreams || reads == null
                || solver.getCallGraph().reachableMethods().anyMatch(m -> m.getMethod() == reads);
    }

    /**
     * @return whether {@code variable} may hold an array the analysis does
     * not know
     */
    boolean isOpen(CSVar variable) {
        long start = System.nanoTime();
        Walk walk = new Walk();
        walk.to(variable, variable.getVar().getType(), false);
        boolean isOpen = walk.meetsOpenPlace();
        if (isOpen) {
            open.addAll(walk.wayToOpenPlace());
        } else {
            known.addAll(walk.seen.keySet());
        }
        walks++;
        visited += walk.seen.size();
        nanos += System.nanoTime() - start;
        return isOpen;
    }

    /**
     * @return what the walks have cost, for the log
     */
    String cost() {
        return walks + " walks, " + visited + " places visited, " + nanos / 1_000_000 + " ms";
    }

    private final class Walk {

        /** The places met, each with the one it was first met from. */
        private final Map<Asked, Optional<Asked>> seen = Maps.newMap();

        private final Deque<Asked> work = new ArrayDeque<>();

        /** The place whose assignments are looked at, none at the start. */
        private Optional<Asked> current = Optional.empty();

        private boolean isOpen;

        private void to(Object place, Type bound, boolean isClass) {
            Asked asked = new Asked(place, bound, isClass);
            if (open.contains(asked)) {
                isOpen = true;
            } else if (!known.contains(asked) && seen.putIfAbsent(asked, current) == null) {
                work.add(asked);
            }
        }

        private void to(Context context, Var var, Type bound, boolean isClass) {
            if (!var.isConst()) {
                to(csManager.getCSVar(context, var), bound, isClass);
            }
        }

        /**
         * @param arrays the type of the arrays with elements of the class
         */
        private void toClass(Context context, Var var, Type arrays) {
            if (arrays instanceof ArrayType array && array.dimensions() > MAX_CLASS_DIMENSIONS) {
                isOpen = true;
            } else {
                to(context, var, arrays, true);
            }
        }

        private boolean meetsOpenPlace() {
            while (!isOpen && !work.isEmpty()) {
                Asked next = work.poll();
                current = Optional.of(next);
                if (next.place() instanceof JField field) {
                    field(field, next.bound());
                } else {
                    variable((CSVar) next.place(), next.bound(), next.isClass());
                }
            }
            return isOpen;
        }

        /**
         * @return the place where the walk ended and those on the way to it;
         * the others that it met are not shown to be open
         */
        private List<Asked> wayToOpenPlace() {
            List<Asked> way = new ArrayList<>();
            for (Optional<Asked> at = current; at.isPresent(); at = seen.get(at.get())) {
                way.add(at.get());
            }
            return way;
        }

        private void field(JField field, Type before) {
            Type bound = narrowed(before, field.getType());
            if (bound == null) {
                return;
            }
            Set<Var> values = stored.getOrDefault(field, Set.of());
            if (values.isEmpty() || storedOtherwise.contains(field)
                    || readsStreams && readFromStream.computeIfAbsent(field,
                            ArrayOrigins.this::isReadFromStream)) {
                isOpen = true;
                return;
            }
            values.forEach(value ->
                    csManager.getCSVarsOf(value).forEach(one -> to(one, bound, false)));
        }

        private void variable(CSVar csVar, Type bound, boolean isClass) {
            Var var = csVar.getVar();
            JMethod method = var.getMethod();
            int parameter = method.getIR().getParams().indexOf(var);
            List<Stmt> assigned = definitionsOf(method).getOrDefault(var, List.of());
            if (isClass && parameter >= 0 || assigned.isEmpty() && parameter < 0) {
                isOpen = true;
                return;
            }
            if (parameter >= 0) {
                Type passed = narrowed(bound, method.getParamType(parameter));
                if (passed != null) {
                    parameter(csManager.getCSMethod(csVar.getContext(), method), parameter, passed);
                }
            }
            for (Stmt stmt : assigned) {
                value(stmt, csVar.getContext(), bound, isClass);
            }
        }

        private void parameter(CSMethod method, int parameter, Type bound) {
            List<Edge<CSCallSite, CSMethod>> edges = solver.getCallGraph().edgesInTo(method).toList();
            if (edges.isEmpty() || entries.contains(method)) {
                isOpen = true;
            }
            for (Edge<CSCallSite, CSMethod> edge : edges) {
                Invoke call = edge.getCallSite().getCallSite();
                if (edge.getKind() == CallKind.OTHER
                        || parameter >= call.getInvokeExp().getArgCount()) {
                    isOpen = true;
                    return;
                }
                to(edge.getCallSite().getContext(), call.getInvokeExp().getArg(parameter),
                        bound, false);
            }
        }

        private void value(Stmt stmt, Context context, Type bound, boolean isClass) {
            if (stmt instanceof Copy copy) {
                to(context, copy.getRValue(), bound, isClass);
            } else if (stmt instanceof Cast cast) {
                CastExp exp = cast.getRValue();
                Type passed = isClass ? bound : narrowed(bound, exp.getCastType());
                if (passed != null) {
                    to(context, exp.getValue(), passed, isClass);
                }
            } else if (stmt instanceof LoadField load && !isClass) {
                JField field = load.getFieldRef().resolveNullable();
                if (field == null) {
                    isOpen = true;
                } else {
                    to(field, bound, false);
                }
            } else if (stmt instanceof Invoke invoke) {
                result(invoke, context, bound, isClass);
            } else if (!(stmt instanceof New || stmt instanceof AssignLiteral)) {
                isOpen = true;
            }
        }

        private void result(Invoke invoke, Context context, Type before, boolean isClass) {
            JMethod named = invoke.isDynamic() ? null : invoke.getMethodRef().resolveNullable();
            if (named == null) {
                isOpen = true;
                return;
            }
            String signature = named.getSignature();
            List<Var> args = invoke.getInvokeExp().getArgs();
            if (isClass) {
                if (signature.equals(GET_CLASS)) {
                    to(context, ((InvokeInstanceExp) invoke.getInvokeExp()).getBase(),
                            before instanceof ArrayType array ? array.elementType() : object, false);
                } else if (COMPONENT.contains(signature)) {
                    toClass(context, ((InvokeInstanceExp) invoke.getInvokeExp()).getBase(),
                            typeSystem.getArrayType(before, 1));
                } else {
                    isOpen = true;
                }
                return;
            }
            Type bound = narrowed(before, invoke.getMethodRef().getReturnType());
            if (bound == null) {
                return;
            }
            if (signature.equals(CLONE)) {
                to(context, ((InvokeInstanceExp) invoke.getInvokeExp()).getBase(), bound, false);
            } else if (COPIES.contains(signature)) {
                to(context, args.get(0), bound, false);
            } else if (ArrayReturnBodies.isTypedCopy(named)) {
                if (constantType.apply(invoke, named) == null) {
                    toClass(context, args.get(args.size() - 1), typeSystem.getArrayType(bound, 1));
                }
            } else if (signature.equals(NEW_ARRAY)) {
                toClass(context, args.get(0), bound);
            } else {
                returns(csManager.getCSCallSite(context, invoke), args, context, bound);
            }
        }

        private void returns(CSCallSite site, List<Var> args, Context context, Type bound) {
            Set<Edge<CSCallSite, CSMethod>> edges = site.getEdges();
            isOpen |= edges.isEmpty();
            for (Edge<CSCallSite, CSMethod> edge : edges) {
                JMethod callee = edge.getCallee().getMethod();
                boolean isFunction = edge instanceof LambdaCallEdge;
                if (edge.getKind() == CallKind.OTHER && !isFunction || callee.isNative()
                        || callee.isAbstract() || solver.isIgnoredMethod(callee)
                        || onlyApp && !callee.isApplication()) {
                    isOpen = true;
                    return;
                }
                int passed = isFunction || args.size() != callee.getParamCount()
                        ? ArrayReturnBodies.NONE : bodies.paramOf(callee);
                if (passed != ArrayReturnBodies.NONE) {
                    to(context, args.get(passed), bound, false);
                } else {
                    callee.getIR().getReturnVars().forEach(ret ->
                            to(edge.getCallee().getContext(), ret, bound, false));
                }
            }
        }
    }

    private Map<Var, List<Stmt>> definitionsOf(JMethod method) {
        return definitions.computeIfAbsent(method, m -> {
            Map<Var, List<Stmt>> all = new HashMap<>();
            for (Stmt stmt : m.getIR()) {
                stmt.getDef().ifPresent(def -> {
                    if (def instanceof Var var) {
                        all.computeIfAbsent(var, v -> new ArrayList<>(1)).add(stmt);
                    }
                });
            }
            return all;
        });
    }

    /**
     * Whether {@code java.io.ObjectInputStream} may fill the field of an
     * object it reads: an instance field that is not transient, in a
     * serializable class that has no {@code readObject} of its own, or one
     * that asks for the fields of the stream.
     */
    private boolean isReadFromStream(JField field) {
        JClass owner = field.getDeclaringClass();
        ClassType serializable = typeSystem.getClassType(ClassNames.SERIALIZABLE);
        if (field.isStatic() || Modifier.hasTransient(field.getModifiers()) || serializable == null
                || !typeSystem.isSubtype(serializable, owner.getType())) {
            return false;
        }
        return owner.getDeclaredMethods().stream()
                .filter(m -> m.getName().equals("readObject") && m.getParamCount() == 1
                        && m.getParamType(0).getName().equals("java.io.ObjectInputStream"))
                .allMatch(m -> m.getIR().invokes(false).anyMatch(call ->
                        READS_FIELDS.contains(call.getMethodRef().getName())));
    }

    /**
     * @return the narrower of the two types, {@code bound} if neither is
     * below the other, and null if no object can be of both
     */
    private @Nullable Type narrowed(Type bound, Type type) {
        if (typeSystem.isSubtype(bound, type)) {
            return type;
        }
        return typeSystem.isSubtype(type, bound) || !areApart(bound, type) ? bound : null;
    }

    /**
     * For two types of which neither is below the other.
     */
    private static boolean areApart(Type one, Type other) {
        if (one instanceof ArrayType first && other instanceof ArrayType second) {
            return areApart(first.elementType(), second.elementType());
        }
        return !(one instanceof ClassType first && other instanceof ClassType second)
                || !first.getJClass().isInterface() && !second.getJClass().isInterface();
    }
}
