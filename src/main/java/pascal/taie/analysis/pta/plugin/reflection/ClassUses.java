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
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Binary;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.InstanceOf;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Monitor;
import pascal.taie.ir.stmt.Phi;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.ir.stmt.Unary;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.Collection;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.function.Predicate;

/**
 * What the program does with the result of an {@code Object.getClass()} call
 * (option {@code reflection-get-class-uses}): whether it may reach a use
 * that acts on the class, or is only compared, named or tested.
 * <p>
 * The result is followed through the code: moves, casts, merges, private
 * fields, into the methods it is passed to, and out of a method to its
 * callers. A use <i>needs</i> the class unless it is a comparison, a string
 * concatenation or a call on the class that gives no way to an object
 * ({@link #TESTS}, {@link #SURROUNDINGS}). No method counts as a test by its
 * name: {@code equals}, {@code Map.get} and the like are followed into every
 * method that the solver finds for the call. What cannot be followed is a
 * need, too: a native method, a method whose body is not analysed, a call
 * that the solver has no method for although it has a receiver, a field that
 * reflection, a handle or serialization may read.
 * <p>
 * Where the call's own method (or a caller it returns to) returns the class,
 * the answer depends on the callers that the solver reaches, and at a virtual
 * call that is given the class on the methods it runs ({@link #onNewEdge}). A
 * call is needed once one of them needs it and stays so, whatever came first:
 * the calls needed at the end depend only on the call edges at the end.
 */
final class ClassUses {

    private static final String CLASS = "java.lang.Class";

    /**
     * The methods of {@code Class} that say something of a class without a
     * way to its members or to an object of it.
     */
    private static final Set<String> TESTS = Set.of(
            "getName", "getSimpleName", "getTypeName", "getCanonicalName", "getPackageName",
            "toString", "toGenericString", "descriptorString", "hashCode", "equals", "getClass",
            "isInstance", "isAssignableFrom", "isArray", "isPrimitive", "isInterface", "isEnum",
            "isRecord", "isAnnotation", "isHidden", "isSealed", "isSynthetic",
            "isAnonymousClass", "isLocalClass", "isMemberClass", "isNestmateOf",
            "getModifiers", "desiredAssertionStatus",
            "isAnnotationPresent", "wait", "notify", "notifyAll");

    /**
     * The methods of {@code Class} that give an object of the class's
     * surroundings: a test where that object is only compared.
     */
    private static final Set<String> SURROUNDINGS = Set.of(
            "getPackage", "getModule", "getClassLoader", "getClassLoader0", "getProtectionDomain");

    /**
     * The methods of {@code Class} that give one related class, which is
     * followed as the class itself: a call left without its classes stands
     * for them, too ({@link ClassesByUse#relatedClass}).
     */
    private static final Set<String> RELATED = Set.of(
            "getComponentType", "componentType", "getSuperclass", "getDeclaringClass",
            "getEnclosingClass", "getNestHost");

    /**
     * The native methods that only compare or number their arguments.
     */
    private static final Set<String> NATIVE_TESTS = Set.of(
            "<java.lang.System: int identityHashCode(java.lang.Object)>",
            "<java.lang.ref.Reference: boolean refersTo0(java.lang.Object)>",
            "<java.lang.ref.PhantomReference: boolean refersTo0(java.lang.Object)>");

    private static final String REFERENCE = "java.lang.ref.Reference";

    /**
     * The nest that keeps the class of the object of each reflective call
     * behind a reference, for its access check.
     */
    private static final String ACCESS_CHECK = "java.lang.reflect.AccessibleObject";

    private static final String CONCAT = "java.lang.invoke.StringConcatFactory";

    /**
     * The most variables one search looks at.
     */
    private static final int MOST_VARS = 100_000;

    private final ClassHierarchy hierarchy;

    /**
     * The calls that reach a method, by the solver's call graph so far.
     */
    private final Function<JMethod, Collection<Invoke>> callersOf;

    /**
     * The methods that a call runs, by the solver's call graph so far.
     */
    private final Function<Invoke, Collection<JMethod>> calleesOf;

    /**
     * Whether the solver leaves out the body of a method.
     */
    private final Predicate<JMethod> isIgnored;

    /**
     * Whether a call has a receiver so far.
     */
    private final Predicate<Invoke> hasReceiver;

    /**
     * Told each call that turns out to be needed after it was asked for.
     */
    private final Consumer<Invoke> opened;

    private final Map<Invoke, Search> searches = Maps.newMap();

    /**
     * The searches whose class a method returns to all of its callers.
     */
    private final MultiMap<JMethod, Search> returning = Maps.newMultiMap();

    /**
     * The searches whose class a virtual call is given.
     */
    private final MultiMap<Invoke, Search> passing = Maps.newMultiMap();

    /**
     * The searches whose class a private field holds.
     */
    private final MultiMap<JField, Search> holding = Maps.newMultiMap();

    /**
     * The private fields that the solver reads by reflection.
     */
    private final Set<JField> readByReflection = Sets.newSet();

    ClassUses(ClassHierarchy hierarchy, Function<JMethod, Collection<Invoke>> callersOf,
              Function<Invoke, Collection<JMethod>> calleesOf, Predicate<JMethod> isIgnored,
              Predicate<Invoke> hasReceiver, Consumer<Invoke> opened) {
        this.hierarchy = hierarchy;
        this.callersOf = callersOf;
        this.calleesOf = calleesOf;
        this.isIgnored = isIgnored;
        this.hasReceiver = hasReceiver;
        this.opened = opened;
    }

    /**
     * @return whether the result of {@code getClass} may reach a use that
     * needs it, by the callers known now; {@link #opened} is told if it
     * turns out later
     */
    boolean isNeeded(Invoke getClass) {
        Search search = searches.get(getClass);
        if (search == null) {
            search = new Search(getClass);
            searches.put(getClass, search);
            Var result = getClass.getResult();
            if (result != null) {
                search.upward.add(getClass.getContainer());
                search.follow(result);
                search.run();
            }
        }
        return search.needed != null;
    }

    /**
     * To be called for each new call edge.
     */
    void onNewEdge(Invoke call, JMethod callee) {
        goOn(returning.get(callee), search -> search.returnTo(call));
        goOn(passing.get(call), search -> search.enter(call, callee));
    }

    /**
     * To be called for each field that the solver reads by reflection.
     */
    void onReflectiveRead(JField field) {
        if (field.isPrivate() && readByReflection.add(field)) {
            goOn(holding.get(field), search -> search.needed = field + " is read by reflection");
        }
    }

    /**
     * To be called when the solver has nothing left to do: a call that is
     * given a class and has a receiver, but no method, is one that a model
     * answers.
     */
    void onPhaseFinish() {
        for (Invoke call : passing.keySet().stream().sorted().toList()) {
            Set<Search> searches = passing.get(call);
            if (searches.stream().anyMatch(search -> search.needed == null)
                    && calleesOf.apply(call).isEmpty() && hasReceiver.test(call)) {
                goOn(searches, search -> search.need(call, call.getContainer()));
            }
        }
    }

    private void goOn(Set<Search> searches, Consumer<Search> step) {
        for (Search search : List.copyOf(searches)) {
            if (search.needed == null) {
                step.accept(search);
                search.run();
                if (search.needed != null) {
                    opened.accept(search.getClass);
                }
            }
        }
    }

    /**
     * @return the needed calls so far, each with the use that needs it
     */
    Map<Invoke, String> needed() {
        Map<Invoke, String> needed = Maps.newMap();
        searches.forEach((call, search) -> {
            if (search.needed != null) {
                needed.put(call, search.needed);
            }
        });
        return needed;
    }

    int asked() {
        return searches.size();
    }

    /**
     * One {@code getClass} call and the variables that its class may reach.
     */
    private final class Search {

        private final Invoke getClass;

        private final Set<Var> seen = Sets.newSet();

        private final Deque<Var> work = new ArrayDeque<>();

        /**
         * The calls through which the class went into a method.
         */
        private final MultiMap<JMethod, Invoke> entered = Maps.newMultiMap();

        /**
         * The methods that return the class.
         */
        private final Set<JMethod> returned = Sets.newSet();

        /**
         * The methods whose return goes to every caller: that of the call,
         * those it was returned to and those that read it from a field.
         */
        private final Set<JMethod> upward = Sets.newSet();

        /**
         * The use that needs the class, {@code null} so far.
         */
        private @Nullable String needed;

        private Search(Invoke getClass) {
            this.getClass = getClass;
        }

        private void follow(@Nullable Var var) {
            if (var != null && mayHoldClass(var.getType()) && seen.add(var)) {
                work.add(var);
            }
        }

        private void run() {
            while (needed == null && !work.isEmpty()) {
                if (seen.size() > MOST_VARS) {
                    needed = "too many variables";
                    return;
                }
                Var var = work.poll();
                IR ir = var.getMethod().getIR();
                for (Stmt stmt : ir) {
                    if (needed == null && stmt.getUses().contains(var)) {
                        use(ir.getMethod(), var, stmt);
                    }
                }
            }
        }

        private void need(Stmt stmt, JMethod in) {
            needed = stmt + " in " + in;
        }

        private void use(JMethod in, Var var, Stmt stmt) {
            if (stmt instanceof Copy copy) {
                follow(copy.getLValue());
            } else if (stmt instanceof Cast cast) {
                follow(cast.getLValue());
            } else if (stmt instanceof Phi phi) {
                follow(phi.getLValue());
            } else if (stmt instanceof Return) {
                onReturn(in);
            } else if (stmt instanceof StoreField store) {
                onStore(in, var, store);
            } else if (stmt instanceof Invoke call) {
                onCall(in, var, call);
            } else if (!(stmt instanceof If || stmt instanceof InstanceOf || stmt instanceof Binary
                    || stmt instanceof Unary || stmt instanceof Monitor)) {
                need(stmt, in);
            }
        }

        private void onReturn(JMethod in) {
            if (returned.add(in)) {
                entered.get(in).forEach(call -> follow(call.getResult()));
                if (upward.contains(in)) {
                    returning.put(in, this);
                    callersOf.apply(in).forEach(this::returnTo);
                }
            }
        }

        private void returnTo(Invoke call) {
            Var result = call.getResult();
            if (result != null) {
                upwardThrough(call.getContainer());
                follow(result);
            }
        }

        private void upwardThrough(JMethod caller) {
            if (upward.add(caller) && returned.contains(caller)) {
                // it returned the class only where it came in by a call so far
                returning.put(caller, this);
                callersOf.apply(caller).forEach(this::returnTo);
            }
        }

        /**
         * A private field is read in its nest alone, but for reflection, for
         * a handle or an offset, which the nest asks for by the field's name,
         * and for serialization. A native method of the nest reads it, too,
         * where the solver has a body for it: {@code Reference.get0}.
         */
        private void onStore(JMethod in, Var var, StoreField store) {
            if (store.getRValue() != var) {
                return;
            }
            JField field = store.getFieldRef().resolveNullable();
            if (field == null || !field.isPrivate() || readByReflection.contains(field)
                    || isSerialized(field) || isNamedInNest(field)) {
                need(store, in);
                return;
            }
            holding.put(field, this);
            forNest(field.getDeclaringClass(), reader -> {
                if (reader.isAbstract()) {
                    return;
                }
                for (Stmt stmt : reader.getIR()) {
                    if (stmt instanceof LoadField load
                            && field.equals(load.getFieldRef().resolveNullable())) {
                        upwardThrough(reader);
                        follow(load.getLValue());
                    }
                }
            });
        }

        private boolean isSerialized(JField field) {
            return !field.isStatic() && !field.getModifiers().contains(Modifier.TRANSIENT)
                    && isBelow("java.io.Serializable", field.getDeclaringClass());
        }

        private boolean isNamedInNest(JField field) {
            boolean[] named = {false};
            forNest(field.getDeclaringClass(), method -> named[0] |= !method.isAbstract()
                    && !method.isNative() && method.getIR().getVars().stream().anyMatch(var ->
                    var.isConst() && var.getConstValue() instanceof StringLiteral text
                            && text.getString().equals(field.getName())));
            return named[0];
        }

        private void forNest(JClass jclass, Consumer<JMethod> action) {
            Deque<JClass> nest = new ArrayDeque<>(List.of(outermost(jclass)));
            while (!nest.isEmpty()) {
                JClass next = nest.poll();
                next.getDeclaredMethods().forEach(action);
                nest.addAll(hierarchy.getDirectInnerClassesOf(next));
            }
        }

        private void onCall(JMethod in, Var var, Invoke call) {
            if (call.isDynamic()) {
                InvokeDynamic dynamic = (InvokeDynamic) call.getInvokeExp();
                if (!dynamic.getBootstrapMethodRef().getDeclaringClass().getName().equals(CONCAT)) {
                    need(call, in);
                }
                return;
            }
            MethodRef ref = call.getMethodRef();
            if (call.getInvokeExp() instanceof InvokeInstanceExp instance
                    && instance.getBase() == var) {
                onReceiver(in, var, call, ref);
            }
            List<Var> args = call.getInvokeExp().getArgs();
            for (int i = 0; i < args.size() && needed == null; ++i) {
                if (args.get(i) == var && !isTestOfClasses(ref) && !isKeptToCompare(in, ref)) {
                    pass(in, var, call, ref);
                }
            }
        }

        private void onReceiver(JMethod in, Var var, Invoke call, MethodRef ref) {
            JClass declaring = ref.getDeclaringClass();
            if (!hierarchy.isSubclass(declaring, classClass())) {
                return; // no class is a receiver of this call
            }
            String name = ref.getName();
            if (RELATED.contains(name)) {
                follow(call.getResult());
            } else if (!TESTS.contains(name)
                    && !(SURROUNDINGS.contains(name) && isOnlyCompared(in, call.getResult()))) {
                need(call, in);
            }
        }

        private boolean isOnlyCompared(JMethod in, @Nullable Var var) {
            return var == null || in.getIR().stmts()
                    .allMatch(stmt -> stmt instanceof If || !stmt.getUses().contains(var));
        }

        /**
         * Without this, each class of an object with a reflective call would
         * count as needed.
         *
         * @return whether the class only goes into a reference of the access
         * check, which never takes it out again (looked up in its code)
         */
        private boolean isKeptToCompare(JMethod in, MethodRef ref) {
            JClass outermost = outermost(in.getDeclaringClass());
            if (!outermost.getName().equals(ACCESS_CHECK) || !ref.getName().equals("<init>")
                    || !isBelow(REFERENCE, ref.getDeclaringClass())) {
                return false;
            }
            boolean[] takenOut = {false};
            forNest(outermost, method -> takenOut[0] |= !method.isAbstract() && !method.isNative()
                    && method.getIR().invokes(false).anyMatch(call ->
                    isBelow(REFERENCE, call.getMethodRef().getDeclaringClass())
                            && call.getMethodRef().getName().equals("get")));
            return !takenOut[0];
        }

        /**
         * @return whether {@code ref} is {@code isAssignableFrom} or another
         * test of {@code Class}, given a second class
         */
        private boolean isTestOfClasses(MethodRef ref) {
            return ref.getDeclaringClass().getName().equals(CLASS) && TESTS.contains(ref.getName());
        }

        private void pass(JMethod in, Var var, Invoke call, MethodRef ref) {
            JMethod target = onlyTargetOf(call, ref);
            if (target != null) {
                enter(call, target);
            } else if (call.isStatic() || call.isSpecial()) {
                need(call, in);
            } else {
                passing.put(call, this);
                for (JMethod callee : calleesOf.apply(call)) {
                    if (needed == null) {
                        enter(call, callee);
                    }
                }
            }
        }

        /**
         * @return the method that {@code call} runs whatever its receiver,
         * {@code null} when there is no single one
         */
        private @Nullable JMethod onlyTargetOf(Invoke call, MethodRef ref) {
            JMethod target = ref.resolveNullable();
            if (target != null && target.getDeclaringClass().isPhantom()) {
                return null;
            }
            if (target == null || call.isStatic() || call.isSpecial() || target.isPrivate()
                    || target.isFinal() || target.getDeclaringClass().isFinal()) {
                return target;
            }
            return call.getInvokeExp() instanceof InvokeInstanceExp instance
                    && instance.getBase().getType() instanceof ClassType type
                    && type.getJClass().isFinal() ? hierarchy.dispatch(type.getJClass(), ref) : null;
        }

        /**
         * Follows the class into {@code callee}, wherever {@code call} hands
         * it over.
         */
        private void enter(Invoke call, JMethod callee) {
            if (NATIVE_TESTS.contains(callee.getSignature())) {
                return;
            }
            // a function object or reflection hands its arguments on in another order
            if (callee.isNative() || callee.isAbstract() || isIgnored.test(callee)
                    || !callee.getSubsignature().equals(call.getMethodRef().getSubsignature())) {
                need(call, call.getContainer());
                return;
            }
            if (entered.put(callee, call) && returned.contains(callee)) {
                follow(call.getResult());
            }
            List<Var> args = call.getInvokeExp().getArgs();
            for (int i = 0; i < args.size(); i++) {
                if (seen.contains(args.get(i))) {
                    follow(callee.getIR().getParam(i));
                }
            }
        }
    }

    private static JClass outermost(JClass jclass) {
        JClass outermost = jclass;
        while (outermost.hasOuterClass() && outermost.getOuterClass() != null) {
            outermost = outermost.getOuterClass();
        }
        return outermost;
    }

    private JClass classClass() {
        return hierarchy.getJREClass(CLASS);
    }

    private boolean isBelow(String base, JClass jclass) {
        JClass above = hierarchy.getJREClass(base);
        return above != null && hierarchy.isSubclass(above, jclass);
    }

    /**
     * @return whether a variable of {@code type} may hold a class or an
     * array of classes
     */
    boolean mayHoldClass(Type type) {
        Type held = type instanceof ArrayType array && array.dimensions() == 1
                ? array.elementType() : type;
        return held instanceof ClassType classType
                && hierarchy.isSubclass(classType.getJClass(), classClass());
    }
}
