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

package pascal.taie.analysis.pta.gson;

import org.jspecify.annotations.Nullable;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Literal;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.NewExp;
import pascal.taie.ir.exp.NewInstance;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.generics.ClassGSignature;
import pascal.taie.language.generics.ClassTypeGSignature;
import pascal.taie.language.generics.ReferenceTypeGSignature;
import pascal.taie.language.generics.TypeArgument;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.language.type.VoidType;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;

/**
 * The coverage of a type-carrying argument by backward def-use (option
 * {@code gson-read-closure}, owner answer Q1, ruling R3): the types an
 * argument can denote, or a stand-down (SD5) when they are not known.
 * Covered are: a class literal; {@code null}; a copy or cast of a covered
 * value; {@code new} of a TypeToken subclass declared outside gson (the
 * classes of its generic superclass signature; a type variable stands
 * down); {@code TypeToken#get}, {@code #getParameterized} and
 * {@code #getArray} of covered values (the stores into a {@code Type[]}
 * followed) and {@code #getType} of a covered TypeToken; a static final
 * field declared outside gson whose only stores are in its own
 * {@code <clinit>} and store covered values; a parameter whose every caller
 * passes a covered value. A parameter has unknown callers (stand-down) if
 * its method overrides a method of a phantom, gson or JDK class or is the
 * target of a method handle constant (a lambda or method reference target
 * included, as the bootstrap arguments are method handle constants); a
 * method of a class outside the client and authlib jars also has unknown
 * callers if its name is a string constant of some class (a reflective
 * reference). The methods of the client and authlib jars skip that string
 * test by owner premise S118-P8: the client and authlib methods that pass a
 * type on to gson are called only by direct (non-reflective,
 * non-MethodHandle) calls. The callers are the call sites whose dispatch
 * can reach the method: sites on its class, a subclass or a supertype of
 * it, or a supertype of a subclass that inherits it (an interface that a
 * subclass implements); its overrides are looked for in the supertypes of
 * these subclasses too. With zero callers a parameter is covered if the
 * method is static or private, or (by S118-P8, ruling of 2026-12-06 16:17)
 * if its class is in the client and authlib jars: such a method is called
 * only directly, and no call site reaches it. A cycle of parameters is covered by the
 * values that enter it. Every failure is recorded and the coverage goes on
 * (the recorded failures stand the option down), so that one log shows
 * every reason.
 */
final class Coverage {

    private record Key(JMethod method, Var var) {
    }

    private final ClassHierarchy hierarchy;

    private final TypeSystem typeSystem;

    private final List<JClass> allClasses;

    private final Predicate<JClass> isJdk;

    /**
     * Whether the class is in the client and authlib jars, whose methods
     * are called only directly (owner premise S118-P8).
     */
    private final Predicate<JClass> isCalledDirectly;

    private final StandDowns failures;

    private final Map<Key, Set<Type>> done = Maps.newMap();

    private final Set<Key> inProgress = Sets.newSet();

    /**
     * How often a variable in progress was met.
     */
    private int cycleHits;

    private final Map<JMethod, List<Invoke>> callSites = Maps.newMap();

    private final Map<JMethod, List<JClass>> inheritorsOf = Maps.newMap();

    /**
     * @param isCalledDirectly whether a class is in the client and authlib
     *                         jars (owner premise S118-P8)
     * @param failures         receives every failed coverage (SD5)
     */
    Coverage(ClassHierarchy hierarchy, TypeSystem typeSystem, List<JClass> allClasses,
             Predicate<JClass> isJdk, Predicate<JClass> isCalledDirectly,
             StandDowns failures) {
        this.hierarchy = hierarchy;
        this.typeSystem = typeSystem;
        this.allClasses = allClasses;
        this.isJdk = isJdk;
        this.isCalledDirectly = isCalledDirectly;
        this.failures = failures;
    }

    /**
     * @return the types the variable can denote in the method; complete
     * only if no failure was recorded.
     */
    Set<Type> cover(JMethod method, Var var) {
        Key key = new Key(method, var);
        Set<Type> known = done.get(key);
        if (known != null) {
            return known;
        }
        if (!inProgress.add(key)) {
            // a cycle: its values are the ones that enter it elsewhere, which
            // the outermost variable of the cycle collects
            ++cycleHits;
            return Set.of();
        }
        int hitsBefore = cycleHits;
        IR ir = method.getIR();
        Set<Type> out = Sets.newSet();
        boolean defined = false;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt.getDef().orElse(null) == var) {
                defined = true;
                try {
                    out.addAll(coverDef(method, ir, stmt, var));
                } catch (StandDown e) {
                    failures.add(e);
                }
            }
        }
        if (ir.isParam(var)) {
            try {
                out.addAll(coverParam(method, ir.getParams().indexOf(var)));
            } catch (StandDown e) {
                failures.add(e);
            }
        } else if (!defined) {
            failures.add(uncovered(method, var, "no definition"));
        }
        inProgress.remove(key);
        // a result that met an unfinished variable is complete only for the
        // outermost variable
        if (cycleHits == hitsBefore || inProgress.isEmpty()) {
            done.put(key, out);
        }
        return out;
    }

    private Set<Type> coverDef(JMethod method, IR ir, Stmt stmt, Var var) throws StandDown {
        if (stmt instanceof AssignLiteral assign) {
            Literal literal = assign.getRValue();
            if (literal instanceof ClassLiteral classLiteral) {
                return Set.of(classLiteral.getTypeValue());
            }
            if (literal instanceof NullLiteral) {
                return Set.of();
            }
        } else if (stmt instanceof Copy copy) {
            return cover(method, copy.getRValue());
        } else if (stmt instanceof Cast cast) {
            CastExp exp = cast.getRValue();
            return cover(method, exp.getValue());
        } else if (stmt instanceof New newStmt) {
            NewExp exp = newStmt.getRValue();
            if (exp instanceof NewInstance instance) {
                return typeTokenSubclass(method, var, instance.getType());
            }
            if (exp instanceof NewArray) {
                return coverArray(method, ir, var);
            }
        } else if (stmt instanceof Invoke invoke) {
            return coverCall(method, var, invoke);
        } else if (stmt instanceof LoadField load && load.isStatic()) {
            return coverStaticField(method, var, load);
        }
        throw uncovered(method, var, stmt.toString());
    }

    private Set<Type> typeTokenSubclass(JMethod method, Var var, ClassType type)
            throws StandDown {
        JClass c = type.getJClass();
        JClass superClass = c == null ? null : c.getSuperClass();
        ClassGSignature sig = c == null ? null : c.getGSignature();
        if (c == null || GsonModel.isGson(c) || superClass == null
                || !superClass.getName().equals(GsonModel.TYPE_TOKEN) || sig == null) {
            throw uncovered(method, var, "new " + type);
        }
        Set<Type> out = Sets.newSet();
        for (ClassTypeGSignature.SimpleClassTypeGSignature simple
                : sig.getSuperClass().getSignatures()) {
            for (TypeArgument arg : simple.typeArgs()) {
                ReferenceTypeGSignature argSig = arg.getGSignature();
                if (argSig == null) {
                    throw uncovered(method, var, "TypeToken<?> in " + c);
                }
                out.addAll(KeepSet.names(typeSystem, argSig, true));
            }
        }
        if (out.isEmpty()) {
            throw uncovered(method, var, "raw TypeToken superclass of " + c);
        }
        return out;
    }

    /**
     * @return the types stored into an array that only this method writes
     * and that leaves the method only into gson calls.
     */
    private Set<Type> coverArray(JMethod method, IR ir, Var array) throws StandDown {
        Set<Type> out = Sets.newSet();
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof StoreArray store && store.getArrayAccess().getBase() == array) {
                if (store.getRValue() == array) {
                    throw uncovered(method, array, "array stored into itself");
                }
                out.addAll(cover(method, store.getRValue()));
            } else if (stmt instanceof LoadArray load && load.getArrayAccess().getBase() == array) {
                continue;
            } else if (stmt instanceof Invoke invoke && invoke.getUses().contains(array)) {
                InvokeExp exp = invoke.getInvokeExp();
                if (invoke.isDynamic() || exp instanceof InvokeInstanceExp instance
                        && instance.getBase() == array
                        || !GsonModel.isGson(exp.getMethodRef().getDeclaringClass())) {
                    throw uncovered(method, array, "array passed to " + stmt);
                }
            } else if (stmt.getUses().contains(array)) {
                throw uncovered(method, array, "array escapes in " + stmt);
            }
        }
        return out;
    }

    private Set<Type> coverCall(JMethod method, Var var, Invoke invoke) throws StandDown {
        if (invoke.isDynamic()) {
            throw uncovered(method, var, invoke.toString());
        }
        MethodRef ref = invoke.getMethodRef();
        InvokeExp exp = invoke.getInvokeExp();
        // javac names the static type of the receiver as the owner (an
        // anonymous TypeToken subclass for new TypeToken<..>() { }.getType()):
        // match the method the reference resolves to; TypeToken's static
        // methods and its final getType are not overridden
        JMethod resolved = ref.resolveNullable();
        if (resolved != null
                && resolved.getDeclaringClass().getName().equals(GsonModel.TYPE_TOKEN)) {
            String name = ref.getName();
            if (invoke.isStatic() && (name.equals("get") || name.equals("getParameterized"))) {
                Set<Type> out = Sets.newSet();
                for (Var arg : exp.getArgs()) {
                    out.addAll(cover(method, arg));
                }
                return out;
            }
            if (invoke.isStatic() && name.equals("getArray") && exp.getArgCount() == 1) {
                Set<Type> out = Sets.newSet();
                for (Type t : cover(method, exp.getArg(0))) {
                    out.add(t);
                    if (!(t instanceof VoidType)) {
                        out.add(typeSystem.getArrayType(t, 1));
                    }
                }
                return out;
            }
            if (!invoke.isStatic() && name.equals("getType") && exp.getArgCount() == 0
                    && exp instanceof InvokeInstanceExp instance) {
                return cover(method, instance.getBase());
            }
        }
        throw uncovered(method, var, invoke.toString());
    }

    private Set<Type> coverStaticField(JMethod method, Var var, LoadField load)
            throws StandDown {
        JField field = load.getFieldRef().resolveNullable();
        if (field == null || !field.isStatic() || !field.isFinal()
                || GsonModel.isGson(field.getDeclaringClass())) {
            throw uncovered(method, var, load.toString());
        }
        JClass owner = field.getDeclaringClass();
        Set<Type> out = Sets.newSet();
        boolean stored = false;
        for (JMethod m : owner.getDeclaredMethods()) {
            if (m.isAbstract() || m.isNative()) {
                continue;
            }
            for (Stmt stmt : m.getIR().getStmts()) {
                if (stmt instanceof StoreField store && store.isStatic()
                        && field.equals(store.getFieldRef().resolveNullable())) {
                    if (!m.isStaticInitializer()) {
                        throw uncovered(method, var, field + " is stored in " + m);
                    }
                    stored = true;
                    out.addAll(cover(m, store.getRValue()));
                }
            }
        }
        if (!stored) {
            throw uncovered(method, var, field + " is never stored");
        }
        return out;
    }

    private Set<Type> coverParam(JMethod method, int index) throws StandDown {
        Var param = method.getIR().getParam(index);
        checkKnownCallers(method, param);
        List<Invoke> sites = callSites(method, param);
        if (sites.isEmpty()) {
            // S118-P8: a client or authlib method is called only directly,
            // and no call site of the world reaches this one
            if (method.isStatic() || method.isPrivate()
                    || isCalledDirectly.test(method.getDeclaringClass())) {
                return Set.of();
            }
            throw uncovered(method, param, "no caller of a method that is neither static nor private");
        }
        Set<Type> out = Sets.newSet();
        for (Invoke site : sites) {
            out.addAll(cover(site.getContainer(), site.getInvokeExp().getArg(index)));
        }
        return out;
    }

    /**
     * Stands down if the method overrides a method of a phantom, gson or
     * JDK class, from its class or from a subclass that inherits it (its
     * callers are not all in the world's code).
     */
    private void checkKnownCallers(JMethod method, Var param) throws StandDown {
        if (method.isStatic() || method.isPrivate() || method.isConstructor()) {
            return;
        }
        Deque<JClass> work = new ArrayDeque<>();
        Set<JClass> seen = Sets.newSet();
        for (JClass inheritor : inheritors(method)) {
            addSupertypes(inheritor, work);
        }
        while (!work.isEmpty()) {
            JClass c = work.poll();
            if (!seen.add(c)) {
                continue;
            }
            JMethod overridden = c.getDeclaredMethod(method.getSubsignature());
            if (overridden != null && !overridden.isPrivate() && !overridden.isStatic()
                    && (c.isPhantom() || GsonModel.isGson(c) || isJdk.test(c))) {
                throw uncovered(method, param, "it overrides " + overridden);
            }
            addSupertypes(c, work);
        }
    }

    /**
     * @return the classes whose instances can dispatch to the method: its
     * class, and for an instance method every subclass whose dispatch
     * selects it or is unknown.
     */
    private List<JClass> inheritors(JMethod method) {
        List<JClass> known = inheritorsOf.get(method);
        if (known != null) {
            return known;
        }
        JClass declaring = method.getDeclaringClass();
        List<JClass> out = new ArrayList<>();
        if (method.isStatic() || method.isPrivate() || method.isConstructor()) {
            out.add(declaring);
        } else {
            for (JClass sub : hierarchy.getAllSubclassesOf(declaring)) {
                JMethod selected = hierarchy.dispatch(sub, method.getRef());
                if (selected == null || selected.equals(method)) {
                    out.add(sub);
                }
            }
            if (!out.contains(declaring)) {
                out.add(declaring);
            }
        }
        inheritorsOf.put(method, out);
        return out;
    }

    private static void addSupertypes(JClass c, Deque<JClass> work) {
        JClass superClass = c.getSuperClass();
        if (superClass != null) {
            work.add(superClass);
        }
        work.addAll(c.getInterfaces());
    }

    /**
     * @return the calls of the method in every class of the world (classes
     * whose constant pool names its name and descriptor; calls whose
     * reference class is a subtype or supertype of the method's class).
     */
    private List<Invoke> callSites(JMethod method, Var param) throws StandDown {
        List<Invoke> known = callSites.get(method);
        if (known != null) {
            return known;
        }
        String name = method.getName();
        String desc = ConstantScan.descriptor(method);
        JClass declaring = method.getDeclaringClass();
        // owner premise S118-P8: no reflective call of a client or authlib
        // method; a method handle constant still stands down
        boolean reflectiveCallsExcluded = isCalledDirectly.test(declaring);
        List<JClass> candidates = new ArrayList<>();
        String[] unknown = new String[1];
        for (JClass c : allClasses) {
            boolean[] refers = new boolean[1];
            ConstantScan.scan(c, new ConstantScan.Visitor() {
                @Override
                public void methodRef(String owner, String refName, String refDesc) {
                    refers[0] |= refName.equals(name) && refDesc.equals(desc);
                }

                @Override
                public void methodHandle(String owner, String refName, String refDesc) {
                    if (refName.equals(name) && refDesc.equals(desc) && related(owner, method)) {
                        unknown[0] = "a method handle constant of " + c;
                    }
                }

                @Override
                public void string(String value) {
                    if (!reflectiveCallsExcluded && value.equals(name)) {
                        unknown[0] = "a string constant of " + c + " names it";
                    }
                }
            });
            if (unknown[0] != null) {
                throw uncovered(method, param, unknown[0]);
            }
            if (refers[0]) {
                candidates.add(c);
            }
        }
        List<Invoke> sites = new ArrayList<>();
        for (JClass c : candidates) {
            for (JMethod m : c.getDeclaredMethods()) {
                if (m.isAbstract() || m.isNative()) {
                    continue;
                }
                for (Stmt stmt : m.getIR().getStmts()) {
                    if (stmt instanceof Invoke invoke && !invoke.isDynamic()) {
                        MethodRef ref = invoke.getMethodRef();
                        if (ref.getName().equals(name)
                                && ConstantScan.descriptor(ref.getParameterTypes(),
                                ref.getReturnType()).equals(desc)
                                && related(ref.getDeclaringClass(), method)) {
                            sites.add(invoke);
                        }
                    }
                }
            }
        }
        callSites.put(method, sites);
        return sites;
    }

    private boolean related(String owner, JMethod method) {
        JClass c = hierarchy.getClass(owner.replace('/', '.'));
        return c == null || related(c, method);
    }

    /**
     * @return whether a call whose reference class is {@code c} can reach
     * the method: {@code c} is a subclass or superclass of the method's
     * class, or a superclass of a class that inherits the method (an
     * interface that only a subclass implements).
     */
    private boolean related(JClass c, JMethod method) {
        JClass declaring = method.getDeclaringClass();
        if (hierarchy.isSubclass(c, declaring) || hierarchy.isSubclass(declaring, c)) {
            return true;
        }
        for (JClass inheritor : inheritors(method)) {
            if (hierarchy.isSubclass(c, inheritor)) {
                return true;
            }
        }
        return false;
    }

    private static StandDown uncovered(JMethod method, @Nullable Var var, String why) {
        return new StandDown("SD5", "type-carrying value " + var + " in " + method
                + " is not covered: " + why);
    }
}
