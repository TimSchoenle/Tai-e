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
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.ClassVisitor;
import org.objectweb.asm.Opcodes;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.annotation.Annotation;
import pascal.taie.language.annotation.ClassElement;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Option {@code gson-reflect-guards-2} (the kind of owner ruling S118-P25,
 * no premise): two more constructor lookups of the pinned gson run only on the
 * classes gson's own guards let through; the Class objects of other classes
 * give no constructor there.
 * <ul>
 * <li>RECORD_CTOR: the {@code Class.getDeclaredConstructor} of
 * {@code ReflectionHelper$RecordSupportedHelper#getCanonicalRecordConstructor}
 * (the constructor {@code RecordAdapter#finalize} invokes) looks up only
 * classes whose superclass chain holds {@code java.lang.Record}. Its only
 * caller {@code ReflectionHelper#getCanonicalRecordConstructor} passes its
 * own parameter on; that one is called only by the {@code RecordAdapter}
 * constructor, on its {@code Class} parameter, and that constructor only
 * where {@code ReflectionHelper.isRecord(raw)} of the same {@code raw} held
 * ({@code Class.isRecord}: the direct superclass is
 * {@code java.lang.Record}).</li>
 * <li>NO_ANON: the {@code Class.getDeclaredConstructor} of
 * {@code ConstructorConstructor#newDefaultConstructor} (the constructor the
 * default-constructor lambda invokes) looks up no anonymous class and no
 * non-static local class ({@code ReflectionHelper#isAnonymousOrNonStaticLocal}:
 * an {@code EnclosingMethod} attribute, and no {@code ACC_STATIC} in the
 * class's own {@code InnerClasses} entry, the flags
 * {@code Class.getModifiers} answers), unless it is a subtype of a class a
 * caller tests with {@code isAssignableFrom} or a {@code @JsonAdapter}
 * value. {@code newDefaultConstructor} is called only by
 * {@code ConstructorConstructor#get(TypeToken, boolean)}, on the raw type of
 * its TypeToken; every call of {@code get} passes a TypeToken whose raw type
 * the caller tested: {@code isAnonymousOrNonStaticLocal(raw)} false
 * ({@code ReflectiveTypeAdapterFactory#create}),
 * {@code X.class.isAssignableFrom(raw)} true (the collection and map
 * factories: X is exempt), or a TypeToken of the Class parameter of a
 * method whose every call passes {@code JsonAdapter.value()} (those classes
 * are exempt).</li>
 * </ul>
 * The gson class files must be those of the pinned gson (the pins of option
 * {@code gson-read-closure}); a failed pin stands the option down. Each
 * guard has its own IR shape checks and outside-gson checks (no method
 * reference or method handle of the guarded gson methods, no string
 * constant naming them or {@code RecordAdapter}); a failed check stands
 * down that guard with one log line. A class whose supertypes reach a
 * phantom class, or without a class file read here, passes every guard.
 */
public final class GsonReflectGuards2 {

    public static final String OPTION = "gson-reflect-guards-2";

    private static final Logger logger = LoggerFactory.getLogger(GsonReflectGuards2.class);

    private static final String CLASS = "java.lang.Class";

    private static final String RECORD = "java.lang.Record";

    private static final String REFLECTION_HELPER = "com.google.gson.internal.reflect.ReflectionHelper";

    private static final String RECORD_HELPER = REFLECTION_HELPER + "$RecordHelper";

    private static final String RECORD_SUPPORTED_HELPER = REFLECTION_HELPER + "$RecordSupportedHelper";

    private static final String FACTORY = "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory";

    private static final String RECORD_ADAPTER = FACTORY + "$RecordAdapter";

    private static final String CONSTRUCTOR_CONSTRUCTOR = "com.google.gson.internal.ConstructorConstructor";

    private static final String JSON_ADAPTER = "com.google.gson.annotations.JsonAdapter";

    private static final String TYPE_TOKEN = GsonModel.TYPE_TOKEN;

    private static final String CANONICAL = "getCanonicalRecordConstructor";

    private static final String DEFAULT_CONSTRUCTOR = "newDefaultConstructor";

    private static final String ANON_TEST = "isAnonymousOrNonStaticLocal";

    private static final String GET = "get";

    private static final String INIT = "<init>";

    /**
     * The guards, by name.
     */
    enum Guard { RECORD_CTOR, NO_ANON }

    private final Map<Invoke, Guard> sites;

    /**
     * The classes a caller of {@code ConstructorConstructor#get} tests with
     * {@code isAssignableFrom}: their subtypes pass NO_ANON.
     */
    private final Set<JClass> exemptSupertypes;

    /**
     * The names of the {@code @JsonAdapter} value classes: they pass NO_ANON.
     */
    private final Set<String> adapterValues;

    private final ClassHierarchy hierarchy;

    /**
     * The classes {@link #isAnonymousOrNonStaticLocal} holds for, read from
     * the class files at the start (Tai-e releases a class file once the IR
     * of its methods is built; a class whose file was released before is
     * not in the set and passes).
     */
    private final Set<JClass> anonymous;

    private GsonReflectGuards2(Map<Invoke, Guard> sites, Set<JClass> exemptSupertypes,
                               Set<String> adapterValues, Set<JClass> anonymous,
                               ClassHierarchy hierarchy) {
        this.sites = sites;
        this.exemptSupertypes = exemptSupertypes;
        this.adapterValues = adapterValues;
        this.anonymous = anonymous;
        this.hierarchy = hierarchy;
    }

    /**
     * Runs the checks of each guard.
     *
     * @param pins the result of SD1 ({@link GsonReadClosure#checkPins}),
     *             taken before any IR of a gson class was built
     * @return the guards that hold, or null when none holds (logged)
     */
    public static @Nullable GsonReflectGuards2 build(ClassHierarchy hierarchy,
                                                     GsonReadClosure.PinCheck pins) {
        StandDown failure = pins.failure(OPTION);
        if (failure != null) {
            logger.info("{} stands down (option off for this solve): {}", OPTION,
                    failure.getMessage());
            return null;
        }
        List<JClass> all = hierarchy.allClasses().toList();
        List<JClass> gson = all.stream().filter(GsonModel::isGson).toList();
        Set<String> names = Sets.newSet(Set.of(CANONICAL, DEFAULT_CONSTRUCTOR, "createAdapter",
                RECORD_ADAPTER, RECORD_ADAPTER.replace('.', '/')));
        GsonReflectGuards.World world = GsonReflectGuards.World.scan(all, names);
        Map<Invoke, Guard> sites = Maps.newLinkedHashMap();
        Set<JClass> exempt = Sets.newSet();
        Set<String> adapterValues = Sets.newSet();
        for (Guard guard : Guard.values()) {
            try {
                Invoke site = switch (guard) {
                    case RECORD_CTOR -> checkRecordConstructor(hierarchy, gson, world);
                    case NO_ANON -> checkNoAnonymous(hierarchy, all, gson, world, exempt, adapterValues);
                };
                sites.put(site, guard);
            } catch (StandDown e) {
                logger.info("{} stands down for guard {} (guard off for this solve): {}",
                        OPTION, guard, e.getMessage());
            }
        }
        if (sites.isEmpty()) {
            return null;
        }
        Set<JClass> anonymous = Sets.newSet();
        int released = 0;
        if (sites.containsValue(Guard.NO_ANON)) {
            for (JClass c : all) {
                if (isAnonymousOrNonStaticLocal(c)) {
                    anonymous.add(c);
                } else if (c.getClassSource() == null && !c.isPhantom()) {
                    ++released;
                }
            }
        }
        logger.info("{}: on, guarded sites {}, exempt supertypes {}, adapter values {},"
                        + " anonymous or non-static local classes {}, class files released before {}",
                OPTION, sites, exempt, adapterValues.size(), anonymous.size(), released);
        return new GsonReflectGuards2(sites, exempt, adapterValues, anonymous, hierarchy);
    }

    /**
     * @return whether the guarded constructor lookup {@code invoke} gives no
     * constructor of {@code clazz}
     */
    public boolean drops(Invoke invoke, JClass clazz) {
        Guard guard = sites.get(invoke);
        if (guard == null) {
            return false;
        }
        return switch (guard) {
            case RECORD_CTOR -> !GsonReflectGuards.reaches(clazz, RECORD);
            case NO_ANON -> anonymous.contains(clazz) && !reachesPhantom(clazz)
                    && !adapterValues.contains(clazz.getName())
                    && exemptSupertypes.stream().noneMatch(x -> hierarchy.isSubclass(x, clazz));
        };
    }

    /**
     * @return whether the class is in the anonymous or non-static local
     * classes read at the start
     */
    boolean isAnonymous(JClass clazz) {
        return anonymous.contains(clazz);
    }

    /**
     * @return the names of the guards that hold
     */
    Set<String> activeGuards() {
        Set<String> out = Sets.newSet();
        sites.values().forEach(g -> out.add(g.name()));
        return out;
    }

    // ----------------------------------------------------------- RECORD_CTOR

    private static Invoke checkRecordConstructor(ClassHierarchy hierarchy, List<JClass> gson,
                                                 GsonReflectGuards.World world) throws StandDown {
        world.refuse(REFLECTION_HELPER, CANONICAL);
        world.refuse(RECORD_HELPER, CANONICAL);
        world.refuse(RECORD_SUPPORTED_HELPER, CANONICAL);
        world.refuse(RECORD_ADAPTER, INIT);
        world.refuseString(CANONICAL);
        world.refuseString(RECORD_ADAPTER);
        world.refuseString(RECORD_ADAPTER.replace('.', '/'));
        GsonReflectGuards.refuseGsonHandles(gson, null, Set.of(CANONICAL));
        JClass adapter = hierarchy.getClass(RECORD_ADAPTER);
        if (adapter == null || !GsonModel.isGson(adapter)) {
            throw GsonReflectGuards.shape(RECORD_ADAPTER);
        }
        GsonReflectGuards.refuseGsonHandles(gson, adapter, Set.of(INIT));
        JMethod lookupIn = GsonReflectGuards.method(hierarchy, RECORD_SUPPORTED_HELPER, CANONICAL, 1);
        Invoke site = GsonReflectGuards.only(
                GsonReflectGuards.calls(lookupIn, CLASS, "getDeclaredConstructor"), lookupIn);
        IR lookupIR = lookupIn.getIR();
        if (GsonReflectGuards.base(site) != lookupIR.getParam(0)
                || !GuardPaths.defs(lookupIR, lookupIR.getParam(0)).isEmpty()) {
            throw GsonReflectGuards.shape(site + " is not on parameter 0 of " + lookupIn);
        }
        JMethod forwarder = GsonReflectGuards.method(hierarchy, REFLECTION_HELPER, CANONICAL, 1);
        for (JMethod m : GsonReflectGuards.bodies(gson)) {
            for (Invoke call : m.getIR().invokes(false).toList()) {
                MethodRef ref = call.getMethodRef();
                if (!GsonModel.isGson(ref.getDeclaringClass())) {
                    continue;
                }
                if (ref.getName().equals(CANONICAL)) {
                    checkCanonicalCall(m, call, forwarder, adapter);
                } else if (ref.getName().equals(INIT) && ref.getDeclaringClass().equals(adapter)) {
                    checkAdapterConstruction(m, call);
                }
            }
        }
        JMethod isRecord = GsonReflectGuards.method(hierarchy, REFLECTION_HELPER, "isRecord", 1);
        boolean forwards = isRecord.getIR().invokes(false).anyMatch(call ->
                call.getMethodRef().getName().equals("isRecord")
                        && call.getInvokeExp().getArgCount() == 1
                        && call.getInvokeExp().getArg(0) == isRecord.getIR().getParam(0));
        if (!forwards) {
            throw GsonReflectGuards.shape(isRecord + " does not pass its parameter to isRecord");
        }
        return site;
    }

    /**
     * A call of a gson method named getCanonicalRecordConstructor: in the
     * forwarder on its parameter, or in a RecordAdapter constructor on its
     * Class parameter 0.
     */
    private static void checkCanonicalCall(JMethod m, Invoke call, JMethod forwarder, JClass adapter)
            throws StandDown {
        IR ir = m.getIR();
        InvokeExp exp = call.getInvokeExp();
        Var arg = exp.getArgCount() == 1 ? exp.getArg(0) : null;
        boolean inForwarder = m.equals(forwarder);
        boolean inAdapter = m.getDeclaringClass().equals(adapter) && m.isConstructor()
                && m.getParamCount() >= 1 && m.getParamType(0).getName().equals(CLASS);
        if (arg == null || !(inForwarder || inAdapter) || arg != ir.getParam(0)
                || !GuardPaths.defs(ir, arg).isEmpty()) {
            throw GsonReflectGuards.shape(m + " calls " + call.getMethodRef() + " on " + arg);
        }
    }

    /**
     * A construction of RecordAdapter: its Class argument is defined once,
     * and the call does not run when ReflectionHelper.isRecord of it is
     * false.
     */
    private static void checkAdapterConstruction(JMethod m, Invoke call) throws StandDown {
        IR ir = m.getIR();
        InvokeExp exp = call.getInvokeExp();
        if (exp.getArgCount() < 1) {
            throw GsonReflectGuards.shape(m + " calls " + call.getMethodRef());
        }
        Var raw = exp.getArg(0);
        if (GuardPaths.defs(ir, raw).size() > 1 || ir.isParam(raw) && !GuardPaths.defs(ir, raw).isEmpty()) {
            throw GsonReflectGuards.shape(call + " in " + m + " passes a Class defined more than once");
        }
        for (Invoke test : ir.invokes(false).toList()) {
            MethodRef ref = test.getMethodRef();
            if (ref.getDeclaringClass().getName().equals(REFLECTION_HELPER)
                    && ref.getName().equals("isRecord") && test.getResult() != null
                    && test.getInvokeExp().getArgCount() == 1
                    && test.getInvokeExp().getArg(0) == raw
                    && !GuardPaths.reachable(ir, test.getResult(), false, s -> false).contains(call)) {
                return;
            }
        }
        throw GsonReflectGuards.shape(call + " in " + m + " runs without ReflectionHelper.isRecord(raw)");
    }

    // --------------------------------------------------------------- NO_ANON

    private static Invoke checkNoAnonymous(ClassHierarchy hierarchy, List<JClass> all, List<JClass> gson,
                                           GsonReflectGuards.World world, Set<JClass> exempt,
                                           Set<String> adapterValues) throws StandDown {
        world.refuse(CONSTRUCTOR_CONSTRUCTOR, GET);
        world.refuse(CONSTRUCTOR_CONSTRUCTOR, DEFAULT_CONSTRUCTOR);
        world.refuseString(DEFAULT_CONSTRUCTOR);
        JClass constructors = hierarchy.getClass(CONSTRUCTOR_CONSTRUCTOR);
        if (constructors == null || !GsonModel.isGson(constructors)) {
            throw GsonReflectGuards.shape(CONSTRUCTOR_CONSTRUCTOR);
        }
        GsonReflectGuards.refuseGsonHandles(gson, constructors, Set.of(GET, DEFAULT_CONSTRUCTOR));
        JMethod lookupIn = GsonReflectGuards.method(hierarchy, CONSTRUCTOR_CONSTRUCTOR, DEFAULT_CONSTRUCTOR, 2);
        Invoke site = GsonReflectGuards.only(
                GsonReflectGuards.calls(lookupIn, CLASS, "getDeclaredConstructor"), lookupIn);
        IR lookupIR = lookupIn.getIR();
        if (GsonReflectGuards.base(site) != lookupIR.getParam(0)
                || !GuardPaths.defs(lookupIR, lookupIR.getParam(0)).isEmpty()) {
            throw GsonReflectGuards.shape(site + " is not on parameter 0 of " + lookupIn);
        }
        JMethod get2 = GsonReflectGuards.method(hierarchy, CONSTRUCTOR_CONSTRUCTOR, GET, 2);
        Set<JMethod> adapterTakers = Sets.newSet();
        for (JMethod m : GsonReflectGuards.bodies(gson)) {
            for (Invoke call : m.getIR().invokes(false).toList()) {
                MethodRef ref = call.getMethodRef();
                if (!ref.getDeclaringClass().equals(constructors)) {
                    continue;
                }
                if (ref.getName().equals(DEFAULT_CONSTRUCTOR)) {
                    checkDefaultConstructorCall(m, call, get2);
                } else if (ref.getName().equals(GET)) {
                    checkGetCall(m, call, constructors, exempt, adapterTakers);
                }
            }
        }
        for (JMethod taker : adapterTakers) {
            checkAdapterTaker(taker, gson, world);
        }
        if (!adapterTakers.isEmpty()) {
            collectAdapterValues(all, adapterValues);
        }
        checkAnonymousTest(GsonReflectGuards.method(hierarchy, REFLECTION_HELPER, ANON_TEST, 1));
        return site;
    }

    /**
     * newDefaultConstructor is called only by get(TypeToken, boolean) on
     * the raw type of its TypeToken parameter.
     */
    private static void checkDefaultConstructorCall(JMethod m, Invoke call, JMethod get2)
            throws StandDown {
        IR ir = m.getIR();
        InvokeExp exp = call.getInvokeExp();
        if (!m.equals(get2) || exp.getArgCount() != 2 || !GuardPaths.defs(ir, ir.getParam(0)).isEmpty()
                || !isRawTypeOf(ir, exp.getArg(0), ir.getParam(0))) {
            throw GsonReflectGuards.shape(m + " calls " + call.getMethodRef());
        }
    }

    /**
     * A call of ConstructorConstructor#get: the 1-argument get passing its
     * parameter on, or a TypeToken whose raw type the caller tested.
     */
    private static void checkGetCall(JMethod m, Invoke call, JClass constructors, Set<JClass> exempt,
                                     Set<JMethod> adapterTakers) throws StandDown {
        IR ir = m.getIR();
        InvokeExp exp = call.getInvokeExp();
        if (exp.getArgCount() < 1) {
            throw GsonReflectGuards.shape(m + " calls " + call.getMethodRef());
        }
        Var token = exp.getArg(0);
        if (m.getDeclaringClass().equals(constructors) && m.getName().equals(GET)
                && m.getParamCount() == 1 && token == ir.getParam(0)
                && GuardPaths.defs(ir, token).isEmpty()) {
            return;
        }
        List<Stmt> tokenDefs = GuardPaths.defs(ir, token);
        if (tokenDefs.size() > 1 || ir.isParam(token) && !tokenDefs.isEmpty()) {
            throw GsonReflectGuards.shape("argument of " + call + " in " + m + " is defined more than once");
        }
        if (tokenDefs.size() == 1 && isTokenOfClassParam(ir, tokenDefs.get(0))) {
            adapterTakers.add(m);
            return;
        }
        List<Invoke> tests = ir.invokes(false).filter(test -> test.getResult() != null
                && test.getInvokeExp().getArgCount() == 1
                && isRawTypeOf(ir, test.getInvokeExp().getArg(0), token)).toList();
        // the anonymous test first: with it, no class need be exempt (create
        // also tests Object.class.isAssignableFrom(raw) before it)
        for (Invoke test : tests) {
            if (GsonReflectGuards.isCall(test, REFLECTION_HELPER, ANON_TEST)
                    && !GuardPaths.reachable(ir, test.getResult(), true, s -> false).contains(call)) {
                return;
            }
        }
        for (Invoke test : tests) {
            JClass tested = GsonReflectGuards.isCall(test, CLASS, "isAssignableFrom")
                    ? literalClass(ir, GsonReflectGuards.base(test)) : null;
            if (tested != null
                    && !GuardPaths.reachable(ir, test.getResult(), false, s -> false).contains(call)) {
                exempt.add(tested);
                return;
            }
        }
        throw GsonReflectGuards.shape(call + " in " + m + " passes a TypeToken whose raw type is not tested");
    }

    /**
     * The method takes a Class parameter 1 to a TypeToken; every call of it
     * in gson passes the result of {@code JsonAdapter.value()}, and nothing
     * outside gson names it.
     */
    private static void checkAdapterTaker(JMethod taker, List<JClass> gson, GsonReflectGuards.World world)
            throws StandDown {
        if (!taker.isPrivate() || !taker.isStatic()) {
            throw GsonReflectGuards.shape(taker + " passes its Class parameter to get and is not private static");
        }
        world.refuse(taker.getDeclaringClass().getName(), taker.getName());
        world.refuseString(taker.getName());
        GsonReflectGuards.refuseGsonHandles(gson, taker.getDeclaringClass(), Set.of(taker.getName()));
        for (JMethod m : GsonReflectGuards.bodies(gson)) {
            for (Invoke call : m.getIR().invokes(false).toList()) {
                if (call.isDynamic() || !call.getMethodRef().getName().equals(taker.getName())
                        || !call.getMethodRef().getDeclaringClass().equals(taker.getDeclaringClass())) {
                    continue;
                }
                Var value = call.getInvokeExp().getArg(1);
                List<Stmt> defs = GuardPaths.defs(m.getIR(), value);
                if (defs.size() != 1 || !(defs.get(0) instanceof Invoke def)
                        || !GsonReflectGuards.isCall(def, JSON_ADAPTER, "value")) {
                    throw GsonReflectGuards.shape(call + " in " + m + " passes no JsonAdapter.value()");
                }
            }
        }
    }

    /**
     * The values of every {@code @JsonAdapter} of a class or field.
     */
    private static void collectAdapterValues(List<JClass> all, Set<String> values) throws StandDown {
        for (JClass c : all) {
            addAdapterValue(c.getAnnotation(JSON_ADAPTER), c, values);
            for (JField f : c.getDeclaredFields()) {
                addAdapterValue(f.getAnnotation(JSON_ADAPTER), c, values);
            }
        }
    }

    private static void addAdapterValue(@Nullable Annotation annotation, JClass c, Set<String> values)
            throws StandDown {
        if (annotation == null) {
            return;
        }
        if (!(annotation.getElement("value") instanceof ClassElement value)) {
            throw GsonReflectGuards.shape("a JsonAdapter in " + c + " has no class value");
        }
        values.add(value.classDescriptor());
    }

    /**
     * isAnonymousOrNonStaticLocal tests its parameter with
     * {@code Class.isAnonymousClass}, {@code Class.isLocalClass} and
     * {@code ReflectionHelper.isStatic}.
     */
    private static void checkAnonymousTest(JMethod test) throws StandDown {
        Var param = test.getIR().getParam(0);
        Set<String> seen = Sets.newSet();
        for (Invoke call : test.getIR().invokes(false).toList()) {
            InvokeExp exp = call.getInvokeExp();
            if (GsonReflectGuards.base(call) == param || exp.getArgCount() == 1 && exp.getArg(0) == param) {
                seen.add(call.getMethodRef().getName());
            }
        }
        if (!seen.containsAll(Set.of("isAnonymousClass", "isLocalClass", "isStatic"))) {
            throw GsonReflectGuards.shape(test + " tests " + seen);
        }
    }

    /**
     * @return whether {@code raw} is defined only by
     * {@code token.getRawType()}
     */
    private static boolean isRawTypeOf(IR ir, Var raw, Var token) {
        List<Stmt> defs = GuardPaths.defs(ir, raw);
        return defs.size() == 1 && GsonReflectGuards.isRawTypeCall(defs.get(0))
                && GsonReflectGuards.base((Invoke) defs.get(0)) == token;
    }

    /**
     * @return whether the statement is {@code TypeToken.get(c)} of the
     * Class parameter 1 (never assigned)
     */
    private static boolean isTokenOfClassParam(IR ir, Stmt def) {
        if (!(def instanceof Invoke call) || !GsonReflectGuards.isCall(call, TYPE_TOKEN, GET)
                || call.getInvokeExp().getArgCount() != 1 || ir.getParams().size() < 2) {
            return false;
        }
        Var arg = call.getInvokeExp().getArg(0);
        return arg == ir.getParam(1) && arg.getType().getName().equals(CLASS)
                && GuardPaths.defs(ir, arg).isEmpty();
    }

    private static @Nullable JClass literalClass(IR ir, @Nullable Var var) {
        if (var == null) {
            return null;
        }
        if (var.isConst()) {
            return var.getConstValue() instanceof ClassLiteral literal
                    && literal.getTypeValue() instanceof pascal.taie.language.type.ClassType type
                    ? type.getJClass() : null;
        }
        List<Stmt> defs = GuardPaths.defs(ir, var);
        return defs.size() == 1 && defs.get(0) instanceof AssignLiteral assign
                && assign.getRValue() instanceof ClassLiteral literal
                && literal.getTypeValue() instanceof pascal.taie.language.type.ClassType type
                ? type.getJClass() : null;
    }

    // ---------------------------------------------------------------- common

    /**
     * @return whether a supertype of the class (itself included) is phantom
     */
    private static boolean reachesPhantom(JClass c) {
        Set<JClass> seen = Sets.newSet();
        Deque<JClass> work = new ArrayDeque<>();
        work.add(c);
        while (!work.isEmpty()) {
            JClass k = work.poll();
            if (!seen.add(k)) {
                continue;
            }
            if (k.isPhantom()) {
                return true;
            }
            if (k.getSuperClass() != null) {
                work.add(k.getSuperClass());
            }
            work.addAll(k.getInterfaces());
        }
        return false;
    }

    /**
     * @return whether the class file of the class has an EnclosingMethod
     * attribute and its own InnerClasses entry (the flags
     * {@code Class.getModifiers} answers) has no ACC_STATIC; false without
     * a class file read by ASM
     */
    static boolean isAnonymousOrNonStaticLocal(JClass c) {
        if (!(c.getClassSource() instanceof AsmClassSource source)) {
            return false;
        }
        ClassReader reader = source.reader();
        String self = reader.getClassName();
        boolean[] enclosed = new boolean[1];
        boolean[] statik = new boolean[1];
        reader.accept(new ClassVisitor(Opcodes.ASM9) {
            @Override
            public void visitOuterClass(String owner, String name, String descriptor) {
                enclosed[0] = true;
            }

            @Override
            public void visitInnerClass(String name, String outerName, String innerName, int access) {
                if (self.equals(name) && (access & Opcodes.ACC_STATIC) != 0) {
                    statik[0] = true;
                }
            }
        }, ClassReader.SKIP_CODE | ClassReader.SKIP_DEBUG | ClassReader.SKIP_FRAMES);
        return enclosed[0] && !statik[0];
    }
}
