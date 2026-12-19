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
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.FieldAccess;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Option {@code gson-reflect-guards} (owner ruling S118-P25, no premise):
 * three member lookups of the pinned gson run only on the classes gson's own
 * guards let through; the Class objects of other classes give no members
 * there.
 * <ul>
 * <li>RECORD: the {@code Class.getMethod} of
 * {@code ReflectionHelper$RecordSupportedHelper#getAccessor} looks up only
 * classes whose superclass chain holds {@code java.lang.Record}. Its only
 * caller {@code ReflectionHelper#getAccessor} passes its own parameter on;
 * that one is called only by {@code ReflectiveTypeAdapterFactory
 * #getBoundFields}, under its {@code isRecord} parameter, on {@code raw},
 * which is the {@code raw} parameter or the raw type of the TypeToken of the
 * generic superclass of {@code raw} (its superclass). Every call of
 * {@code getBoundFields} passes {@code isRecord} as the constant 0, or as 1
 * only where {@code ReflectionHelper.isRecord(raw)} of the same {@code raw}
 * held ({@code Class.isRecord}: the direct superclass is
 * {@code java.lang.Record}).</li>
 * <li>UNSAFE: the {@code Class.getDeclaredConstructors} of
 * {@code ConstructorConstructor#newUnsafeAllocator} runs only when
 * {@code useJdkUnsafe} is false. Every store of a gson field named
 * {@code useJdkUnsafe} stores the constant 1, the value of such a field, or
 * (in a constructor of {@code ConstructorConstructor}, or in the non-public
 * constructor of {@code Gson} that takes it) a parameter every call inside
 * gson passes as 1, as the value of such a field, or as the unassigned flag
 * parameter of such a constructor; no class outside gson calls that
 * constructor (no call, method reference, method handle or string constant
 * naming it) (owner ruling S118-P25 as extended by S124-P14 and S124-P16).
 * Each store into {@code this} in a constructor comes before
 * {@code this} is used otherwise and on every path of a constructor that
 * does not delegate to another one of its class. The one store of another
 * value is in {@code GsonBuilder#disableJdkUnsafe}, which nothing calls: no
 * call inside gson, and no method reference, method handle or string
 * constant naming it (or naming the field) outside gson. So the lookup
 * never runs: it gives nothing. Checked for the constructors that store
 * the parameter: outside gson, no reference to any constructor of
 * {@code ConstructorConstructor} and no string constant of its class name;
 * for a non-public constructor of {@code Gson}, no method reference or
 * method handle constant of it and no string, NameAndType or MethodType
 * constant equal to its descriptor outside gson; for each of them, no
 * method handle constant of it inside gson (the public {@code Gson()},
 * which passes 1, stays callable).</li>
 * <li>ENUM: the {@code Class.getDeclaredFields} of the
 * {@code EnumTypeAdapter} constructor runs on the parameter, which every
 * call passes from another constructor of the class or from a factory where
 * {@code Enum.class.isAssignableFrom(raw)} held for {@code raw} (the raw
 * type of the TypeToken, or its superclass when not an enum): a subclass of
 * {@code Enum}, {@code Enum} itself or {@code Object}.</li>
 * </ul>
 * The gson class files must be those of the pinned gson (the pins of option
 * {@code gson-read-closure}); a failed pin stands the option down. Each
 * guard has its own IR shape checks and outside-gson checks (no method
 * reference or method handle of the guarded gson methods, no string
 * constant naming them or the class of the enum adapter); a failed check
 * stands down that guard with one log line. A class whose superclass chain
 * reaches a phantom class passes every guard.
 */
public final class GsonReflectGuards {

    public static final String OPTION = "gson-reflect-guards";

    private static final Logger logger = LoggerFactory.getLogger(GsonReflectGuards.class);

    private static final String CLASS = "java.lang.Class";

    private static final String TYPE_TOKEN = GsonModel.TYPE_TOKEN;

    private static final String RECORD = "java.lang.Record";

    private static final String ENUM = "java.lang.Enum";

    private static final String OBJECT = "java.lang.Object";

    private static final String REFLECTION_HELPER = "com.google.gson.internal.reflect.ReflectionHelper";

    private static final String RECORD_SUPPORTED_HELPER = REFLECTION_HELPER + "$RecordSupportedHelper";

    private static final String FACTORY = "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory";

    private static final String CONSTRUCTOR_CONSTRUCTOR = "com.google.gson.internal.ConstructorConstructor";

    private static final String GSON_BUILDER = GsonModel.GSON_BUILDER;

    private static final String GSON = "com.google.gson.Gson";

    private static final String ENUM_ADAPTER = "com.google.gson.internal.bind.EnumTypeAdapter";

    private static final String FLAG = "useJdkUnsafe";

    private static final String DISABLE = "disableJdkUnsafe";

    private static final String GET_ACCESSOR = "getAccessor";

    private static final String GET_BOUND_FIELDS = "getBoundFields";

    private static final String INIT = "<init>";

    /**
     * The guards, by name.
     */
    enum Guard { RECORD, UNSAFE, ENUM }

    private final Map<Invoke, Guard> sites;

    private GsonReflectGuards(Map<Invoke, Guard> sites) {
        this.sites = sites;
    }

    /**
     * Runs the checks of each guard.
     *
     * @param pins the result of SD1 ({@link GsonReadClosure#checkPins}),
     *             taken before any IR of a gson class was built
     * @return the guards that hold, or null when none holds (logged)
     */
    public static @Nullable GsonReflectGuards build(ClassHierarchy hierarchy,
                                                    GsonReadClosure.PinCheck pins) {
        StandDown failure = pins.failure(OPTION);
        if (failure != null) {
            logger.info("{} stands down (option off for this solve): {}", OPTION,
                    failure.getMessage());
            return null;
        }
        List<JClass> all = hierarchy.allClasses().toList();
        List<JClass> gson = all.stream().filter(GsonModel::isGson).toList();
        Set<String> names = Sets.newSet(Set.of(GET_ACCESSOR, GET_BOUND_FIELDS, DISABLE, FLAG));
        // the descriptors of the non-public constructors of Gson and the
        // name of ConstructorConstructor (guard UNSAFE refuses them as
        // constants outside gson when a constructor of that class stores the
        // flag from its parameter)
        JClass gsonClass = hierarchy.getClass(GSON);
        if (gsonClass != null) {
            gsonClass.getDeclaredMethods().stream()
                    .filter(m -> m.isConstructor() && !m.isPublic())
                    .forEach(m -> names.add(ConstantScan.descriptor(m)));
        }
        names.add(CONSTRUCTOR_CONSTRUCTOR);
        names.add(CONSTRUCTOR_CONSTRUCTOR.replace('.', '/'));
        for (JClass c : gson) {
            if (c.getName().equals(ENUM_ADAPTER) || c.getName().startsWith(ENUM_ADAPTER + "$")) {
                names.add(c.getName());
                names.add(ConstantScan.internalName(c));
            }
        }
        World world = World.scan(all, names);
        Map<Invoke, Guard> sites = Maps.newLinkedHashMap();
        for (Guard guard : Guard.values()) {
            try {
                Invoke site = switch (guard) {
                    case RECORD -> checkRecord(hierarchy, gson, world);
                    case UNSAFE -> checkUnsafe(hierarchy, gson, world);
                    case ENUM -> checkEnum(hierarchy, gson, world);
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
        logger.info("{}: on, guarded sites {}", OPTION, sites);
        return new GsonReflectGuards(sites);
    }

    /**
     * @return whether the guarded member lookup {@code invoke} gives no
     * member of {@code clazz}
     */
    public boolean drops(Invoke invoke, JClass clazz) {
        Guard guard = sites.get(invoke);
        if (guard == null) {
            return false;
        }
        return switch (guard) {
            case RECORD -> !reaches(clazz, RECORD);
            case UNSAFE -> true;
            case ENUM -> !reaches(clazz, ENUM) && !clazz.getName().equals(OBJECT);
        };
    }

    /**
     * @return the names of the guards that hold
     */
    Set<String> activeGuards() {
        Set<String> out = Sets.newSet();
        sites.values().forEach(g -> out.add(g.name()));
        return out;
    }

    /**
     * @return whether the superclass chain of the class holds the named
     * class or a phantom class (unknown supertypes)
     */
    static boolean reaches(JClass c, String name) {
        for (JClass k = c; k != null; k = k.getSuperClass()) {
            if (k.isPhantom() || k.getName().equals(name)) {
                return true;
            }
        }
        return false;
    }

    // ---------------------------------------------------------------- RECORD

    private static Invoke checkRecord(ClassHierarchy hierarchy, List<JClass> gson, World world)
            throws StandDown {
        world.refuse(REFLECTION_HELPER, GET_ACCESSOR);
        world.refuse(RECORD_SUPPORTED_HELPER, GET_ACCESSOR);
        world.refuse(FACTORY, GET_BOUND_FIELDS);
        world.refuseString(GET_ACCESSOR);
        world.refuseString(GET_BOUND_FIELDS);
        refuseGsonHandles(gson, null, Set.of(GET_ACCESSOR, GET_BOUND_FIELDS));
        JMethod accessor = method(hierarchy, RECORD_SUPPORTED_HELPER, GET_ACCESSOR, 2);
        Invoke site = only(calls(accessor, CLASS, "getMethod"), accessor);
        if (base(site) != accessor.getIR().getParam(0)) {
            throw shape(site + " is not on parameter 0 of " + accessor);
        }
        JMethod helperAccessor = method(hierarchy, REFLECTION_HELPER, GET_ACCESSOR, 2);
        JMethod bound = method(hierarchy, FACTORY, GET_BOUND_FIELDS, 5);
        if (!bound.getParamType(2).getName().equals(CLASS)
                || !bound.getParamType(4).getName().equals("boolean")) {
            throw shape(bound + " parameters");
        }
        for (JMethod m : bodies(gson)) {
            IR ir = m.getIR();
            for (Invoke call : ir.invokes(false).toList()) {
                MethodRef ref = call.getMethodRef();
                if (!GsonModel.isGson(ref.getDeclaringClass())) {
                    continue;
                }
                if (ref.getName().equals(GET_ACCESSOR)) {
                    checkAccessorCall(m, call, helperAccessor, bound);
                } else if (ref.getName().equals(GET_BOUND_FIELDS)) {
                    checkBoundFieldsCall(m, call);
                }
            }
        }
        JMethod isRecord = method(hierarchy, REFLECTION_HELPER, "isRecord", 1);
        boolean forwards = isRecord.getIR().invokes(false).anyMatch(call ->
                call.getMethodRef().getName().equals("isRecord")
                        && call.getInvokeExp().getArgCount() == 1
                        && call.getInvokeExp().getArg(0) == isRecord.getIR().getParam(0));
        if (!forwards) {
            throw shape(isRecord + " does not pass its parameter to isRecord");
        }
        return site;
    }

    private static void checkAccessorCall(JMethod m, Invoke call, JMethod helperAccessor,
                                          JMethod bound) throws StandDown {
        IR ir = m.getIR();
        Var raw = call.getInvokeExp().getArgCount() == 2 ? call.getInvokeExp().getArg(0) : null;
        if (m.equals(helperAccessor) && raw == ir.getParam(0)) {
            return;
        }
        if (!m.equals(bound) || raw == null) {
            throw shape(m + " calls " + call.getMethodRef());
        }
        Var param = ir.getParam(2);
        for (Stmt def : GuardPaths.defs(ir, raw)) {
            if (!(def instanceof Copy copy && copy.getRValue() == param) && !isRawTypeCall(def)) {
                throw shape("argument of " + call + " in " + m + " is defined by " + def);
            }
        }
        if (raw != param && GuardPaths.defs(ir, raw).isEmpty()) {
            throw shape("argument of " + call + " in " + m + " is undefined");
        }
        if (GuardPaths.reachable(ir, ir.getParam(4), false, s -> false).contains(call)) {
            throw shape(call + " in " + m + " runs when isRecord is false");
        }
    }

    private static void checkBoundFieldsCall(JMethod m, Invoke call) throws StandDown {
        IR ir = m.getIR();
        InvokeExp exp = call.getInvokeExp();
        if (exp.getArgCount() != 5) {
            throw shape(m + " calls " + call.getMethodRef());
        }
        Integer isRecord = GuardPaths.intConstant(ir, exp.getArg(4));
        if (isRecord != null && isRecord == 0) {
            return;
        }
        Var raw = exp.getArg(2);
        if (isRecord == null || isRecord != 1 || GuardPaths.defs(ir, raw).size() > 1) {
            throw shape(call + " in " + m + " passes isRecord other than 0 or 1 for one raw");
        }
        for (Invoke test : ir.invokes(false).toList()) {
            MethodRef ref = test.getMethodRef();
            if (ref.getDeclaringClass().getName().equals(REFLECTION_HELPER)
                    && ref.getName().equals("isRecord") && test.getResult() != null
                    && test.getInvokeExp().getArg(0) == raw
                    && !GuardPaths.reachable(ir, test.getResult(), false, s -> false).contains(call)) {
                return;
            }
        }
        throw shape(call + " in " + m + " passes isRecord 1 without ReflectionHelper.isRecord(raw)");
    }

    // ---------------------------------------------------------------- UNSAFE

    private static Invoke checkUnsafe(ClassHierarchy hierarchy, List<JClass> gson, World world)
            throws StandDown {
        world.refuse(GSON_BUILDER, DISABLE);
        world.refuse(CONSTRUCTOR_CONSTRUCTOR, INIT);
        world.refuseString(DISABLE);
        world.refuseString(FLAG);
        refuseGsonHandles(gson, null, Set.of(DISABLE));
        Map<JMethod, Integer> flagParams = Maps.newMap();
        for (JMethod m : bodies(gson)) {
            IR ir = m.getIR();
            for (Stmt stmt : ir.getStmts()) {
                if (stmt instanceof Invoke call && !call.isDynamic()
                        && call.getMethodRef().getName().equals(DISABLE)) {
                    throw shape(m + " calls " + call.getMethodRef());
                }
                if (stmt instanceof StoreField store && isFlag(store.getFieldAccess())) {
                    checkFlagStore(m, store, flagParams);
                }
            }
        }
        for (JMethod m : bodies(gson)) {
            for (Invoke call : m.getIR().invokes(false).toList()) {
                JMethod callee = call.getMethodRef().resolveNullable();
                Integer index = callee == null ? null : flagParams.get(callee);
                Var arg = index == null ? null : call.getInvokeExp().getArg(index);
                if (arg != null && !isTrue(m.getIR(), arg) && !isFlagParam(m, arg, flagParams)) {
                    throw shape(call + " in " + m + " passes useJdkUnsafe that may be false");
                }
            }
        }
        for (JMethod m : flagParams.keySet()) {
            refuseFlagConstructor(gson, world, m);
        }
        checkConstructorsStore(gson);
        JMethod allocator = method(hierarchy, CONSTRUCTOR_CONSTRUCTOR, "newUnsafeAllocator", 1);
        IR ir = allocator.getIR();
        Invoke site = only(calls(allocator, CLASS, "getDeclaredConstructors"), allocator);
        Var flag = null;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof LoadField load && isFlag(load.getFieldAccess())) {
                if (flag != null) {
                    throw shape(allocator + " reads useJdkUnsafe twice");
                }
                flag = load.getLValue();
            }
        }
        if (flag == null || GuardPaths.defs(ir, flag).size() != 1
                || GuardPaths.reachable(ir, flag, true, s -> false).contains(site)) {
            throw shape(site + " in " + allocator + " runs when useJdkUnsafe is true");
        }
        return site;
    }

    private static boolean isFlag(FieldAccess access) {
        return access.getFieldRef().getName().equals(FLAG)
                && GsonModel.isGson(access.getFieldRef().getDeclaringClass());
    }

    private static void checkFlagStore(JMethod m, StoreField store, Map<JMethod, Integer> flagParams)
            throws StandDown {
        JClass owner = m.getDeclaringClass();
        if (owner.getName().equals(GSON_BUILDER) && m.getName().equals(DISABLE)) {
            // the one store of false, in the method nothing calls (checked)
            return;
        }
        if (store.isStatic()) {
            throw shape(m + " stores a static useJdkUnsafe");
        }
        IR ir = m.getIR();
        Var value = store.getRValue();
        if (isTrue(ir, value)) {
            return;
        }
        if (ir.isParam(value) && m.isConstructor()
                && (owner.getName().equals(CONSTRUCTOR_CONSTRUCTOR)
                || owner.getName().equals(GSON) && !m.isPublic())
                && GuardPaths.defs(ir, value).isEmpty()) {
            Integer index = ir.getParams().indexOf(value);
            Integer earlier = flagParams.putIfAbsent(m, index);
            if (earlier != null && !earlier.equals(index)) {
                throw shape(m + " stores useJdkUnsafe from two parameters");
            }
            return;
        }
        throw shape(m + " stores useJdkUnsafe from " + value);
    }

    /**
     * @return whether {@code var} is the flag parameter of {@code m} (a
     * constructor whose parameter store of the flag is accepted, so every
     * call passes 1, a flag value or the flag parameter of its own such
     * constructor, checked call by call); that parameter is never assigned
     * in {@code m} ({@link #checkFlagStore} records only an unassigned one).
     * By induction over the calls on the stack its value is then 1 or the
     * value of a flag field too (owner ruling S124-P16; gson 2.13.2: the Gson
     * constructor passes its parameter on to
     * {@code new ConstructorConstructor})
     */
    private static boolean isFlagParam(JMethod m, Var var, Map<JMethod, Integer> flagParams) {
        Integer index = flagParams.get(m);
        IR ir = m.getIR();
        return index != null && ir.isParam(var) && ir.getParams().indexOf(var) == index;
    }

    /**
     * Stands the guard down if anything but a call inside gson names the
     * constructor {@code ctor} (of ConstructorConstructor, or the non-public
     * one of Gson) that stores the flag from its parameter (owner ruling
     * S124-P14): outside gson a method reference or method handle constant
     * of it; as the string constant naming it, for Gson a string,
     * NameAndType or MethodType constant equal to its descriptor (by
     * descriptor alone, whatever member it belongs to: stricter than the
     * ruling), for ConstructorConstructor a string constant of the class
     * name (dotted or internal; its descriptor alone is too common to
     * refuse: the JDK has NameAndType constants of it); inside gson a
     * method handle constant of it (its calls inside gson are checked to
     * pass 1, the flag or the unassigned flag parameter of such a
     * constructor; a handle would bypass that check).
     */
    private static void refuseFlagConstructor(List<JClass> gson, World world, JMethod ctor)
            throws StandDown {
        String desc = ConstantScan.descriptor(ctor);
        world.refuse(ctor.getDeclaringClass().getName(), INIT, desc);
        if (ctor.getDeclaringClass().getName().equals(GSON)) {
            world.refuseString(desc);
            world.refuseType(desc);
        } else {
            world.refuseString(CONSTRUCTOR_CONSTRUCTOR);
            world.refuseString(CONSTRUCTOR_CONSTRUCTOR.replace('.', '/'));
        }
        String owner = ConstantScan.internalName(ctor.getDeclaringClass());
        String[] found = new String[1];
        for (JClass c : gson) {
            ConstantScan.scan(c, new ConstantScan.Visitor() {
                @Override
                public void methodRef(String refOwner, String name, String refDesc) {
                }

                @Override
                public void methodHandle(String refOwner, String name, String refDesc) {
                    if (found[0] == null && refOwner.equals(owner) && name.equals(INIT)
                            && refDesc.equals(desc)) {
                        found[0] = c + " has a method handle constant of " + ctor;
                    }
                }

                @Override
                public void string(String value) {
                }
            });
            if (found[0] != null) {
                throw shape(found[0]);
            }
        }
    }

    /**
     * @return whether the variable holds 1 or the value of a gson field
     * named useJdkUnsafe, at each definition
     */
    private static boolean isTrue(IR ir, Var var) {
        Integer value = GuardPaths.intConstant(ir, var);
        if (value != null) {
            return value == 1;
        }
        List<Stmt> defs = GuardPaths.defs(ir, var);
        if (defs.isEmpty()) {
            return false;
        }
        for (Stmt def : defs) {
            if (!(def instanceof LoadField load && isFlag(load.getFieldAccess()))) {
                return false;
            }
        }
        return true;
    }

    /**
     * Each constructor of a gson class that declares an instance field
     * named useJdkUnsafe stores it into {@code this} on every path (unless
     * it delegates to another constructor of its class), before any other
     * use of {@code this} than its constructor call and its field stores,
     * and before any read of the field.
     */
    private static void checkConstructorsStore(List<JClass> gson) throws StandDown {
        for (JClass c : gson) {
            JField field = c.getDeclaredField(FLAG);
            if (field == null) {
                continue;
            }
            if (field.isStatic()) {
                throw shape(field + " is static");
            }
            for (JMethod m : c.getDeclaredMethods()) {
                if (m.isConstructor()) {
                    checkConstructorStore(c, m);
                }
            }
        }
    }

    private static void checkConstructorStore(JClass c, JMethod m) throws StandDown {
        IR ir = m.getIR();
        Var self = ir.getThis();
        Set<Stmt> before = GuardPaths.reachable(ir, null, false,
                s -> s instanceof StoreField store && !store.isStatic() && isFlag(store.getFieldAccess())
                        && ((InstanceFieldAccess) store.getFieldAccess()).getBase() == self
                        || isDelegation(c, s, self));
        for (Stmt s : before) {
            if (s instanceof Return) {
                throw shape(m + " returns without storing useJdkUnsafe");
            }
            if (s instanceof LoadField load && isFlag(load.getFieldAccess())
                    && load.getFieldAccess() instanceof InstanceFieldAccess access
                    && access.getBase() == self) {
                throw shape(m + " reads useJdkUnsafe before storing it");
            }
            if (s.getUses().contains(self) && !isSuperCall(s, self) && !isFieldOfThis(s, self)) {
                throw shape(m + " uses this before storing useJdkUnsafe: " + s);
            }
        }
    }

    /**
     * @return whether the statement reads a field of {@code this} or stores
     * a value other than {@code this} into one
     */
    private static boolean isFieldOfThis(Stmt s, @Nullable Var self) {
        if (s instanceof LoadField load) {
            return load.getFieldAccess() instanceof InstanceFieldAccess access
                    && access.getBase() == self;
        }
        return s instanceof StoreField store && store.getRValue() != self
                && store.getFieldAccess() instanceof InstanceFieldAccess access
                && access.getBase() == self;
    }

    private static boolean isDelegation(JClass c, Stmt s, @Nullable Var self) {
        return isSuperCall(s, self) && ((Invoke) s).getMethodRef().getDeclaringClass().equals(c);
    }

    private static boolean isSuperCall(Stmt s, @Nullable Var self) {
        return s instanceof Invoke call && call.isSpecial()
                && call.getMethodRef().getName().equals(INIT) && base(call) == self;
    }

    // ---------------------------------------------------------------- ENUM

    private static Invoke checkEnum(ClassHierarchy hierarchy, List<JClass> gson, World world)
            throws StandDown {
        world.refuse(ENUM_ADAPTER, INIT);
        world.refuseString(ENUM_ADAPTER);
        world.refuseString(ENUM_ADAPTER.replace('.', '/'));
        JClass adapter = hierarchy.getClass(ENUM_ADAPTER);
        if (adapter == null || !GsonModel.isGson(adapter)) {
            throw shape(ENUM_ADAPTER);
        }
        for (JClass c : gson) {
            if (c.getName().startsWith(ENUM_ADAPTER + "$")) {
                world.refuseString(c.getName());
                world.refuseString(c.getName().replace('.', '/'));
            }
        }
        refuseGsonHandles(gson, adapter, Set.of(INIT));
        List<Invoke> lookups = new ArrayList<>();
        JMethod lookupIn = null;
        for (JMethod m : adapter.getDeclaredMethods()) {
            if (m.isConstructor()) {
                List<Invoke> found = calls(m, CLASS, "getDeclaredFields");
                if (!found.isEmpty()) {
                    lookupIn = m;
                }
                lookups.addAll(found);
            }
        }
        if (lookups.size() != 1 || lookupIn == null || lookupIn.getParamCount() < 1
                || base(lookups.get(0)) != lookupIn.getIR().getParam(0)) {
            throw shape(lookups.size() + " getDeclaredFields calls on parameter 0 in the"
                    + " constructors of " + ENUM_ADAPTER);
        }
        for (JMethod m : bodies(gson)) {
            for (Invoke call : m.getIR().invokes(false).toList()) {
                MethodRef ref = call.getMethodRef();
                if (ref.getName().equals(INIT) && ref.getDeclaringClass().equals(adapter)) {
                    checkEnumConstruction(adapter, m, call);
                }
            }
        }
        return lookups.get(0);
    }

    private static void checkEnumConstruction(JClass adapter, JMethod m, Invoke call)
            throws StandDown {
        IR ir = m.getIR();
        InvokeExp exp = call.getInvokeExp();
        if (exp.getArgCount() < 1) {
            throw shape(call + " in " + m);
        }
        Var raw = exp.getArg(0);
        if (m.getDeclaringClass().equals(adapter) && m.isConstructor() && raw == ir.getParam(0)) {
            return;
        }
        Invoke test = null;
        for (Invoke t : ir.invokes(false).toList()) {
            MethodRef ref = t.getMethodRef();
            if (ref.getDeclaringClass().getName().equals(CLASS)
                    && ref.getName().equals("isAssignableFrom") && t.getResult() != null
                    && t.getInvokeExp().getArg(0) == raw && isEnumLiteral(ir, base(t))) {
                test = t;
            }
        }
        if (test == null) {
            throw shape(call + " in " + m + " has no Enum.class.isAssignableFrom(raw)");
        }
        Set<Stmt> whenFalse = GuardPaths.reachable(ir, test.getResult(), false, s -> false);
        if (whenFalse.contains(call)) {
            throw shape(call + " in " + m + " runs when Enum.class.isAssignableFrom(raw) is false");
        }
        Invoke guard = test;
        // the statements after the test (its successors and on), and those
        // that run before it on some path from the entry
        Set<Stmt> afterTest = GuardPaths.reachableFrom(ir, guard, null, false, s -> false);
        Set<Stmt> beforeTest = GuardPaths.reachable(ir, null, false, s -> s == guard);
        List<Stmt> defs = GuardPaths.defs(ir, raw);
        if (defs.isEmpty()) {
            throw shape("argument of " + call + " in " + m + " is undefined");
        }
        for (Stmt def : defs) {
            boolean rawType = isRawTypeCall(def) || isRawTypeCopy(ir, def);
            boolean superclass = def instanceof Invoke s && isCall(s, CLASS, "getSuperclass")
                    && base(s) == raw;
            if (rawType && !afterTest.contains(def)
                    || superclass && !beforeTest.contains(def) && !whenFalse.contains(def)) {
                continue;
            }
            throw shape("argument of " + call + " in " + m + " is defined by " + def);
        }
    }

    private static boolean isEnumLiteral(IR ir, @Nullable Var var) {
        if (var == null) {
            return false;
        }
        if (var.isConst()) {
            return var.getConstValue() instanceof ClassLiteral literal
                    && literal.getTypeValue().getName().equals(ENUM);
        }
        List<Stmt> defs = GuardPaths.defs(ir, var);
        return defs.size() == 1 && defs.get(0) instanceof AssignLiteral assign
                && assign.getRValue() instanceof ClassLiteral literal
                && literal.getTypeValue().getName().equals(ENUM);
    }

    // ---------------------------------------------------------------- common

    static boolean isRawTypeCall(Stmt def) {
        return def instanceof Invoke call && !call.isDynamic()
                && call.getMethodRef().getName().equals("getRawType")
                && call.getMethodRef().getDeclaringClass().getName().equals(TYPE_TOKEN);
    }

    /**
     * @return whether the statement copies or casts a variable that only
     * a TypeToken#getRawType call defines
     */
    private static boolean isRawTypeCopy(IR ir, Stmt def) {
        Var from;
        if (def instanceof Copy copy) {
            from = copy.getRValue();
        } else if (def instanceof Cast cast) {
            CastExp exp = cast.getRValue();
            from = exp.getValue();
        } else {
            return false;
        }
        List<Stmt> defs = GuardPaths.defs(ir, from);
        return !defs.isEmpty() && defs.stream().allMatch(GsonReflectGuards::isRawTypeCall);
    }

    static boolean isCall(Invoke call, String owner, String name) {
        if (call.isDynamic()) {
            return false;
        }
        MethodRef ref = call.getMethodRef();
        return ref.getDeclaringClass().getName().equals(owner) && ref.getName().equals(name);
    }

    static @Nullable Var base(Invoke call) {
        return call.getInvokeExp() instanceof InvokeInstanceExp exp ? exp.getBase() : null;
    }

    static List<Invoke> calls(JMethod m, String owner, String name) {
        return m.getIR().invokes(false).filter(call -> isCall(call, owner, name)).toList();
    }

    static Invoke only(List<Invoke> calls, JMethod m) throws StandDown {
        if (calls.size() != 1) {
            throw shape(m + " has " + calls.size() + " calls of the guarded lookup");
        }
        return calls.get(0);
    }

    static List<JMethod> bodies(List<JClass> classes) {
        List<JMethod> out = new ArrayList<>();
        for (JClass c : classes) {
            for (JMethod m : c.getDeclaredMethods()) {
                if (!m.isAbstract() && !m.isNative()) {
                    out.add(m);
                }
            }
        }
        return out;
    }

    static JMethod method(ClassHierarchy hierarchy, String className, String name, int params)
            throws StandDown {
        JClass c = hierarchy.getClass(className);
        if (c == null || !GsonModel.isGson(c)) {
            throw shape(className);
        }
        JMethod found = null;
        for (JMethod m : c.getDeclaredMethods()) {
            if (m.getName().equals(name) && m.getParamCount() == params && !m.isAbstract()) {
                if (found != null) {
                    throw shape(className + "#" + name + " is overloaded");
                }
                found = m;
            }
        }
        if (found == null) {
            throw shape(className + "#" + name);
        }
        return found;
    }

    /**
     * Stands down if a gson class has a method handle constant of a gson
     * method of one of the names (declared in {@code owner} when given).
     */
    static void refuseGsonHandles(List<JClass> gson, @Nullable JClass owner,
                                          Set<String> wanted) throws StandDown {
        String internalOwner = owner == null ? null : ConstantScan.internalName(owner);
        String[] found = new String[1];
        for (JClass c : gson) {
            ConstantScan.scan(c, new ConstantScan.Visitor() {
                @Override
                public void methodRef(String refOwner, String name, String desc) {
                }

                @Override
                public void methodHandle(String refOwner, String name, String desc) {
                    if (found[0] == null && wanted.contains(name)
                            && refOwner.startsWith("com/google/gson/")
                            && (internalOwner == null || internalOwner.equals(refOwner))) {
                        found[0] = c + " has a method handle constant of " + refOwner + "#" + name;
                    }
                }

                @Override
                public void string(String value) {
                }
            });
            if (found[0] != null) {
                throw shape(found[0]);
            }
        }
    }

    static StandDown shape(String detail) {
        return new StandDown("SD1", "the IR shape differs from the pinned gson: " + detail);
    }

    /**
     * The constants of the classes outside gson: method references and
     * method handle constants of gson methods, and the string constants.
     */
    static final class World {

        /**
         * The gson members referred to, by {@code owner#name} and by
         * {@code owner#name#desc}.
         */
        private final Map<String, String> gsonRefs = Maps.newMap();

        private final Map<String, String> strings = Maps.newMap();

        private final Map<String, String> types = Maps.newMap();

        /**
         * @param names the string constants to keep, also kept as the type
         *              text of a NameAndType or MethodType constant
         */
        static World scan(List<JClass> all, Set<String> names) {
            World world = new World();
            for (JClass c : all) {
                if (GsonModel.isGson(c)) {
                    continue;
                }
                ConstantScan.scan(c, new ConstantScan.Visitor() {
                    @Override
                    public void methodRef(String owner, String name, String desc) {
                        add(owner, name, desc, "a method reference");
                    }

                    @Override
                    public void methodHandle(String owner, String name, String desc) {
                        add(owner, name, desc, "a method handle constant");
                    }

                    private void add(String owner, String name, String desc, String what) {
                        if (owner.startsWith("com/google/gson/")) {
                            world.gsonRefs.putIfAbsent(owner + "#" + name,
                                    c + " has " + what + " of " + owner + "#" + name);
                            world.gsonRefs.putIfAbsent(owner + "#" + name + "#" + desc,
                                    c + " has " + what + " of " + owner + "#" + name + desc);
                        }
                    }

                    @Override
                    public void string(String value) {
                        if (names.contains(value)) {
                            world.strings.putIfAbsent(value, c + " has the string constant " + value);
                        }
                    }

                    @Override
                    public void typeText(String text) {
                        if (names.contains(text)) {
                            world.types.putIfAbsent(text, c + " has the type constant " + text);
                        }
                    }
                });
            }
            return world;
        }

        void refuse(String owner, String name) throws StandDown {
            String found = gsonRefs.get(owner.replace('.', '/') + "#" + name);
            if (found != null) {
                throw new StandDown("SD-WORLD", found);
            }
        }

        /**
         * Stands down if a class outside gson refers to the gson method
         * {@code owner#name} of the descriptor {@code desc}.
         */
        void refuse(String owner, String name, String desc) throws StandDown {
            String found = gsonRefs.get(owner.replace('.', '/') + "#" + name + "#" + desc);
            if (found != null) {
                throw new StandDown("SD-WORLD", found);
            }
        }

        /**
         * Stands down if a class outside gson has a NameAndType or
         * MethodType constant (in the IR: the method type of an
         * invokedynamic) equal to {@code text}; only texts passed to
         * {@link #scan} as names are kept.
         */
        void refuseType(String text) throws StandDown {
            String found = types.get(text);
            if (found != null) {
                throw new StandDown("SD-WORLD", found);
            }
        }

        void refuseString(String value) throws StandDown {
            String found = strings.get(value);
            if (found != null) {
                throw new StandDown("SD-WORLD", found);
            }
        }
    }
}
