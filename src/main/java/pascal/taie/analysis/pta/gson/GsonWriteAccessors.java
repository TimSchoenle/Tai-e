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
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

/**
 * Option {@code gson-write-accessor-record}: the {@code Method.invoke} of
 * the pinned gson's {@code ReflectiveTypeAdapterFactory$2#write} ({@code accessor.invoke(source)}) runs only record accessors: a target
 * of that call is kept only when it is an instance method without
 * parameters declared by a class whose superclass is
 * {@code java.lang.Record}. Besides, {@code Method.invoke} and
 * {@code Constructor.newInstance} get no call edge into
 * {@code ReflectiveTypeAdapterFactory#getBoundFields},
 * {@code #createBoundField} or the constructor of
 * {@code ReflectiveTypeAdapterFactory$2}, and {@code Field.set} writes
 * nothing into {@code ReflectiveTypeAdapterFactory$2.val$accessor}.
 * <p>
 * Bytecode chain (the pinned gson, pinned): the call's base is a load of the
 * final field {@code val$accessor} of {@code this}; only the constructor of
 * {@code $2} stores that field, and only the private
 * {@code createBoundField} calls that constructor, passing its
 * {@code accessor} parameter, and only the private {@code getBoundFields}
 * calls {@code createBoundField}, with null or, when its {@code isRecord}
 * parameter is true, with {@code ReflectionHelper.getAccessor(raw, field)},
 * that is {@code raw.getMethod(field.getName())} (or a throw), for a
 * non-static declared field of {@code raw}. {@code create} passes true only
 * after {@code ReflectionHelper.isRecord(raw)} ({@code Class.isRecord}), and
 * {@code getBoundFields} walks from {@code raw} to the superclasses, so
 * {@code raw} is the record or {@code java.lang.Record}, which declares no
 * field. A record's instance fields are its components (JLS 8.10.3), each
 * with a public accessor without parameters declared in the record whose
 * name may not be one of {@code Object}'s methods (JLS 8.10.1), so
 * {@code getMethod} returns that accessor. (The JLS binds the compiler: a
 * class file made otherwise, with a Record attribute but no declared
 * accessor, is outside the argument.)
 * <p>
 * Basis, of the form of coordinator ruling S120-C2 (confirmed by the owner,
 * S120-P7): "No code invokes ReflectiveTypeAdapterFactory#getBoundFields,
 * #createBoundField or the ReflectiveTypeAdapterFactory$2 constructor, nor
 * writes ReflectiveTypeAdapterFactory$2.val$accessor, except the pinned gson's
 * own bytecode (no Method.invoke, Constructor.newInstance, MethodHandle,
 * Field.set or Unsafe target of them)."
 * <p>
 * Checks, any failure stands the option down with one log line (it is then
 * off for the solve): SD1, the gson class files are those of the pinned gson
 * (the pins) and {@code $2#write(JsonWriter, Object)} has one
 * {@code Method.invoke}, on a load of {@code this.val$accessor} of type
 * {@code Method}; SD-MEMBER, the methods named above are there; SD-REF, no
 * class outside gson has a method reference or method handle constant of a
 * gson method named {@code getBoundFields} or {@code createBoundField} or
 * of the constructor of {@code $2}, a field reference or field handle
 * constant of {@code val$accessor} of {@code $2}, a string constant
 * {@code getBoundFields}, {@code createBoundField}, {@code val$accessor} or
 * naming {@code $2}, or a Class constant or descriptor naming {@code $2}.
 * A member found by enumeration or by a name in no class file is the
 * residual of the basis.
 */
public final class GsonWriteAccessors {

    public static final String OPTION = "gson-write-accessor-record";

    private static final Logger logger = LoggerFactory.getLogger(GsonWriteAccessors.class);

    private static final String FACTORY = "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory";

    private static final String BOUND = FACTORY + "$2";

    private static final String BOUND_INTERNAL = BOUND.replace('.', '/');

    private static final String ACCESSOR = "val$accessor";

    private static final String GET_BOUND_FIELDS = "getBoundFields";

    private static final String CREATE_BOUND_FIELD = "createBoundField";

    private static final String RECORD = "java.lang.Record";

    private final Invoke site;

    private final Set<JMethod> targets;

    private final JField accessor;

    private GsonWriteAccessors(Invoke site, Set<JMethod> targets, JField accessor) {
        this.site = site;
        this.targets = targets;
        this.accessor = accessor;
    }

    /**
     * Runs the checks.
     *
     * @param pins the result of SD1 ({@link GsonReadClosure#checkPins})
     * @return the rule, or null when it stands down (logged)
     */
    public static @Nullable GsonWriteAccessors build(ClassHierarchy hierarchy,
                                                     GsonReadClosure.PinCheck pins) {
        try {
            StandDown failure = pins.failure(OPTION);
            if (failure != null) {
                throw failure;
            }
            GsonWriteAccessors rule = checkAfterPins(hierarchy);
            logger.info("{}: on, site {} runs only record accessors; no reflective call edge"
                    + " into {}, no Field.set of {}", OPTION, rule.site, rule.targets, rule.accessor);
            return rule;
        } catch (StandDown e) {
            logger.info("{} stands down (option off for this solve): {}", OPTION, e.getMessage());
            return null;
        }
    }

    /**
     * The checks after the pins (which need the class files, so they run
     * before any IR of a gson class is built).
     */
    static GsonWriteAccessors checkAfterPins(ClassHierarchy hierarchy) throws StandDown {
        JClass factory = gsonClass(hierarchy, FACTORY);
        JClass bound = gsonClass(hierarchy, BOUND);
        JField accessor = bound.getDeclaredField(ACCESSOR);
        if (accessor == null || accessor.isStatic()
                || !accessor.getType().getName().equals(ClassNames.METHOD)) {
            throw shape(BOUND + " has no instance field " + ACCESSOR + " of type Method");
        }
        Invoke site = site(bound, accessor);
        List<JMethod> targets = new ArrayList<>();
        for (JMethod m : factory.getDeclaredMethods()) {
            if (m.getName().equals(GET_BOUND_FIELDS) || m.getName().equals(CREATE_BOUND_FIELD)) {
                targets.add(m);
            }
        }
        for (JMethod m : bound.getDeclaredMethods()) {
            if (m.isConstructor()) {
                targets.add(m);
            }
        }
        for (String name : List.of(GET_BOUND_FIELDS, CREATE_BOUND_FIELD, "<init>")) {
            if (targets.stream().noneMatch(m -> m.getName().equals(name))) {
                throw new StandDown("SD-MEMBER", "no method " + name + " in " + factory + " or " + bound);
            }
        }
        checkWorld(hierarchy);
        return new GsonWriteAccessors(site, Set.copyOf(targets), accessor);
    }

    private static JClass gsonClass(ClassHierarchy hierarchy, String name) throws StandDown {
        JClass c = hierarchy.getClass(name);
        if (c == null) {
            throw shape(name + " is missing");
        }
        return c;
    }

    /**
     * @return the one {@code Method.invoke} of {@code $2#write}, whose base
     * is defined only by loads of {@code this.val$accessor}
     */
    private static Invoke site(JClass bound, JField accessor) throws StandDown {
        JMethod write = bound.getDeclaredMethod(Subsignature.get(
                "void write(com.google.gson.stream.JsonWriter,java.lang.Object)"));
        if (write == null || write.isAbstract()) {
            throw shape(bound + " has no write(JsonWriter, Object)");
        }
        IR ir = write.getIR();
        List<Invoke> found = new ArrayList<>();
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof Invoke invoke && !invoke.isDynamic()
                    && invoke.getMethodRef().getDeclaringClass().getName().equals(ClassNames.METHOD)
                    && invoke.getMethodRef().getName().equals("invoke")) {
                found.add(invoke);
            }
        }
        if (found.size() != 1 || !(found.get(0).getInvokeExp() instanceof InvokeInstanceExp exp)) {
            throw shape(found.size() + " Method.invoke calls in " + write);
        }
        if (!isAccessorLoad(ir, exp.getBase(), accessor)) {
            throw shape(found.get(0) + " is not on this." + ACCESSOR);
        }
        return found.get(0);
    }

    /**
     * @return whether {@code var} has a definition and every definition is a
     * load of {@code accessor} of {@code this}
     */
    private static boolean isAccessorLoad(IR ir, Var var, JField accessor) {
        boolean defined = false;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt.getDef().isPresent() && stmt.getDef().get() == var) {
                if (!(stmt instanceof LoadField load
                        && load.getFieldAccess() instanceof InstanceFieldAccess access
                        && access.getBase() == ir.getThis()
                        && load.getFieldRef().resolveNullable() == accessor)) {
                    return false;
                }
                defined = true;
            }
        }
        return defined;
    }

    /**
     * Outside gson: the constants named in the class comment (SD-REF).
     */
    private static void checkWorld(ClassHierarchy hierarchy) throws StandDown {
        Set<String> names = Set.of(GET_BOUND_FIELDS, CREATE_BOUND_FIELD);
        Set<String> strings = Set.of(GET_BOUND_FIELDS, CREATE_BOUND_FIELD, ACCESSOR, BOUND, BOUND_INTERNAL);
        String[] found = new String[1];
        for (JClass c : hierarchy.allClasses().toList()) {
            if (GsonModel.isGson(c)) {
                continue;
            }
            ConstantScan.scan(c, new ConstantScan.Visitor() {
                @Override
                public void methodRef(String owner, String name, String desc) {
                    check(owner, name, "a method reference of ");
                }

                @Override
                public void methodHandle(String owner, String name, String desc) {
                    check(owner, name, "a method handle constant of ");
                }

                @Override
                public void fieldRef(String owner, String name) {
                    check(owner, name, "a field reference of ");
                }

                @Override
                public void string(String value) {
                    if (found[0] == null && strings.contains(value)) {
                        found[0] = c + " has the string constant " + value;
                    }
                }

                @Override
                public void typeText(String text) {
                    if (found[0] == null && (text.equals(BOUND_INTERNAL)
                            || text.contains("L" + BOUND_INTERNAL + ";"))) {
                        found[0] = c + " refers to " + BOUND + " in " + text;
                    }
                }

                private void check(String owner, String name, String what) {
                    if (found[0] == null && (names.contains(name)
                            && owner.replace('/', '.').startsWith(GsonModel.PREFIX)
                            || owner.equals(BOUND_INTERNAL)
                            && (name.equals("<init>") || name.equals(ACCESSOR)))) {
                        found[0] = c + " has " + what + owner + "#" + name;
                    }
                }
            });
            if (found[0] != null) {
                throw new StandDown("SD-REF", found[0]);
            }
        }
    }

    private static StandDown shape(String detail) {
        return new StandDown("SD1", "the IR shape differs from the pinned gson: " + detail);
    }

    /**
     * @return whether a reflective call edge into {@code callee} is dropped
     * (for {@code Method.invoke}: the method after dispatch)
     */
    public boolean drops(JMethod callee) {
        return targets.contains(callee);
    }

    /**
     * @return whether {@code Field.set} of {@code field} writes nothing
     */
    public boolean dropsWrite(JField field) {
        return field == accessor;
    }

    /**
     * @return whether {@code target}, the method a Method object of the
     * {@code Method.invoke} call {@code invoke} names, is dropped there: the
     * call is the site and the target no record accessor
     */
    public boolean dropsTarget(Invoke invoke, JMethod target) {
        return invoke == site && !isRecordAccessor(target);
    }

    /**
     * @return whether {@code m} is an instance method without parameters of
     * a class whose superclass is {@code java.lang.Record}
     */
    static boolean isRecordAccessor(JMethod m) {
        JClass superClass = m.getDeclaringClass().getSuperClass();
        return !m.isStatic() && m.getParamCount() == 0
                && superClass != null && superClass.getName().equals(RECORD);
    }
}
