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
import pascal.taie.ir.exp.FieldAccess;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.FieldRef;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

/**
 * Option {@code gson-bound-fields-instance-only} (no premise): the
 * {@code Field.get} in {@code BoundField#write} and the {@code Field.set} in
 * {@code BoundField#readIntoField} of the pinned gson's
 * {@code ReflectiveTypeAdapterFactory} access only fields the Excluder of
 * the factory admits. {@code getBoundFields} binds a field only if
 * {@code includeField(field, true)} or {@code includeField(field, false)}
 * holds, and {@code Excluder#excludeField} excludes in both directions
 * every field with a modifier in the exclusion mask and every synthetic
 * field. The mask is the constant {@code Excluder#<init>} stores (read from
 * the IR); only {@code Excluder#withModifiers} stores another one, called
 * only by {@code GsonBuilder#excludeFieldsWithModifiers}. So when no class
 * outside gson refers to either method, the two sites never access a field
 * with a modifier of the mask (static and transient in the pinned gson) or a
 * synthetic field.
 * <p>
 * Checks, any failure stands the option down with one log line: the gson
 * class files are those of the pinned gson (SD1, the pins of option
 * {@code gson-read-closure}); the mask is one constant store in
 * {@code Excluder#<init>}; gson stores {@code Excluder.modifiers} only in
 * {@code <init>} and {@code withModifiers} and calls {@code withModifiers}
 * and {@code excludeFieldsWithModifiers} only from
 * {@code excludeFieldsWithModifiers}; no class outside gson has a method
 * reference, method handle constant or string constant naming either
 * method; and the two sites have the shape of the pinned gson (the
 * {@code Field} receiver is {@code this.field} of {@code BoundField}, a
 * final field stored only by the constructor of {@code BoundField}). The
 * {@code Field.get} of {@code EnumTypeAdapter} (enum constants, static by
 * design) is not one of the sites.
 */
public final class GsonBoundFields {

    public static final String OPTION = "gson-bound-fields-instance-only";

    private static final Logger logger = LoggerFactory.getLogger(GsonBoundFields.class);

    private static final String EXCLUDER = "com.google.gson.internal.Excluder";

    private static final String BOUND_FIELD =
            "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$BoundField";

    private static final String FIELD = "java.lang.reflect.Field";

    private static final String WITH_MODIFIERS = "withModifiers";

    private static final String EXCLUDE_FIELDS_WITH_MODIFIERS = "excludeFieldsWithModifiers";

    /**
     * The names of the methods that change the exclusion mask.
     */
    private static final Set<String> MASK_SETTERS = Set.of(WITH_MODIFIERS, EXCLUDE_FIELDS_WITH_MODIFIERS);

    private final Set<Invoke> sites;

    private final int excludedModifiers;

    private GsonBoundFields(Set<Invoke> sites, int excludedModifiers) {
        this.sites = sites;
        this.excludedModifiers = excludedModifiers;
    }

    /**
     * Runs the checks.
     *
     * @param pins the result of SD1 ({@link GsonReadClosure#checkPins}),
     *             taken before any IR of a gson class was built
     * @return the rule, or null when it stands down (logged)
     */
    public static @Nullable GsonBoundFields build(ClassHierarchy hierarchy,
                                                  GsonReadClosure.PinCheck pins) {
        try {
            GsonBoundFields rule = check(hierarchy, pins);
            logger.info("{}: on, sites {} access no field with a modifier of mask {}"
                    + " and no synthetic field", OPTION, rule.sites, rule.excludedModifiers);
            return rule;
        } catch (StandDown e) {
            logger.info("{} stands down (option off for this solve): {}", OPTION, e.getMessage());
            return null;
        }
    }

    private static GsonBoundFields check(ClassHierarchy hierarchy, GsonReadClosure.PinCheck pins)
            throws StandDown {
        StandDown failure = pins.failure(OPTION);
        if (failure != null) {
            throw failure;
        }
        List<JClass> gson = hierarchy.allClasses().filter(GsonModel::isGson).toList();
        int mask = GsonModel.excluderMask(hierarchy);
        checkMaskWriters(gson);
        checkWorld(hierarchy);
        return new GsonBoundFields(Set.copyOf(sites(hierarchy, gson)), mask);
    }

    /**
     * Inside gson: {@code Excluder.modifiers} is stored only in
     * {@code Excluder#<init>} and {@code Excluder#withModifiers}, and the
     * mask setters are called only from
     * {@code excludeFieldsWithModifiers}.
     */
    private static void checkMaskWriters(List<JClass> gson) throws StandDown {
        for (JClass c : gson) {
            for (JMethod m : c.getDeclaredMethods()) {
                if (m.isAbstract() || m.isNative()) {
                    continue;
                }
                for (Stmt stmt : m.getIR().getStmts()) {
                    if (stmt instanceof StoreField store) {
                        FieldRef ref = store.getFieldRef();
                        if (ref.getDeclaringClass().getName().equals(EXCLUDER)
                                && ref.getName().equals("modifiers")
                                && !(c.getName().equals(EXCLUDER)
                                && (m.isConstructor() || m.getName().equals(WITH_MODIFIERS)))) {
                            throw shape(m + " stores Excluder.modifiers");
                        }
                    } else if (stmt instanceof Invoke invoke && !invoke.isDynamic()
                            && MASK_SETTERS.contains(invoke.getMethodRef().getName())
                            && GsonModel.isGson(invoke.getMethodRef().getDeclaringClass())
                            && !m.getName().equals(EXCLUDE_FIELDS_WITH_MODIFIERS)) {
                        throw shape(m + " calls " + invoke.getMethodRef());
                    }
                }
            }
        }
    }

    /**
     * Outside gson: no method reference, method handle constant or string
     * constant names a mask setter.
     */
    private static void checkWorld(ClassHierarchy hierarchy) throws StandDown {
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
                public void string(String value) {
                    if (found[0] == null && MASK_SETTERS.contains(value)) {
                        found[0] = c + " has the string constant " + value;
                    }
                }

                private void check(String owner, String name, String what) {
                    if (found[0] == null && MASK_SETTERS.contains(name)
                            && owner.replace('/', '.').startsWith(GsonModel.PREFIX)) {
                        found[0] = c + " has " + what + owner + "#" + name;
                    }
                }
            });
            if (found[0] != null) {
                throw new StandDown("SD-MASK", found[0]);
            }
        }
    }

    /**
     * @return the {@code Field.get} in {@code write} and the
     * {@code Field.set} in {@code readIntoField} of the subclasses of
     * {@code BoundField}, each on {@code this.field}
     */
    private static Set<Invoke> sites(ClassHierarchy hierarchy, List<JClass> gson)
            throws StandDown {
        JClass boundField = hierarchy.getClass(BOUND_FIELD);
        JField field = boundField == null ? null : boundField.getDeclaredField("field");
        if (field == null || !field.isFinal() || field.isStatic()
                || !field.getType().getName().equals(FIELD)) {
            throw shape(BOUND_FIELD + ".field");
        }
        for (JClass c : gson) {
            for (JMethod m : c.getDeclaredMethods()) {
                if (!m.isAbstract() && !m.isNative() && storesField(m, field)
                        && !(c == boundField && m.isConstructor())) {
                    throw shape(m + " stores " + BOUND_FIELD + ".field");
                }
            }
        }
        Set<Invoke> getSites = Sets.newSet();
        Set<Invoke> setSites = Sets.newSet();
        for (JClass c : gson) {
            if (c == boundField || !hierarchy.isSubclass(boundField, c)) {
                continue;
            }
            for (JMethod m : c.getDeclaredMethods()) {
                if (m.isAbstract() || m.getParamCount() != 2) {
                    continue;
                }
                if (m.getName().equals("write")) {
                    getSites.addAll(fieldCalls(m, "get", 1, field));
                } else if (m.getName().equals("readIntoField")) {
                    setSites.addAll(fieldCalls(m, "set", 2, field));
                }
            }
        }
        if (getSites.size() != 1 || setSites.size() != 1) {
            throw shape(getSites.size() + " Field.get sites in write and " + setSites.size()
                    + " Field.set sites in readIntoField of BoundField subclasses");
        }
        Set<Invoke> sites = Sets.newSet(getSites);
        sites.addAll(setSites);
        return sites;
    }

    private static boolean storesField(JMethod m, JField field) {
        for (Stmt stmt : m.getIR().getStmts()) {
            if (stmt instanceof StoreField store && store.getFieldRef().resolveNullable() == field) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return the calls of {@code Field#<name>} with {@code args} arguments
     * in the method; each must be on {@code this.field}
     */
    private static List<Invoke> fieldCalls(JMethod m, String name, int args, JField field)
            throws StandDown {
        IR ir = m.getIR();
        List<Invoke> found = new ArrayList<>();
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof Invoke invoke && !invoke.isDynamic()) {
                MethodRef ref = invoke.getMethodRef();
                if (ref.getDeclaringClass().getName().equals(FIELD) && ref.getName().equals(name)
                        && ref.getParameterTypes().size() == args) {
                    if (!(invoke.getInvokeExp() instanceof InvokeInstanceExp exp)
                            || !isThisField(ir, exp.getBase(), field)) {
                        throw shape(m + ": " + invoke + " is not on this.field");
                    }
                    found.add(invoke);
                }
            }
        }
        return found;
    }

    /**
     * @return whether the only definition of the variable loads
     * {@code this.field}
     */
    private static boolean isThisField(IR ir, Var var, JField field) {
        LoadField load = null;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt.getDef().orElse(null) == var) {
                if (load != null || !(stmt instanceof LoadField l)) {
                    return false;
                }
                load = l;
            }
        }
        if (load == null) {
            return false;
        }
        FieldAccess access = load.getFieldAccess();
        return access instanceof InstanceFieldAccess instance
                && instance.getBase() == ir.getThis()
                && load.getFieldRef().resolveNullable() == field;
    }

    private static StandDown shape(String detail) {
        return new StandDown("SD1", "the IR shape differs from the pinned gson: " + detail);
    }

    /**
     * @return whether the call is one of the two sites and gson's Excluder
     * excludes the field there (a modifier of the mask, or synthetic)
     */
    public boolean excludes(Invoke invoke, JField field) {
        return sites.contains(invoke)
                && (field.getModifiers().contains(Modifier.SYNTHETIC)
                || (KeepSet.modifierBits(field.getModifiers()) & excludedModifiers) != 0);
    }

    /**
     * @return the two sites
     */
    Set<Invoke> sites() {
        return sites;
    }
}
