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
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * The fields that core reflection never returns: {@code Class.getDeclaredFields}
 * and every other lookup of {@code java.lang.Class} take the declared fields of
 * a class through {@code jdk.internal.reflect.Reflection.filterFields}, which
 * leaves out the names its {@code fieldFilterMap} lists for that class (all of
 * them for the wildcard {@code "*"}). So no {@code Field} object of such a field
 * exists in Java code, and {@code Field.get}/{@code set} or
 * {@code sun.misc.Unsafe.objectFieldOffset(Field)} cannot name it.
 * <p>
 * Only the entries that {@code Reflection}'s class initializer stores are read,
 * from the analysed JDK's code: the map is
 * {@code Map.of(class constant, names, ...)}, each names value a
 * {@code Set.of} of string constants or a load of the static field that the
 * initializer stores {@code Set.of("*")} into, and every other store into the
 * map's field passes it through {@code registerFilter}, which only adds an
 * entry to a copy. The entries that other classes register when they are
 * initialized are not read: whether they are there depends on the order of
 * class initialization. A JDK of another shape filters nothing, with one log
 * line.
 */
public final class JdkMemberFilter {

    private static final Logger logger = LogManager.getLogger(JdkMemberFilter.class);

    private static final String REFLECTION = "jdk.internal.reflect.Reflection";

    private static final String WILDCARD = "*";

    private static final JdkMemberFilter NONE = new JdkMemberFilter(Map.of());

    /** The filtered field names by declaring class name. */
    private final Map<String, Set<String>> fields;

    private JdkMemberFilter(Map<String, Set<String>> fields) {
        this.fields = fields;
    }

    /**
     * @return the filter of the analysed JDK, or one that filters nothing when
     * its {@code Reflection} does not have the shape (logged)
     */
    public static JdkMemberFilter of(ClassHierarchy hierarchy) {
        String mismatch = null;
        Map<String, Set<String>> read = null;
        JClass reflection = hierarchy.getJREClass(REFLECTION);
        if (reflection == null || reflection.isPhantom()) {
            mismatch = "no class " + REFLECTION;
        } else {
            JField map = reflection.getDeclaredField("fieldFilterMap");
            if (map == null || !map.isStatic() || !map.isPrivate()) {
                mismatch = "no private static field fieldFilterMap";
            } else {
                read = read(reflection, map);
                if (read == null) {
                    mismatch = "fieldFilterMap is not filled as read";
                }
            }
        }
        if (read == null) {
            logger.info("JDK member filter: off, {}", mismatch);
            return NONE;
        }
        logger.info("JDK member filter: on, {}", read);
        return new JdkMemberFilter(read);
    }

    /**
     * @return whether core reflection never returns {@code field}
     */
    public boolean hides(JField field) {
        Set<String> names = fields.get(field.getDeclaringClass().getName());
        return names != null && (names.contains(WILDCARD) || names.contains(field.getName()));
    }

    /**
     * @return the entries the class initializer stores, or {@code null} when
     * a store into {@code map} does not have the shape
     */
    private static @Nullable Map<String, Set<String>> read(JClass reflection, JField map) {
        Map<String, Set<String>> entries = null;
        for (JMethod method : reflection.getDeclaredMethods()) {
            if (!RelayIr.hasBody(method)) {
                continue;
            }
            IR ir = method.getIR();
            for (Stmt stmt : ir) {
                if (!(stmt instanceof StoreField store) || !RelayIr.isField(store.getFieldRef(), map)) {
                    continue;
                }
                DefinitionStmt<?, ?> def = RelayIr.onlyDefinition(ir, store.getRValue());
                if (method.isStaticInitializer()) {
                    if (entries != null || !RelayIr.isCallOf(def, "java.util.Map", "of")) {
                        return null;
                    }
                    entries = entries(reflection, ir, (Invoke) def);
                    if (entries == null) {
                        return null;
                    }
                } else if (!isAdded(ir, def, map)) {
                    return null;
                }
            }
        }
        return entries;
    }

    /**
     * @return whether {@code def} is {@code registerFilter(map, ...)} of
     * {@code Reflection} on a load of {@code map}
     */
    private static boolean isAdded(IR ir, @Nullable DefinitionStmt<?, ?> def, JField map) {
        return RelayIr.isCallOf(def, REFLECTION, "registerFilter")
                && !((Invoke) def).getInvokeExp().getArgs().isEmpty()
                && RelayIr.onlyDefinition(ir, ((Invoke) def).getInvokeExp().getArg(0)) instanceof LoadField load
                && RelayIr.isField(load.getFieldRef(), map);
    }

    private static @Nullable Map<String, Set<String>> entries(JClass reflection, IR ir, Invoke mapOf) {
        List<Var> args = mapOf.getInvokeExp().getArgs();
        if (args.size() % 2 != 0) {
            return null;
        }
        Map<String, Set<String>> entries = Maps.newMap();
        for (int i = 0; i < args.size(); i += 2) {
            String owner = RelayIr.classConstant(ir, args.get(i));
            Set<String> names = names(reflection, ir, args.get(i + 1));
            if (owner == null || names == null || entries.put(owner, names) != null) {
                return null;
            }
        }
        return Map.copyOf(entries);
    }

    /**
     * @return the names of a {@code Set.of} of string constants, or of a load
     * of a static field of {@code Reflection} that its class initializer
     * stores such a set into, else {@code null}
     */
    private static @Nullable Set<String> names(JClass reflection, IR ir, Var value) {
        DefinitionStmt<?, ?> def = RelayIr.onlyDefinition(ir, value);
        if (def instanceof LoadField load && load.isStatic()
                && load.getFieldRef().getDeclaringClass() == reflection) {
            JField field = load.getFieldRef().resolveNullable();
            return field == null || !field.isFinal() ? null : storedSet(reflection, field);
        }
        return setOf(ir, def);
    }

    private static @Nullable Set<String> storedSet(JClass reflection, JField field) {
        Set<String> names = null;
        for (JMethod method : reflection.getDeclaredMethods()) {
            if (!RelayIr.hasBody(method)) {
                continue;
            }
            IR ir = method.getIR();
            for (Stmt stmt : ir) {
                if (stmt instanceof StoreField store && RelayIr.isField(store.getFieldRef(), field)) {
                    if (!method.isStaticInitializer() || names != null) {
                        return null;
                    }
                    names = setOf(ir, RelayIr.onlyDefinition(ir, store.getRValue()));
                    if (names == null) {
                        return null;
                    }
                }
            }
        }
        return names;
    }

    private static @Nullable Set<String> setOf(IR ir, @Nullable DefinitionStmt<?, ?> def) {
        if (!RelayIr.isCallOf(def, "java.util.Set", "of")) {
            return null;
        }
        Set<String> names = new HashSet<>();
        for (Var arg : ((Invoke) def).getInvokeExp().getArgs()) {
            String name = RelayIr.stringConstant(ir, arg);
            if (name == null) {
                return null;
            }
            names.add(name);
        }
        return Set.copyOf(names);
    }
}
