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
import pascal.taie.ir.exp.FieldAccess;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.InvokeStatic;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;

/**
 * The names of the methods a variable of type {@code Method} can hold when
 * every one of them comes from {@code Class.getDeclaredMethod} or
 * {@code Class.getMethod} with a constant name, as the methods that
 * {@code ObjectStreamClass} invokes do:
 * <pre>
 * private Method readResolveMethod;
 * readResolveMethod = getInheritableMethod(cl, "readResolve", null, Object.class);
 * readResolveMethod = localDesc.readResolveMethod;
 * ... readResolveMethod.invoke(obj, (Object[]) null) ...
 * </pre>
 * Both lookups return only a method whose name equals their argument
 * ({@code Class.searchMethods}, {@code PublicMethods}), and a
 * {@code Method} keeps its name.
 * <p>
 * A definition of the variable is the {@code null} constant, a copy of such
 * a variable, a lookup with a constant name, a call of a static method each
 * of whose returns gives such a variable (there the name may also be a
 * parameter that the method does not write and the call passes a constant
 * for), or a load of a private field of {@code ObjectStreamClass}. Of that
 * field every store counts, and there must be one: the class files can name
 * it only in the nest of its class (JVMS 5.4.4), whose members the Java
 * compiler names after the host. No other class is followed, as a field of
 * another class may also be written by the VM or by reflection of the JDK;
 * the source of ObjectStreamClass (JDK 17, 25) sets these fields by these
 * stores only, and a deserialized descriptor gets them from the local one
 * ({@code initNonProxy}), not from the stream.
 * Every definition counts whatever the order of the statements, so no test
 * of the control flow is needed.
 * <p>
 * Premise, that of option {@code reflection-tested-methods}: no code of the
 * client or its libraries overwrites the private fields of the classes of
 * java.base (by reflection, a var handle or Unsafe).
 */
final class NamedLookups {

    private static final Set<String> LOOKUPS = Set.of("getDeclaredMethod", "getMethod");

    private final ClassHierarchy hierarchy;

    /** The option that turns the rule on, with reflection-tested-methods. */
    static final String OPTION = "reflection-named-lookups";

    private static final String STREAM_CLASS = "java.io.ObjectStreamClass";

    /** Whether only the stores of its nest write the private fields of the class. */
    private final Predicate<JClass> keepsPrivateFields;

    /** The stores of each private field asked for. */
    private final Map<JField, List<StoreField>> storesOf = Maps.newMap();

    NamedLookups(ClassHierarchy hierarchy, Predicate<JClass> keepsPrivateFields) {
        this.hierarchy = hierarchy;
        this.keepsPrivateFields = keepsPrivateFields;
    }

    static NamedLookups of(ClassHierarchy hierarchy) {
        return new NamedLookups(hierarchy, c -> !c.isApplication() && c.getName().equals(STREAM_CLASS));
    }

    /**
     * @return the names of the methods {@code method} can hold, or
     * {@code null} when one of them is not known or it holds none
     */
    @Nullable Set<String> namesOf(IR ir, Var method) {
        Trace trace = new Trace();
        return trace.add(ir, method, null) && !trace.names.isEmpty() ? trace.names : null;
    }

    /**
     * One search back from a variable; what it has visited gives nothing new.
     */
    private final class Trace {

        private final Set<String> names = Sets.newSet();

        private final Set<JField> fields = Sets.newSet();

        /**
         * Adds the names {@code value} can hold.
         *
         * @param call the call that entered the method of {@code ir}, or
         *             {@code null}
         * @return false when one is not known
         */
        private boolean add(IR ir, Var value, @Nullable Invoke call) {
            return add(ir, value, call, Sets.newSet());
        }

        private boolean add(IR ir, Var value, @Nullable Invoke call, Set<Var> seen) {
            if (value.isConst()) {
                return value.getConstValue() instanceof NullLiteral;
            }
            if (ir.isParam(value) || value.equals(ir.getThis())) {
                return false;
            }
            if (!seen.add(value)) {
                return true;
            }
            boolean defined = false;
            for (Stmt stmt : ir) {
                if (stmt.getDef().filter(value::equals).isEmpty()) {
                    continue;
                }
                defined = true;
                if (!addDefinition(ir, stmt, call, seen)) {
                    return false;
                }
            }
            return defined;
        }

        private boolean addDefinition(IR ir, Stmt stmt, @Nullable Invoke call, Set<Var> seen) {
            if (stmt instanceof AssignLiteral literal) {
                return literal.getRValue() instanceof NullLiteral;
            } else if (stmt instanceof Copy copy) {
                return add(ir, copy.getRValue(), call, seen);
            } else if (stmt instanceof LoadField load) {
                return addField(load.getFieldAccess());
            }
            return stmt instanceof Invoke lookup && !lookup.isDynamic()
                    && (addLookup(ir, lookup, call) || call == null && addReturned(lookup));
        }

        /** Adds the name of a lookup in {@code Class}. */
        private boolean addLookup(IR ir, Invoke lookup, @Nullable Invoke call) {
            if (!(lookup.getInvokeExp() instanceof InvokeInstanceExp exp) || exp.getArgCount() != 2
                    || !ClassNames.CLASS.equals(lookup.getMethodRef().getDeclaringClass().getName())
                    || !LOOKUPS.contains(lookup.getMethodRef().getName())) {
                return false;
            }
            Var name = exp.getArg(0);
            if (call != null && ir.isParam(name) && isNeverDefined(ir, name)) {
                name = call.getInvokeExp().getArg(ir.getParams().indexOf(name));
            }
            return name.isConst() && name.getConstValue() instanceof StringLiteral text
                    && addName(text.getString());
        }

        private boolean addName(String name) {
            names.add(name);
            return true;
        }

        private static boolean isNeverDefined(IR ir, Var param) {
            return ir.stmts().allMatch(stmt -> stmt.getDef().filter(param::equals).isEmpty());
        }

        /** Adds what the static method called returns. */
        private boolean addReturned(Invoke call) {
            JMethod callee = call.getInvokeExp() instanceof InvokeStatic
                    ? call.getMethodRef().resolveNullable() : null;
            if (callee == null || !callee.isStatic() || callee.isNative()
                    || callee.getDeclaringClass().isPhantom()) {
                return false;
            }
            IR ir = callee.getIR();
            for (Stmt stmt : ir) {
                if (stmt instanceof Return ret
                        && (ret.getValue() == null || !add(ir, ret.getValue(), call))) {
                    return false;
                }
            }
            return true;
        }

        private boolean addField(FieldAccess access) {
            JField field = access.getFieldRef().resolveNullable();
            if (field == null || !field.isPrivate() || !keepsPrivateFields.test(field.getDeclaringClass())) {
                return false;
            }
            if (!fields.add(field)) {
                return true;
            }
            List<StoreField> stores = storesOf.computeIfAbsent(field, NamedLookups.this::findStores);
            if (stores.isEmpty()) {
                return false;
            }
            for (StoreField store : stores) {
                if (!add(store.getRValue().getMethod().getIR(), store.getRValue(), null)) {
                    return false;
                }
            }
            return true;
        }
    }

    private List<StoreField> findStores(JField field) {
        String name = field.getDeclaringClass().getName();
        int nested = name.indexOf('$');
        String host = nested < 0 ? name : name.substring(0, nested);
        return hierarchy.allClasses()
                .filter(c -> c.getName().equals(host) || c.getName().startsWith(host + "$"))
                .flatMap(c -> c.getDeclaredMethods().stream())
                .filter(m -> !m.isAbstract() && !m.isNative())
                .flatMap(m -> m.getIR().stmts())
                .filter(StoreField.class::isInstance).map(StoreField.class::cast)
                .filter(store -> field.equals(store.getFieldRef().resolveNullable()))
                .toList();
    }
}
