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
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.FieldRef;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.FieldStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;

import java.util.ArrayList;
import java.util.List;

/**
 * Reads of the bytecode shapes of the relay rules ({@link RelayTargets}):
 * definitions of variables, calls by name and the accesses of a field.
 */
final class RelayIr {

    private RelayIr() {
    }

    /**
     * The writes and the reads of a field.
     */
    record Accesses(List<StoreField> stores, List<LoadField> loads) {
    }

    static boolean hasBody(@Nullable JMethod method) {
        return method != null && !method.isAbstract() && !method.isNative();
    }

    /**
     * @return why objects of {@code holder} could be made without a call of
     * its constructor by deserialization (the JVM deserializes only objects
     * of a class that implements {@code java.io.Serializable}), or
     * {@code null} when they cannot
     */
    static @Nullable String deserializable(ClassHierarchy hierarchy, JClass holder) {
        JClass serializable = hierarchy.getClass(ClassNames.SERIALIZABLE);
        if (serializable == null || serializable.isPhantom()) {
            return "no class " + ClassNames.SERIALIZABLE + " to tell whether " + holder.getName()
                    + " can be deserialized";
        }
        return hierarchy.isSubclass(serializable, holder)
                ? holder.getName() + " is Serializable: deserialization makes one without its constructor"
                : null;
    }

    static String packageOf(String className) {
        int dot = className.lastIndexOf('.');
        return dot < 0 ? "" : className.substring(0, dot);
    }

    /**
     * @return the statements that define {@code var} in {@code ir}; none for
     * a parameter or {@code this}
     */
    static List<DefinitionStmt<?, ?>> definitions(IR ir, Var var) {
        return ir.stmts()
                .filter(stmt -> stmt instanceof DefinitionStmt<?, ?> def && def.getLValue() == var)
                .<DefinitionStmt<?, ?>>map(stmt -> (DefinitionStmt<?, ?>) stmt)
                .toList();
    }

    /**
     * @return the only statement that defines {@code var}, else {@code null}
     */
    static @Nullable DefinitionStmt<?, ?> onlyDefinition(IR ir, Var var) {
        List<DefinitionStmt<?, ?>> defs = definitions(ir, var);
        return defs.size() == 1 ? defs.get(0) : null;
    }

    /**
     * @return the only definition of {@code var}, or, when that is a cast,
     * the only definition of the casted variable; else {@code null}
     */
    static @Nullable DefinitionStmt<?, ?> throughCast(IR ir, Var var) {
        DefinitionStmt<?, ?> def = onlyDefinition(ir, var);
        if (def instanceof Cast cast) {
            return onlyDefinition(ir, cast.getRValue().getValue());
        }
        return def;
    }

    static boolean isCallOf(Invoke call, String className, String methodName) {
        MethodRef ref = call.getMethodRef();
        return ref.getDeclaringClass().getName().equals(className)
                && ref.getName().equals(methodName);
    }

    /**
     * @return whether {@code def} is a call of {@code className#methodName}
     */
    static boolean isCallOf(@Nullable DefinitionStmt<?, ?> def, String className, String methodName) {
        return def instanceof Invoke call && isCallOf(call, className, methodName);
    }

    static List<Invoke> calls(IR ir, String className, String methodName) {
        return ir.invokes(false).filter(call -> isCallOf(call, className, methodName)).toList();
    }

    /**
     * @return the receiver variable of {@code call}, or {@code null} for a
     * static call
     */
    static @Nullable Var base(Invoke call) {
        return call.getInvokeExp() instanceof InvokeInstanceExp exp ? exp.getBase() : null;
    }

    /**
     * @return the only {@code Method.invoke} of {@code method}, else {@code null}
     */
    static @Nullable Invoke onlyMethodInvoke(JMethod method) {
        List<Invoke> sites = calls(method.getIR(), ClassNames.METHOD, "invoke");
        return sites.size() == 1 && base(sites.get(0)) != null ? sites.get(0) : null;
    }

    /**
     * @return the string of a string constant variable, else {@code null}
     */
    static @Nullable String stringConstant(IR ir, Var var) {
        if (var.isConst() && var.getConstValue() instanceof StringLiteral literal) {
            return literal.getString();
        }
        return onlyDefinition(ir, var) instanceof AssignLiteral assign
                && assign.getRValue() instanceof StringLiteral literal ? literal.getString() : null;
    }

    /**
     * @return the class name of a class constant variable, else {@code null}
     */
    static @Nullable String classConstant(IR ir, Var var) {
        if (var.isConst() && var.getConstValue() instanceof ClassLiteral literal) {
            return literal.getTypeValue().getName();
        }
        return onlyDefinition(ir, var) instanceof AssignLiteral assign
                && assign.getRValue() instanceof ClassLiteral literal ? literal.getTypeValue().getName() : null;
    }

    /**
     * @return the writes and reads of {@code field} in the code of the
     * classes of package {@code pkg}, the only code that may access a private
     * or package-private field
     */
    static Accesses accesses(ClassHierarchy hierarchy, JField field, String pkg) {
        List<StoreField> stores = new ArrayList<>();
        List<LoadField> loads = new ArrayList<>();
        hierarchy.allClasses()
                .filter(c -> !c.isPhantom() && packageOf(c.getName()).equals(pkg))
                .flatMap(c -> c.getDeclaredMethods().stream())
                .filter(RelayIr::hasBody)
                .flatMap(m -> m.getIR().stmts())
                .forEach(stmt -> {
                    if (stmt instanceof FieldStmt<?, ?> fieldStmt && isField(fieldStmt.getFieldRef(), field)) {
                        if (stmt instanceof StoreField store) {
                            stores.add(store);
                        } else if (stmt instanceof LoadField load) {
                            loads.add(load);
                        }
                    }
                });
        return new Accesses(stores, loads);
    }

    /**
     * @return the calls of {@code className#methodName} in the code of the
     * classes of package {@code pkg}
     */
    static List<Invoke> callsIn(ClassHierarchy hierarchy, String pkg, String className, String methodName) {
        return hierarchy.allClasses()
                .filter(c -> !c.isPhantom() && packageOf(c.getName()).equals(pkg))
                .flatMap(c -> c.getDeclaredMethods().stream())
                .filter(RelayIr::hasBody)
                .flatMap(m -> m.getIR().invokes(false))
                .filter(call -> isCallOf(call, className, methodName))
                .toList();
    }

    static boolean isField(FieldRef ref, JField field) {
        return ref.getDeclaringClass() == field.getDeclaringClass()
                && ref.getName().equals(field.getName());
    }

    /**
     * @return whether {@code var} is defined only by a load of instance field
     * {@code field} of {@code this}
     */
    static boolean isThisFieldLoad(IR ir, Var var, JField field) {
        return onlyDefinition(ir, var) instanceof LoadField load
                && isField(load.getFieldRef(), field)
                && load.getFieldAccess() instanceof InstanceFieldAccess access
                && access.getBase() == ir.getThis();
    }

    /**
     * @return whether {@code var} is defined only by a load of static field
     * {@code field}
     */
    static boolean isStaticFieldLoad(IR ir, Var var, JField field) {
        return onlyDefinition(ir, var) instanceof LoadField load
                && isField(load.getFieldRef(), field)
                && !(load.getFieldAccess() instanceof InstanceFieldAccess);
    }

    /**
     * @return whether {@code field} is a private final field of type
     * {@code typeName}, static or not as asked
     */
    static boolean isPrivateFinal(@Nullable JField field, String typeName, boolean isStatic) {
        return field != null && field.isPrivate() && field.isFinal()
                && field.isStatic() == isStatic
                && field.getType().getName().equals(typeName);
    }
}
