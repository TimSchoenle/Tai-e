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
import pascal.taie.ir.exp.MethodHandle;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.FieldRef;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.BooleanType;

import java.util.List;
import java.util.Set;

/**
 * Option {@code guard-equalsbuilder-recursive} (no premise; the kind of the
 * {@code useJdkUnsafe} guard of {@code gson-reflect-guards}, owner ruling
 * S118-P25): the call {@code reflectionAppend(lhs, rhs)} in
 * {@code org.apache.commons.lang3.builder.EqualsBuilder#append(Object, Object)}
 * never runs, so the field values {@code reflectionAppend(lhs, rhs, Class)}
 * reads with {@code Reflection.getUnchecked} and passes to {@code append}
 * do not flow back into {@code reflectionAppend}.
 * <p>
 * Soundness argument (commons-lang3 3.20.0; each step is checked on the IR
 * at the start, so it holds for any class file of the same shape):
 * <ol>
 * <li>{@code testRecursive} is a private instance boolean field of
 * EqualsBuilder, false in every new object (no constructor or initializer
 * stores it). Only the classes of its package can be its class or a
 * nestmate, so only their bytecode can store it: the one store there is in
 * {@code setTestRecursive(boolean)}, of its unchanged parameter, and none
 * of them has a field method handle constant of it.</li>
 * <li>Inside EqualsBuilder, {@code setTestRecursive} is called only by the
 * six-argument {@code reflectionEquals(Object, Object, boolean, Class,
 * boolean, String...)}, with its unchanged {@code testRecursive} parameter,
 * and every call of that six-argument method inside EqualsBuilder passes
 * the constant false.</li>
 * <li>No other class of the class path has a method reference or a method
 * handle constant of a method named {@code setTestRecursive} or of a
 * {@code reflectionEquals} with the descriptor of the six-argument one (any
 * owner, so subclasses too; the other overloads pass false, step 2),
 * EqualsBuilder has no method handle constant of them, and no class has a
 * string constant {@code testRecursive}, {@code setTestRecursive} or
 * {@code reflectionEquals} (no reflective lookup by a name written in a
 * class file).</li>
 * <li>So {@code testRecursive} is false in every EqualsBuilder at every
 * read, and {@code append(Object, Object)} reads it once into a variable
 * that every path to the {@code reflectionAppend} call tests to be true.</li>
 * </ol>
 * As for {@code useJdkUnsafe} (S118-P25), a call or field write that finds
 * the member without its name written in a class file (enumerating
 * getMethods or getDeclaredFields, a name read from data or built at run
 * time, such as a JavaBeans property binding to the setter, Unsafe with a
 * computed offset) is outside the argument, as it is for the guard that
 * ruling accepted. The coordinator decides whether that needs a premise. A failed check stands the option down with one
 * log line (the option is then off for the solve).
 */
public final class EqualsBuilderRecursiveGuard {

    public static final String OPTION = "guard-equalsbuilder-recursive";

    private static final Logger logger = LoggerFactory.getLogger(EqualsBuilderRecursiveGuard.class);

    private static final String EQUALS_BUILDER = "org.apache.commons.lang3.builder.EqualsBuilder";

    private static final String FLAG = "testRecursive";

    private static final String SETTER = "setTestRecursive";

    private static final String REFLECTION_EQUALS = "reflectionEquals";

    private static final String REFLECTION_APPEND = "reflectionAppend";

    private static final String APPEND = "append";

    private static final String OBJECT = "java.lang.Object";

    /**
     * The parameter count and the index of the {@code testRecursive}
     * parameter of the six-argument {@code reflectionEquals}.
     */
    private static final int EQUALS_PARAMS = 6;

    private static final int EQUALS_FLAG_PARAM = 4;

    private EqualsBuilderRecursiveGuard() {
    }

    /**
     * Runs the checks.
     *
     * @return the call that never runs, or null when the option stands down
     * (logged)
     */
    public static @Nullable Invoke build(ClassHierarchy hierarchy) {
        try {
            Invoke site = check(hierarchy);
            logger.info("{}: on, the call {} never runs", OPTION, site);
            return site;
        } catch (StandDown e) {
            logger.info("{} stands down (option off for this solve): {}", OPTION, e.getMessage());
            return null;
        }
    }

    private static Invoke check(ClassHierarchy hierarchy) throws StandDown {
        JClass builder = hierarchy.getClass(EQUALS_BUILDER);
        if (builder == null || builder.isPhantom()) {
            throw shape(EQUALS_BUILDER + " is not on the class path");
        }
        JField flag = builder.getDeclaredField(FLAG);
        if (flag == null || !flag.isPrivate() || flag.isStatic()
                || flag.getType() != BooleanType.BOOLEAN) {
            throw shape(FLAG + " is not a private instance boolean field");
        }
        JMethod setter = onlyMethod(builder, SETTER, 1);
        JMethod equals = onlyMethod(builder, REFLECTION_EQUALS, EQUALS_PARAMS);
        refuseNames(hierarchy.allClasses().toList(), builder, ConstantScan.descriptor(equals));
        checkStores(hierarchy, builder, flag, setter);
        checkCalls(builder, setter, equals);
        return guardedCall(builder, flag);
    }

    /**
     * Step 3: the constants of every class.
     */
    private static void refuseNames(List<JClass> all, JClass builder, String equalsDesc)
            throws StandDown {
        Set<String> strings = Set.of(FLAG, SETTER, REFLECTION_EQUALS);
        String[] found = new String[1];
        for (JClass c : all) {
            boolean self = c == builder;
            ConstantScan.scan(c, new ConstantScan.Visitor() {
                @Override
                public void methodRef(String owner, String name, String desc) {
                    if (!self && isGuarded(name, desc)) {
                        note(c + " has a method reference of " + owner + "#" + name);
                    }
                }

                @Override
                public void methodHandle(String owner, String name, String desc) {
                    if (isGuarded(name, desc)) {
                        note(c + " has a method handle constant of " + owner + "#" + name);
                    }
                }

                @Override
                public void string(String value) {
                    if (strings.contains(value)) {
                        note(c + " has the string constant " + value);
                    }
                }

                private boolean isGuarded(String name, String desc) {
                    return name.equals(SETTER)
                            || (name.equals(REFLECTION_EQUALS) && desc.equals(equalsDesc));
                }

                private void note(String what) {
                    if (found[0] == null) {
                        found[0] = what;
                    }
                }
            });
            if (found[0] != null) {
                throw new StandDown("SD-WORLD", found[0]);
            }
        }
    }

    /**
     * Step 1: every store of the field in the classes of its package.
     */
    private static void checkStores(ClassHierarchy hierarchy, JClass builder, JField flag,
                                    JMethod setter) throws StandDown {
        String pkg = packageOf(builder);
        List<JClass> samePackage = hierarchy.allClasses()
                .filter(c -> packageOf(c).equals(pkg)).toList();
        for (JMethod m : GsonReflectGuards.bodies(samePackage)) {
            IR ir = m.getIR();
            for (Stmt stmt : ir.getStmts()) {
                if (stmt instanceof StoreField store && isFlag(store.getFieldRef(), flag)
                        && !(m == setter && isUnchangedParam(ir, store.getRValue()))) {
                    throw shape(m + " stores " + FLAG + " from " + store.getRValue());
                }
                // a nestmate may also store it through a field method handle
                if (stmt instanceof AssignLiteral assign
                        && assign.getRValue() instanceof MethodHandle handle
                        && handle.isFieldRef() && isFlag(handle.getFieldRef(), flag)) {
                    throw shape(m + " has a method handle constant of " + FLAG);
                }
            }
        }
    }

    /**
     * @return whether the reference names the field: it resolves to it, or
     * it does not resolve and has its name
     */
    private static boolean isFlag(FieldRef ref, JField flag) {
        JField field = ref.resolveNullable();
        return field == null ? ref.getName().equals(FLAG) : field == flag;
    }

    /**
     * Step 2: the calls of the setter and of the six-argument
     * reflectionEquals inside EqualsBuilder.
     */
    private static void checkCalls(JClass builder, JMethod setter, JMethod equals)
            throws StandDown {
        String equalsDesc = ConstantScan.descriptor(equals);
        for (JMethod m : GsonReflectGuards.bodies(List.of(builder))) {
            IR ir = m.getIR();
            for (Invoke call : ir.invokes(false).toList()) {
                MethodRef ref = call.getMethodRef();
                JMethod callee = ref.resolveNullable();
                if (callee == null && ref.getName().equals(REFLECTION_EQUALS)
                        && ConstantScan.descriptor(ref.getParameterTypes(), ref.getReturnType())
                        .equals(equalsDesc)) {
                    callee = equals;
                }
                if (callee == setter || ref.getName().equals(SETTER)) {
                    Var arg = call.getInvokeExp().getArg(0);
                    if (m != equals || arg != ir.getParam(EQUALS_FLAG_PARAM)
                            || !isUnchangedParam(ir, arg)) {
                        throw shape(call + " in " + m + " passes " + FLAG + " from " + arg);
                    }
                }
                if (callee == equals) {
                    Integer value = GuardPaths.intConstant(ir, call.getInvokeExp().getArg(EQUALS_FLAG_PARAM));
                    if (value == null || value != 0) {
                        throw shape(call + " in " + m + " passes " + FLAG + " that may be true");
                    }
                }
            }
        }
    }

    /**
     * Step 4: the call of reflectionAppend in append(Object, Object) runs
     * only when the one read of the field gives true.
     */
    private static Invoke guardedCall(JClass builder, JField flag) throws StandDown {
        JMethod append = null;
        for (JMethod m : builder.getDeclaredMethods()) {
            if (m.getName().equals(APPEND) && m.getParamCount() == 2 && !m.isStatic()
                    && m.getParamType(0).getName().equals(OBJECT)
                    && m.getParamType(1).getName().equals(OBJECT)) {
                append = m;
            }
        }
        if (append == null || append.isAbstract()) {
            throw shape(APPEND + "(Object, Object)");
        }
        IR ir = append.getIR();
        Var read = null;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof LoadField load && isFlag(load.getFieldRef(), flag)) {
                if (read != null) {
                    throw shape(append + " reads " + FLAG + " twice");
                }
                read = load.getLValue();
            }
        }
        Invoke site = GsonReflectGuards.only(
                GsonReflectGuards.calls(append, EQUALS_BUILDER, REFLECTION_APPEND), append);
        if (read == null || GuardPaths.defs(ir, read).size() != 1
                || GuardPaths.reachable(ir, read, false, s -> false).contains(site)) {
            throw shape(site + " in " + append + " runs when " + FLAG + " is false");
        }
        return site;
    }

    private static JMethod onlyMethod(JClass c, String name, int params) throws StandDown {
        JMethod found = null;
        for (JMethod m : c.getDeclaredMethods()) {
            if (m.getName().equals(name) && m.getParamCount() == params) {
                if (found != null || m.isAbstract()) {
                    throw shape(c + "#" + name + " with " + params + " parameters");
                }
                found = m;
            }
        }
        if (found == null) {
            throw shape(c + "#" + name + " with " + params + " parameters");
        }
        return found;
    }

    /**
     * @return whether the variable is a parameter no statement assigns
     */
    private static boolean isUnchangedParam(IR ir, Var var) {
        return ir.isParam(var) && GuardPaths.defs(ir, var).isEmpty();
    }

    private static String packageOf(JClass c) {
        String name = c.getName();
        int dot = name.lastIndexOf('.');
        return dot < 0 ? "" : name.substring(0, dot);
    }

    private static StandDown shape(String detail) {
        return new StandDown("SD1", "the IR shape differs from commons-lang3 3.20.0: " + detail);
    }
}
