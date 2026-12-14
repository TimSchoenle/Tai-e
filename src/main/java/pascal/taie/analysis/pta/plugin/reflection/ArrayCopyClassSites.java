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

import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.util.List;
import java.util.Map;

/**
 * The {@code Object.getClass()} calls of library code whose class object
 * makes only a typed copy of an array (s119 fx48). The result is used only
 * <ul>
 *     <li>as the {@code Class} argument of {@code Arrays.copyOf(U[], int,
 *     Class)} or {@code Arrays.copyOfRange(U[], int, int, Class)};</li>
 *     <li>as the receiver of {@code getComponentType()} /
 *     {@code componentType()} whose result is used only as the component
 *     argument of {@code Array.newInstance(Class, int)};</li>
 *     <li>as one argument of a call to a private or static method of the
 *     same class whose parameter is used only in these ways (at most
 *     {@link #HELPER_DEPTH} such calls deep); or</li>
 *     <li>through plain local moves into a variable used only in these
 *     ways (s120 fx52).</li>
 * </ul>
 * This is the shape of {@code toArray(T[])} in the JDK collections
 * ({@code ArrayList}, {@code AbstractCollection}, {@code ArrayDeque},
 * {@code Vector}, {@code CopyOnWriteArrayList}, {@code LinkedList}, ...) and of
 * {@code Arrays.copyOfRange(T[], int, int)}. On an array the class object of
 * such a call reaches nothing but the copy, so answering it adds only the
 * typed copy and its elements.
 */
final class ArrayCopyClassSites {

    private static final String ARRAYS = "java.util.Arrays";

    private static final String ARRAY = "java.lang.reflect.Array";

    private static final String CLASS = "java.lang.Class";

    /**
     * How many private or static helper calls the class object may pass.
     */
    private static final int HELPER_DEPTH = 2;

    /**
     * How many plain local moves the class object may pass (bounds a cycle
     * of moves, too).
     */
    private static final int COPY_DEPTH = 4;

    // a map, not a per-Invoke slot: Invoke (IR) has no plugin slot, and the
    // lookup runs only for a getClass delta that holds an array receiver
    private final Map<Invoke, Boolean> decided = Maps.newMap();

    /**
     * @return whether the class object of the {@code getClass} call
     * {@code getClass} is used only to make a typed copy of an array
     */
    boolean makesTypedCopy(Invoke getClass) {
        return decided.computeIfAbsent(getClass, ArrayCopyClassSites::decide);
    }

    private static boolean decide(Invoke getClass) {
        Var cls = getClass.getResult();
        return cls != null && classOnlyCopies(getClass.getContainer().getIR(), cls, HELPER_DEPTH);
    }

    /**
     * @return whether the class object in {@code cls} of {@code ir} is used
     * at least once, and only to make a typed copy
     */
    private static boolean classOnlyCopies(IR ir, Var cls, int depth) {
        return usedOnlyBy(ir, cls, (call, var) -> isCopyClassUse(ir, call, var, depth));
    }

    /**
     * @return whether {@code var} is used at least once and every statement
     * of {@code ir} that uses it is an invoke accepted by {@code use}, or a
     * plain local move ({@link #isPlainMove}) whose target is used only in
     * these ways, at most {@link #COPY_DEPTH} moves deep. Any other use,
     * a move into a merge included, leaves the site unanswered, as in the
     * base. The frontend folds most moves away (s120 fx52: javac shapes,
     * new Java frontend); a Copy can stay, e.g. out of a local redefined in
     * a loop or into a merge (fixture ArrayGetClass copyViaLoop,
     * copyViaMerge).
     */
    private static boolean usedOnlyBy(IR ir, Var var, UseCheck use) {
        return usedOnlyBy(ir, var, use, COPY_DEPTH);
    }

    private static boolean usedOnlyBy(IR ir, Var var, UseCheck use, int copies) {
        boolean used = false;
        for (Stmt stmt : ir) {
            if (!stmt.getUses().contains(var)) {
                continue;
            }
            if (stmt instanceof Copy copy) {
                if (copies == 0 || !isPlainMove(ir, copy)
                        || !usedOnlyBy(ir, copy.getLValue(), use, copies - 1)) {
                    return false;
                }
            } else if (!(stmt instanceof Invoke call) || !use.accepts(call, var)) {
                return false;
            }
            used = true;
        }
        return used;
    }

    /**
     * @return whether {@code copy} moves into a local that holds nothing
     * else: not {@code this} or a parameter (their incoming value), and
     * defined by no other statement (no merge). Only a merge in the target
     * is rejected (task rule, no phi); other definitions of the source,
     * such as a getClass result variable with two definitions, were
     * accepted before and stay so: they add no class beyond the receivers'
     * own array types.
     */
    private static boolean isPlainMove(IR ir, Copy copy) {
        Var target = copy.getLValue();
        if (target == copy.getRValue() || ir.isThisOrParam(target)) {
            return false;
        }
        for (Stmt stmt : ir) {
            if (stmt != copy && stmt.getDef().filter(target::equals).isPresent()) {
                return false;
            }
        }
        return true;
    }

    private static boolean isCopyClassUse(IR ir, Invoke call, Var cls, int depth) {
        MethodRef ref = call.getMethodRef();
        InvokeExp exp = call.getInvokeExp();
        String owner = ref.getDeclaringClass().getName();
        String name = ref.getName();
        List<Var> args = exp.getArgs();
        if (call.isStatic() && owner.equals(ARRAYS)
                && (name.equals("copyOf") && args.size() == 3
                || name.equals("copyOfRange") && args.size() == 4)) {
            // only the last argument, the Class
            return args.indexOf(cls) == args.size() - 1;
        }
        if (exp instanceof InvokeInstanceExp instance && instance.getBase() == cls) {
            if (!args.isEmpty() || !owner.equals(CLASS)
                    || !(name.equals("getComponentType") || name.equals("componentType"))) {
                return false;
            }
            Var component = call.getResult();
            return component != null && usedOnlyBy(ir, component,
                    ArrayCopyClassSites::isNewInstanceComponentUse);
        }
        return depth > 0 && isHelperUse(ir, call, cls, depth);
    }

    /**
     * @return whether {@code call} passes {@code cls} once to a private or
     * static method of the class of {@code ir}, whose parameter only copies
     */
    private static boolean isHelperUse(IR ir, Invoke call, Var cls, int depth) {
        List<Var> args = call.getInvokeExp().getArgs();
        int index = args.indexOf(cls);
        // a private method has no override: invokevirtual (nestmates, JDK 11+)
        // and invokespecial call exactly the resolved target
        if (index < 0 || index != args.lastIndexOf(cls)
                || !(call.isStatic() || call.isSpecial() || call.isVirtual())) {
            return false;
        }
        JMethod target = call.getMethodRef().resolveNullable();
        JMethod container = ir.getMethod();
        if (target == null || target.isAbstract() || target.isNative()
                || target.getDeclaringClass() != container.getDeclaringClass()
                || !(target.isStatic() || target.isPrivate())
                || target.isConstructor()) {
            return false;
        }
        return classOnlyCopies(target.getIR(), target.getIR().getParam(index), depth - 1);
    }

    private static boolean isNewInstanceComponentUse(Invoke call, Var component) {
        MethodRef ref = call.getMethodRef();
        List<Var> args = call.getInvokeExp().getArgs();
        return call.isStatic() && ref.getDeclaringClass().getName().equals(ARRAY)
                && ref.getName().equals("newInstance") && args.size() == 2
                && args.get(0) == component && args.get(1) != component
                && !ref.getParameterTypes().get(1).getName().endsWith("[]");
    }

    @FunctionalInterface
    private interface UseCheck {
        boolean accepts(Invoke call, Var var);
    }
}
