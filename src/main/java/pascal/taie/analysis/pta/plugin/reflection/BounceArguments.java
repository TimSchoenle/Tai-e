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
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.selector.MethodUtilSiteSelector;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.List;

/**
 * The call that made the argument array of the {@code m.invoke(obj, params)}
 * in {@code sun.reflect.misc.Trampoline#invoke} (option
 * {@code reflection-bounce-arguments}, which needs
 * {@code method-util-site-contexts}).
 * <p>
 * {@code MethodUtil.invoke(m, obj, params)} hands its three parameters to
 * {@code Trampoline.invoke}, which hands the last two to {@code m}. Under
 * the context of one direct call of {@code MethodUtil.invoke}, the array
 * that {@code m} gets is the one this call passes. What the code of that
 * call says about the array (its length, {@code null}, the types of its
 * elements, see {@link TypeMatcher}) then rules out the same targets as at
 * a direct {@code Method.invoke}: {@code invoke} throws
 * {@code IllegalArgumentException} for them before it calls them.
 * <p>
 * No premise. The two bodies are read: the trampoline's one
 * {@code Method.invoke} is on its first parameter and passes its other two;
 * {@code MethodUtil.invoke}'s one is passed a new array of its three
 * parameters in order; no body assigns a parameter, and neither uses its
 * {@code params} for anything else. With any other body nothing is ruled
 * out.
 */
final class BounceArguments {

    static final String OPTION = "reflection-bounce-arguments";

    private static final String UTIL = "sun.reflect.misc.MethodUtil";

    private static final String TRAMPOLINE = "sun.reflect.misc.Trampoline";

    private static final Subsignature INVOKE = Subsignature.get("java.lang.Object invoke("
            + ClassNames.METHOD + ",java.lang.Object,java.lang.Object[])");

    /**
     * The trampoline's {@code m.invoke(obj, params)}.
     */
    private final Invoke site;

    private BounceArguments(Invoke site) {
        this.site = site;
    }

    /**
     * @return the reader of the bounce, or {@code null} when the bodies are
     * not the ones described above
     */
    static @Nullable BounceArguments of(ClassHierarchy hierarchy) {
        JMethod util = invokeOf(hierarchy, UTIL);
        JMethod trampoline = invokeOf(hierarchy, TRAMPOLINE);
        if (util == null || trampoline == null) {
            return null;
        }
        Invoke bounce = RelayIr.onlyMethodInvoke(util);
        Invoke site = RelayIr.onlyMethodInvoke(trampoline);
        if (bounce == null || site == null
                || !passesItsParameters(bounce) || !callsItsParameters(site)) {
            return null;
        }
        return new BounceArguments(site);
    }

    /**
     * @return the direct call of {@code MethodUtil.invoke} whose argument
     * array {@code call} passes on under {@code context}, or {@code null}
     * when {@code call} is not the trampoline's or not entered by one
     */
    @Nullable Invoke callOf(Context context, Invoke call) {
        return call == site && MethodUtilSiteSelector.isCallerContext(context)
                ? (Invoke) context.getElementAt(0) : null;
    }

    private static @Nullable JMethod invokeOf(ClassHierarchy hierarchy, String className) {
        JClass clazz = hierarchy.getClass(className);
        JMethod invoke = clazz == null || clazz.isPhantom() ? null : clazz.getDeclaredMethod(INVOKE);
        return invoke != null && invoke.isStatic() && RelayIr.hasBody(invoke) ? invoke : null;
    }

    private static boolean passesItsParameters(Invoke bounce) {
        IR ir = bounce.getContainer().getIR();
        ArgumentSlots slots = ArgumentSlots.of(bounce, bounce.getInvokeExp().getArg(1));
        if (slots == null || slots.size() != ir.getParams().size()) {
            return false;
        }
        for (int i = 0; i < slots.size(); ++i) {
            if (!ir.getParam(i).equals(slots.stored(i)) || isAssigned(ir, ir.getParam(i))) {
                return false;
            }
        }
        // the store into the new array
        return uses(ir, ir.getParam(2)) == 1;
    }

    private static boolean callsItsParameters(Invoke site) {
        IR ir = site.getContainer().getIR();
        List<Var> params = ir.getParams();
        return params.get(0).equals(RelayIr.base(site))
                && params.subList(1, 3).equals(site.getInvokeExp().getArgs())
                && params.stream().noneMatch(p -> isAssigned(ir, p))
                && uses(ir, params.get(2)) == 1;
    }

    private static boolean isAssigned(IR ir, Var var) {
        return ir.stmts().anyMatch(s -> s.getDef().filter(var::equals).isPresent());
    }

    private static long uses(IR ir, Var var) {
        return ir.stmts().map(Stmt::getUses).filter(used -> used.contains(var)).count();
    }
}
