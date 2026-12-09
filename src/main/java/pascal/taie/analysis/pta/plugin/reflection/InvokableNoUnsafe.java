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
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.List;

/**
 * Option {@code premise-invokable-no-unsafe}: the {@code Method.invoke} of
 * {@code com.google.common.reflect.Invokable$MethodInvokable#invokeInternal}
 * gets no target, after dispatch on the receiver, declared by
 * {@code sun.misc.Unsafe}, {@code jdk.internal.misc.Unsafe},
 * {@code java.util.concurrent.atomic.AtomicReferenceFieldUpdater} or a
 * subclass of one of them, as {@link TrampolineNoUnsafe} has it for the
 * trampoline.
 * <p>
 * Premise S118-C2 (coordinator, under owner rule S118-P20, precedent
 * S118-P16): "com.google.common.reflect.Invokable#invoke
 * (Invokable$MethodInvokable#invokeInternal) never invokes a method of
 * sun.misc.Unsafe, jdk.internal.misc.Unsafe or
 * java.util.concurrent.atomic.AtomicReferenceFieldUpdater."
 * <p>
 * The site is pinned by bytecode shape: {@code invokeInternal(Object,
 * Object[])} of the class has one {@code Method.invoke}, on what a load of
 * its own instance field {@code method} (of type {@code Method}) of
 * {@code this} gives. Without the class or with another shape the rule stands
 * down with one log line.
 */
final class InvokableNoUnsafe {

    private static final Logger logger = LoggerFactory.getLogger(InvokableNoUnsafe.class);

    static final String OPTION = "premise-invokable-no-unsafe";

    static final String METHOD_INVOKABLE = "com.google.common.reflect.Invokable$MethodInvokable";

    private final ClassHierarchy hierarchy;

    private final Invoke site;

    private final List<JClass> excluded;

    private InvokableNoUnsafe(ClassHierarchy hierarchy, Invoke site, List<JClass> excluded) {
        this.hierarchy = hierarchy;
        this.site = site;
        this.excluded = excluded;
    }

    /**
     * Reads the option.
     *
     * @return the rule, or {@code null} when the option is off or the rule
     * stands down (logged)
     * @throws ConfigException if the option is on without string-constant
     *                         inference, whose Method.invoke handler is the
     *                         one that applies the rule (Solar has its own)
     */
    static @Nullable InvokableNoUnsafe forSolver(Solver solver) {
        if (!solver.getOptions().getBoolean(OPTION)) {
            return null;
        }
        if (!"string-constant".equals(solver.getOptions().getString("reflection-inference"))) {
            throw new ConfigException(OPTION + " needs reflection-inference:string-constant");
        }
        return of(solver.getHierarchy(), METHOD_INVOKABLE);
    }

    /**
     * @return the rule for the {@code invokeInternal} of class
     * {@code className}, or {@code null} when the rule stands down (logged)
     */
    static @Nullable InvokableNoUnsafe of(ClassHierarchy hierarchy, String className) {
        JClass holder = hierarchy.getClass(className);
        if (holder == null || holder.isPhantom()) {
            logger.info("{} stands down: no class {}", OPTION, className);
            return null;
        }
        JMethod invokeInternal = holder.getDeclaredMethod(Subsignature.get(
                "java.lang.Object invokeInternal(java.lang.Object,java.lang.Object[])"));
        JField field = holder.getDeclaredField("method");
        Invoke site = null;
        if (invokeInternal != null && !invokeInternal.isStatic() && RelayIr.hasBody(invokeInternal)
                && field != null && !field.isStatic() && field.getType().getName().equals(ClassNames.METHOD)) {
            Invoke only = RelayIr.onlyMethodInvoke(invokeInternal);
            Var base = only == null ? null : RelayIr.base(only);
            if (base != null && RelayIr.isThisFieldLoad(invokeInternal.getIR(), base, field)) {
                site = only;
            }
        }
        if (site == null) {
            logger.info("{} stands down: {} has no invokeInternal(Object, Object[]) with one"
                    + " Method.invoke on its instance field method", OPTION, className);
            return null;
        }
        List<JClass> excluded = TrampolineNoUnsafe.excludedClasses(hierarchy);
        logger.info("{}: on, site {} gets no target declared by a subclass of {}",
                OPTION, site, excluded);
        return new InvokableNoUnsafe(hierarchy, site, excluded);
    }

    /**
     * @return whether the reflective call edge from {@code callSite} to
     * {@code callee} (after dispatch) is dropped: the site is the pinned site
     * and {@code callee} is declared by an excluded class or a subclass of one
     */
    boolean drops(Invoke callSite, JMethod callee) {
        return callSite == site && TrampolineNoUnsafe.isDeclaredBySubclass(hierarchy, excluded, callee);
    }
}
