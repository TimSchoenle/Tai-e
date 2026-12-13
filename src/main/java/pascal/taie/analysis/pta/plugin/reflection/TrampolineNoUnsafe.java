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
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

/**
 * Option {@code premise-trampoline-no-unsafe}: the {@code Method.invoke} of
 * {@code sun.reflect.misc.MethodUtil#invoke} (its call on field
 * {@code bounce}) and the one of the trampoline's {@code invoke} get no
 * target, after dispatch on the receiver, declared by
 * {@code sun.misc.Unsafe}, {@code jdk.internal.misc.Unsafe},
 * {@code java.util.concurrent.atomic.AtomicReferenceFieldUpdater} or a
 * subclass of one of them ({@code AtomicReferenceFieldUpdaterImpl}
 * included). A method those classes inherit from another class (e.g.
 * {@code Object.toString} on an updater) keeps its edge.
 * <p>
 * Owner premise S118-P16: "sun.reflect.misc.MethodUtil/Trampoline.invoke
 * never invokes a method of sun.misc.Unsafe, jdk.internal.misc.Unsafe or
 * java.util.concurrent.atomic.AtomicReferenceFieldUpdater (its callers in
 * java.beans, JMX and Swing never target them)."
 * <p>
 * The sites are pinned by bytecode shape: MethodUtil has the shape
 * {@link MethodUtilRelay} reads (its bounce site, and the trampoline methods
 * that call may call), and each trampoline method is static and has one
 * {@code Method.invoke}, on its parameter 0. Any other shape stands the rule
 * down with one log line. The rule applies to every reflective call edge of
 * those sites, whichever way the trampoline is entered, so it holds with
 * options {@code reflection-trampoline-bounce} and
 * {@code reflection-relay-targets} on or off.
 */
final class TrampolineNoUnsafe {

    private static final Logger logger = LoggerFactory.getLogger(TrampolineNoUnsafe.class);

    static final String OPTION = "premise-trampoline-no-unsafe";

    static final List<String> EXCLUDED = List.of(
            "sun.misc.Unsafe",
            "jdk.internal.misc.Unsafe",
            "java.util.concurrent.atomic.AtomicReferenceFieldUpdater");

    private final ClassHierarchy hierarchy;

    private final Set<Invoke> sites;

    private final List<JClass> excluded;

    private TrampolineNoUnsafe(ClassHierarchy hierarchy, Set<Invoke> sites, List<JClass> excluded) {
        this.hierarchy = hierarchy;
        this.sites = sites;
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
    static @Nullable TrampolineNoUnsafe forSolver(Solver solver) {
        if (!solver.getOptions().getBoolean(OPTION)) {
            return null;
        }
        if (!"string-constant".equals(solver.getOptions().getString("reflection-inference"))) {
            throw new ConfigException(OPTION + " needs reflection-inference:string-constant");
        }
        return of(solver.getHierarchy(), MethodUtilRelay.read(solver.getHierarchy()));
    }

    /**
     * @return the rule for MethodUtil's {@code shape}, or {@code null} when
     * the rule stands down (logged)
     */
    static @Nullable TrampolineNoUnsafe of(ClassHierarchy hierarchy, RelayShape shape) {
        Invoke bounce = shape.site();
        if (shape.mismatch() != null || bounce == null || shape.targets().isEmpty()) {
            logger.info("{} stands down: {}", OPTION, shape.mismatch());
            return null;
        }
        List<Invoke> sites = new ArrayList<>();
        sites.add(bounce);
        for (JMethod trampoline : shape.targets()) {
            Invoke site = trampoline.isStatic() && RelayIr.hasBody(trampoline)
                    ? RelayIr.onlyMethodInvoke(trampoline) : null;
            if (site == null || trampoline.getParamCount() < 1
                    || RelayIr.base(site) != trampoline.getIR().getParam(0)) {
                logger.info("{} stands down: {} is not static with one Method.invoke"
                        + " on its parameter 0", OPTION, trampoline);
                return null;
            }
            sites.add(site);
        }
        List<JClass> excluded = excludedClasses(hierarchy);
        logger.info("{}: on, sites {} get no target declared by a subclass of {}",
                OPTION, sites, excluded);
        return new TrampolineNoUnsafe(hierarchy, Set.copyOf(sites), excluded);
    }

    /**
     * @return the classes of {@link #EXCLUDED} the hierarchy has (not phantom)
     */
    static List<JClass> excludedClasses(ClassHierarchy hierarchy) {
        List<JClass> excluded = new ArrayList<>();
        for (String name : EXCLUDED) {
            JClass c = hierarchy.getClass(name);
            if (c != null && !c.isPhantom()) {
                excluded.add(c);
            }
        }
        return List.copyOf(excluded);
    }

    /**
     * @return whether {@code callee} is declared by one of {@code excluded}
     * or a subclass of one
     */
    static boolean isDeclaredBySubclass(ClassHierarchy hierarchy, List<JClass> excluded, JMethod callee) {
        JClass declaring = callee.getDeclaringClass();
        for (JClass c : excluded) {
            if (hierarchy.isSubclass(c, declaring)) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return whether the reflective call edge from {@code callSite} to
     * {@code callee} (after dispatch) is dropped: the site is one of the
     * pinned sites and {@code callee} is declared by an excluded class or a
     * subclass of one
     */
    boolean drops(Invoke callSite, JMethod callee) {
        return sites.contains(callSite) && isDeclaredBySubclass(hierarchy, excluded, callee);
    }
}
