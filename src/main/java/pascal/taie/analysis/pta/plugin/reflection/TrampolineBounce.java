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
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JMethod;

import java.util.Set;

/**
 * The trampoline of {@code sun.reflect.misc.MethodUtil} runs only through
 * MethodUtil's call on field {@code bounce} (option
 * {@code reflection-trampoline-bounce}): a reflective call edge into one of
 * the methods that call may call ({@link MethodUtilRelay}), from any other
 * call site, is dropped. So the trampoline's {@code invoke} gets only what
 * {@code MethodUtil.invoke} passes.
 * <p>
 * Owner premise S118-P4: "Trampoline.invoke runs only through MethodUtil's
 * bounce: no code reads MethodUtil.bounce or the MethodUtil-defined
 * Trampoline class by reflection, Unsafe or --add-opens
 * java.base/sun.reflect.misc." The analysis has one class for the
 * trampoline, while the JDK defines the one that runs in a loader of its
 * own; a copy that the boot loader defines throws in its class initializer.
 * <p>
 * Off, with one log line, unless MethodUtil's bytecode has the shape
 * {@link MethodUtilRelay} reads.
 */
final class TrampolineBounce {

    private static final Logger logger = LogManager.getLogger(TrampolineBounce.class);

    private final Invoke bounce;

    private final Set<JMethod> trampolines;

    private TrampolineBounce(Invoke bounce, Set<JMethod> trampolines) {
        this.bounce = bounce;
        this.trampolines = trampolines;
    }

    /**
     * @return the rule, or {@code null} when MethodUtil does not have the
     * shape (logged)
     */
    static @Nullable TrampolineBounce of(ClassHierarchy hierarchy) {
        return of(MethodUtilRelay.read(hierarchy));
    }

    /**
     * @return the rule of {@code shape}, or {@code null} when it does not
     * match (logged)
     */
    static @Nullable TrampolineBounce of(RelayShape shape) {
        Invoke site = shape.site();
        if (shape.mismatch() != null || site == null || shape.targets().isEmpty()) {
            logger.info("Reflection trampoline bounce: off, {}", shape.mismatch());
            return null;
        }
        logger.info("Reflection trampoline bounce: on, only {} enters {}", site, shape.targets());
        return new TrampolineBounce(site, shape.targets());
    }

    /**
     * @return whether the reflective call edge from {@code callSite} to
     * {@code callee} is dropped: {@code callee} is a trampoline method and
     * {@code callSite} is not the bounce
     */
    boolean drops(Invoke callSite, JMethod callee) {
        return callSite != bounce && trampolines.contains(callee);
    }
}
