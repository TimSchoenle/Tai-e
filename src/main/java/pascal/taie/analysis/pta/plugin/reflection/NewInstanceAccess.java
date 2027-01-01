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
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * The access check of {@code Class.newInstance} (option
 * {@code reflection-new-instance-access}): the call makes no object of a class
 * whose no-argument constructor its caller may not use, whatever package the
 * class is in. The JDK then throws an {@code IllegalAccessException} before
 * the constructor runs.
 * <p>
 * No code can switch this check off, so the rule needs no premise. {@code
 * Class.newInstance} hands its caller's class to {@code
 * Reflection.ensureMemberAccess} (JDK 8) or to {@code
 * Constructor.newInstanceWithCaller} with {@code checkAccess} set (later
 * ones), which does not read {@code override}; and the constructor object it
 * uses is its own, kept in a private field and handed to no one.
 * <p>
 * {@code Reflection.verifyMemberAccess} refuses, among others,
 * <ul>
 * <li>a class that is not public in its class file, to a caller of another
 * package. A protected nested class is public there, and a private one has the
 * access of its package;</li>
 * <li>a constructor that is not public, to a caller of another package that is
 * no subclass.</li>
 * </ul>
 * Only these two are applied. Kept although the JDK refuses some of them: a
 * protected constructor for a subclass (JDK 8 admits it, later ones do not), a
 * private one for a class of its package that is no nest mate, a class of a
 * package its module does not export to the caller, and a class of an equally
 * named package of another class loader. A caller with an unknown superclass
 * counts as a subclass.
 * <p>
 * The rule takes calls written in a body; there the caller is the class of
 * the body. A {@code Class.newInstance} run by {@code Method.invoke} or a
 * method handle has no such statement and is not touched.
 */
final class NewInstanceAccess {

    static final String OPTION = "reflection-new-instance-access";

    static final String KIND = "new-instance-refused";

    private static final Logger logger = LoggerFactory.getLogger(NewInstanceAccess.class);

    /** The constructors each call was refused. */
    private final Map<Invoke, Set<JMethod>> refused = Maps.newMap();

    /**
     * @return the check, or {@code null} when the option is off
     */
    static @Nullable NewInstanceAccess forSolver(Solver solver) {
        return solver.getOptions().getBoolean(OPTION) ? new NewInstanceAccess() : null;
    }

    /**
     * @return whether {@code Class.newInstance} at {@code invoke} gets past
     * the access check of {@code constructor}, or may
     */
    boolean admits(Invoke invoke, JMethod constructor) {
        if (mayAccess(constructor, invoke.getContainer().getDeclaringClass())) {
            return true;
        }
        refused.computeIfAbsent(invoke, i -> Sets.newSet()).add(constructor);
        return false;
    }

    private static boolean mayAccess(JMethod constructor, JClass caller) {
        JClass clazz = constructor.getDeclaringClass();
        return EncapsulatedMethods.isOfPackage(caller, clazz)
                || (EncapsulatedMethods.isPublicInFile(clazz) && (constructor.isPublic()
                || EncapsulatedMethods.hasLanguageAccess(constructor, caller)));
    }

    /**
     * @return per call the number of classes it makes no object of, with one
     * of them
     */
    List<Decisions.Decision> decisions() {
        List<Decisions.Decision> decisions = new ArrayList<>();
        int[] total = {0};
        refused.forEach((invoke, constructors) -> {
            total[0] += constructors.size();
            String first = constructors.stream()
                    .map(JMethod::getSignature)
                    .min(String::compareTo)
                    .orElseThrow();
            decisions.add(new Decisions.Decision(KIND, invoke, null,
                    constructors.size() + " constructors, first " + first));
        });
        logger.info("{}: {} constructors refused at {} calls", OPTION, total[0], refused.size());
        return decisions;
    }
}
