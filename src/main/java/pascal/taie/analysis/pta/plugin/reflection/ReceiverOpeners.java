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
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.util.collection.Sets;

import java.util.Set;

/**
 * Option {@code reflection-openers-reflective-receivers}: a reflective call
 * edge of {@code Method.invoke} to an instance method that makes its
 * receiver accessible ({@code setAccessible(boolean)} of AccessibleObject,
 * Field, Method and Constructor, {@code AccessibleObject.trySetAccessible})
 * opens the members of its receiver objects, with the class that calls
 * {@code Method.invoke} as the caller, as a {@code setAccessible} call
 * statement there would ({@link ReflectiveActionModel}); without the option
 * {@link UnseenFieldOpeners} opens every member (or, outside the JDK, every
 * member the caller may) for such an edge, whose receiver it does not see.
 * JDK 25 source: the method makes accessible only its receiver
 * ({@code setAccessible0} sets {@code override} of {@code this}), and
 * {@code Method.invoke} calls the target on the receiver it is given (the
 * analysis pairs each reflective edge with those receivers); the methods
 * are {@code @CallerSensitive}, and {@code Method.invoke} binds a
 * caller-sensitive target to its own caller
 * ({@code Reflection.getCallerClass()} in {@code Method.invoke}), so the
 * caller the target checks is the class of the {@code Method.invoke} call.
 * A receiver that is no member object (e.g. an AccessibleObject subclass of
 * the program) opens no member, as for a call statement. Edges of method
 * handles, method references and the static
 * {@code setAccessible(AccessibleObject[], boolean)} keep the rule of
 * {@link UnseenFieldOpeners}.
 */
final class ReceiverOpeners {

    /** The option that turns the rule on. */
    static final String OPTION = "reflection-openers-reflective-receivers";

    private static final String ACCESSIBLE_OBJECT = "java.lang.reflect.AccessibleObject";

    private static final String SET_ACCESSIBLE = "void setAccessible(boolean)";

    /** The instance methods that make their receiver accessible. */
    private final Set<JMethod> openers;

    private ReceiverOpeners(Set<JMethod> openers) {
        this.openers = openers;
    }

    /**
     * @return the rule over the opening methods of the analysed JDK that
     * exist
     */
    static ReceiverOpeners of(ClassHierarchy hierarchy) {
        Set<JMethod> openers = Sets.newSet();
        add(openers, hierarchy.getJREClass(ACCESSIBLE_OBJECT), SET_ACCESSIBLE);
        add(openers, hierarchy.getJREClass(ACCESSIBLE_OBJECT), "boolean trySetAccessible()");
        add(openers, hierarchy.getJREClass("java.lang.reflect.Field"), SET_ACCESSIBLE);
        add(openers, hierarchy.getJREClass("java.lang.reflect.Method"), SET_ACCESSIBLE);
        add(openers, hierarchy.getJREClass("java.lang.reflect.Constructor"), SET_ACCESSIBLE);
        return new ReceiverOpeners(Set.copyOf(openers));
    }

    private static void add(Set<JMethod> openers, @Nullable JClass clazz, String subsignature) {
        if (clazz != null) {
            JMethod method = clazz.getDeclaredMethod(Subsignature.get(subsignature));
            if (method != null) {
                openers.add(method);
            }
        }
    }

    /**
     * @return whether {@code callee} is an instance method that makes its
     * receiver accessible
     */
    boolean isOpener(JMethod callee) {
        return openers.contains(callee);
    }
}
