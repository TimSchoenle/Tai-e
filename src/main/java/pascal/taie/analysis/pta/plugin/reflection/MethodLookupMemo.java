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

import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Reflections;
import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/**
 * The methods a getMethod or getDeclaredMethod call may return for a class
 * and a method name, answered from a per-class index of the methods by name.
 * <p>
 * Every context of every call site, and every pair of class object and name
 * object at it, asks again for the same classes. The answer depends only on
 * the class's declared methods and its supertypes, which are fixed once the
 * world is built ({@code JClass.declaredMethods} is unmodifiable), so an index
 * never goes stale. An index holds only names some method of its answers has:
 * a name no method answers stores nothing, so the storage is bounded by the
 * method counts of the classes asked, not by the classes times the names
 * asked. getMethod reads the per-class index {@link Reflections} keeps
 * for {@link Reflections#getMethodList(JClass, String)}; getDeclaredMethod
 * reads an index built here once per class from
 * {@link JClass#getDeclaredMethods()}, in its order, as
 * {@link Reflections#getDeclaredMethods(JClass, String)} filters it. Both
 * answers are the lists those two methods give, in their order.
 */
final class MethodLookupMemo {

    /**
     * The declared methods of each class asked, grouped by name, each group in declaration order.
     */
    private final Map<JClass, Map<String, List<JMethod>>> declaredByName = Maps.newMap();

    /**
     * @param declared {@code true} for getDeclaredMethod, {@code false} for getMethod
     * @return the methods of {@code clazz} named {@code name} that the call may return,
     * in the order of {@link InferenceModel#methods(boolean, JClass, String)}
     */
    List<JMethod> get(boolean declared, JClass clazz, String name) {
        if (!declared) {
            return Reflections.getMethodList(clazz, name);
        }
        return declaredByName.computeIfAbsent(clazz, MethodLookupMemo::indexDeclared)
                .getOrDefault(name, List.of());
    }

    /**
     * Test hook.
     *
     * @return the number of method names this memo stores, over all classes
     * (the getMethod index is kept by {@link Reflections}, not here)
     */
    int storedNames() {
        int names = 0;
        for (Map<String, List<JMethod>> byName : declaredByName.values()) {
            names += byName.size();
        }
        return names;
    }

    /**
     * @return the declared methods of {@code clazz} grouped by name, each group in
     * declaration order, as a compact unmodifiable map (only looked up, never iterated)
     */
    private static Map<String, List<JMethod>> indexDeclared(JClass clazz) {
        Map<String, List<JMethod>> byName = Maps.newMap();
        for (JMethod m : clazz.getDeclaredMethods()) {
            byName.computeIfAbsent(m.getName(), n -> new ArrayList<>(1)).add(m);
        }
        byName.replaceAll((n, methods) -> List.copyOf(methods));
        return Map.copyOf(byName);
    }
}
