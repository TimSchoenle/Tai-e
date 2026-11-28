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
import pascal.taie.util.collection.Maps;

import java.util.List;
import java.util.Map;

/**
 * The answer of a getMethod or getDeclaredMethod call for a class and a
 * method name, computed once per (API, class, name) and then returned as is.
 * <p>
 * Every context of every call site, and every pair of class object and name
 * object at it, asks again for the same few (class, name) pairs. The answer
 * depends only on the class's declared methods and its supertypes, which are
 * fixed once the world is built ({@code JClass.declaredMethods} is
 * unmodifiable; {@code Reflections.getMethods} memoizes on the same ground),
 * so a memo held by one solve never goes stale. The first lookup of a key runs
 * at the same point of the solve as before, so the objects it creates get the
 * same indexes; later lookups return the same list in the same order.
 *
 * @param <T> the element type of an answer
 */
final class MethodLookupMemo<T> {

    /**
     * Computes the answer for one key; called once per key.
     */
    @FunctionalInterface
    interface Lookup<T> {
        List<T> lookup(boolean declared, JClass clazz, String name);
    }

    private final Lookup<T> lookup;

    private final Map<JClass, Map<String, List<T>>> publicAnswers = Maps.newMap();

    private final Map<JClass, Map<String, List<T>>> declaredAnswers = Maps.newMap();

    MethodLookupMemo(Lookup<T> lookup) {
        this.lookup = lookup;
    }

    /**
     * @param declared {@code true} for getDeclaredMethod, {@code false} for getMethod
     * @return the answer for the key, computed on its first request
     */
    List<T> get(boolean declared, JClass clazz, String name) {
        Map<String, List<T>> byName = (declared ? declaredAnswers : publicAnswers)
                .computeIfAbsent(clazz, c -> Maps.newMap());
        List<T> answer = byName.get(name);
        if (answer == null) {
            answer = List.copyOf(lookup.lookup(declared, clazz, name));
            byName.put(name, answer);
        }
        return answer;
    }
}
