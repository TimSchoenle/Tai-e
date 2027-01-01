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

import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * The names that a getMethod or getDeclaredMethod call was already asked for
 * on an array class. {@link StringBasedModel} answers every array class as
 * {@code Object}, so the first array class at a call in a context gets the
 * answer of all of them, and an array class that comes later is asked only
 * for the names that are new since.
 */
final class ArrayClassLookups {

    private final Map<CSCallSite, Set<String>> asked = Maps.newMap();

    /**
     * Notes {@code names} as asked at {@code site}.
     *
     * @return those of {@code names} that were not asked there before, in their order
     */
    List<String> unasked(CSCallSite site, List<String> names) {
        if (names.isEmpty()) {
            return names;
        }
        Set<String> known = asked.computeIfAbsent(site, s -> Sets.newHybridSet());
        return names.stream().filter(known::add).toList();
    }
}
