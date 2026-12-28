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

import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;

import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

/**
 * What option {@code proxy-classes} made and what it left open, in the
 * result of the pointer analysis under {@link #KEY}; absent when the option
 * is off.
 *
 * @param classes the made classes
 * @param rows    what was found at each place, in a fixed order. A place
 *                without a row of kind {@link Kind#OPEN} is complete.
 */
public record ProxyPlaces(List<ProxyClass> classes, List<Row> rows) {

    public static final String KEY = ProxyPlaces.class.getName();

    /**
     * A made class.
     *
     * @param interfaces its interfaces, in the order of the array
     * @param methods    the static field of each {@code Method} object that
     *                   the class hands to the handler, and the method that
     *                   the object stands for
     */
    public record ProxyClass(JClass type, List<JClass> interfaces, Map<JField, JMethod> methods) {
    }

    public enum Kind {

        /**
         * Objects of the class named by {@link Row#detail} are made here.
         */
        MADE,

        /**
         * The JVM makes no class for an interface list that arrives here.
         */
        REFUSED,

        /**
         * Objects may be missing here.
         */
        OPEN
    }

    /**
     * What was found at a place.
     */
    public record Row(Invoke place, Kind kind, String detail) {
    }

    /**
     * @return the calls with a row of kind {@link Kind#OPEN}
     */
    public Set<Invoke> openPlaces() {
        return rows.stream().filter(r -> r.kind() == Kind.OPEN).map(Row::place)
                .collect(Collectors.toUnmodifiableSet());
    }
}
