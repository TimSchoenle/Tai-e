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

package pascal.taie.frontend.java.closedworld;

import pascal.taie.language.classes.ClassSource;

import java.util.List;

/**
 * @param dependencies   the classes the resolved classes refer to
 * @param resolvedSource the resolved classes
 * @param namedClasses   the classes the resolved classes may load by a
 *                       constant string ({@link ForNameConstants}) or by
 *                       another way; they join the closed world when the
 *                       project has them
 */
record ResolveResult(List<String> dependencies,
                     List<ClassSource> resolvedSource,
                     List<String> namedClasses) {

    ResolveResult(List<String> dependencies, List<ClassSource> resolvedSource) {
        this(dependencies, resolvedSource, List.of());
    }
}
