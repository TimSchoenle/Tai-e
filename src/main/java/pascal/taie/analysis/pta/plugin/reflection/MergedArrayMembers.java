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

import pascal.taie.analysis.pta.core.heap.MergedArrayObjs;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.type.ArrayType;

import java.util.Set;

/**
 * The members of the merged arrays of option {@code reflective-array-merge}
 * in the result of the pointer analysis: under {@link #KEY}, a read-only map
 * from each merged object ({@link MergedArrayObjs}), an {@link Obj}, to the
 * {@link Set} of the {@link ArrayType}s of the arrays it stands for, over all
 * contexts of its site. The classes that keep their own arrays at a site are
 * members as well.
 * <p>
 * The map is there when the analysis has finished; it is empty when no site
 * exceeded the threshold, and absent when the option is off. The order of the
 * map and of its sets is not fixed.
 */
public final class MergedArrayMembers {

    /**
     * The key of the map in the result of the pointer analysis.
     */
    public static final String KEY = MergedArrayMembers.class.getName();

    private MergedArrayMembers() {
    }
}
