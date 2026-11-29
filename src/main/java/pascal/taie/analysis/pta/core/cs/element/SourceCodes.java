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

package pascal.taie.analysis.pta.core.cs.element;

import java.util.Arrays;

/**
 * One-byte codes, stable for life, of the distinct sources of one call site.
 * The codes of a {@link SourceColumn} are renumbered at each growth of its
 * table; the callees of the site hold the codes of this object, which is
 * handed from column to column and kept when a column gives way to an array.
 * <p>
 * Sources are compared by identity and found by a scan: no method calls
 * {@link EdgeSource#hashCode} or {@link EdgeSource#equals}, so this object
 * moves and adds no first hash code.
 */
final class SourceCodes {

    /**
     * The code that stands for a source without a code of its own. Code 0
     * is free for the owner's use.
     */
    static final int ESCAPE = 255;

    private static final int MAX_CODE = ESCAPE - 1;

    /**
     * The sources by code; index 0 is unused.
     */
    private EdgeSource[] sources = new EdgeSource[4];

    /**
     * The highest code given.
     */
    private int count;

    /**
     * @return the code of {@code source}, a new one if it has none and one
     * is left; else {@link #ESCAPE}
     */
    int codeOf(EdgeSource source) {
        int code = find(source);
        if (code != ESCAPE || count == MAX_CODE) {
            return code;
        }
        ++count;
        if (count == sources.length) {
            sources = Arrays.copyOf(sources, count * 2);
        }
        sources[count] = source;
        return count;
    }

    /**
     * @return the code of {@code source}, {@link #ESCAPE} if it has none
     */
    int find(EdgeSource source) {
        for (int code = 1; code <= count; ++code) {
            if (sources[code] == source) {
                return code;
            }
        }
        return ESCAPE;
    }

    /**
     * @return the source with the code {@code code}, which was given before
     */
    EdgeSource get(int code) {
        return sources[code];
    }
}
