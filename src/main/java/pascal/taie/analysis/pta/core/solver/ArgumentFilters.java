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

package pascal.taie.analysis.pta.core.solver;

import org.jspecify.annotations.Nullable;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.util.collection.Maps;

import java.util.Map;

/**
 * The per-call-site argument filters of a solve: the transfer of argument
 * {@code i} of a call into the parameter (or the argument relay of a call
 * hub) of every callee. Only edges of normal call kinds pass through it
 * ({@link DefaultSolver#processCallEdge} and the hub members); reflective
 * and plugin edges are not filtered. Needs {@code pfg-transfer-union}: an
 * unfiltered flow into the same parameter from another call keeps its own
 * transfer beside the filter.
 */
final class ArgumentFilters {

    private final Map<Invoke, @Nullable Transfer[]> filters = Maps.newMap();

    void register(Invoke invoke, int index, Transfer filter) {
        Transfer[] forCall = filters.computeIfAbsent(invoke,
                i -> new Transfer[i.getInvokeExp().getArgCount()]);
        if (forCall[index] != null) {
            throw new IllegalStateException("argument " + index + " of " + invoke
                    + " has a filter");
        }
        forCall[index] = filter;
    }

    /**
     * @return the filters of the arguments of the call (null where an
     * argument has none), or null if no argument has one.
     */
    @Nullable Transfer @Nullable [] of(Invoke invoke) {
        return filters.get(invoke);
    }
}
