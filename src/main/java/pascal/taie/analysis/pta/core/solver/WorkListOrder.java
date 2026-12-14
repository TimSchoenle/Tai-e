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

import pascal.taie.config.ConfigException;

/**
 * The order in which the work list polls its pending pointers (option
 * {@code worklist-order}, px/s118 fx1). Call edges are polled before
 * pointers in every order, and a pointer that receives a delta while it is
 * pending keeps one entry, so only which pending pointer fires next
 * differs; the solved result does not depend on it.
 */
enum WorkListOrder {
    /**
     * {@code fifo}: the order of first pending insertion (the work list's
     * own order).
     */
    FIFO,
    /**
     * {@code topo}: the pending pointer whose strongly connected component
     * of the pointer flow graph comes first in a topological order of the
     * components ({@link PfgTopoRanks}), so that a pointer tends to fire
     * after the pointers that flow into it have fired and its delta holds
     * their objects at once. Pointers created after the last ranking come
     * first; ties go to the lower pointer index. The ranks are computed at
     * the first poll and again when the number of pointers has grown by
     * half since the last ranking.
     */
    TOPO,
    /**
     * {@code lrf}: the pending pointer that was polled least recently
     * (never polled first); ties go to the lower pointer index.
     */
    LRF;

    static WorkListOrder of(String value) {
        return switch (value) {
            case "fifo" -> FIFO;
            case "topo" -> TOPO;
            case "lrf" -> LRF;
            default -> throw new ConfigException(
                    "worklist-order must be fifo, topo or lrf: " + value);
        };
    }
}
