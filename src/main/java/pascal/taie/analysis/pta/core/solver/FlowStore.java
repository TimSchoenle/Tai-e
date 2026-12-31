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

/**
 * Pairs of pointers with a tag, each pointer by its index, added during a
 * solve and asked for by their source after it.
 */
interface FlowStore {

    /**
     * What a pair says besides its source.
     */
    interface PairConsumer {
        void accept(int target, int tag);
    }

    /**
     * @throws IllegalStateException if {@link #forEach} was called before.
     */
    void add(int source, int target, int tag);

    /**
     * @return the number of pairs added.
     */
    int size();

    /**
     * Gives the pairs of a source in the order they were added. The first
     * call groups them; nothing can be added from then on.
     */
    void forEach(int source, PairConsumer action);

    /**
     * Gives back what the store holds outside the heap; it must not be used
     * afterwards.
     */
    void close();
}
