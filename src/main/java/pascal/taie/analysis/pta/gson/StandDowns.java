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

package pascal.taie.analysis.pta.gson;

import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/**
 * The failed checks of option {@code gson-read-closure} found in one
 * build, in the order found, each message once. The checks go on after a
 * failure so that one log shows every reason; any recorded failure stands
 * the option down.
 */
final class StandDowns {

    private final Map<String, StandDown> found = Maps.newLinkedHashMap();

    void add(StandDown standDown) {
        found.putIfAbsent(standDown.getMessage(), standDown);
    }

    boolean isEmpty() {
        return found.isEmpty();
    }

    /**
     * @return the failures in the order found.
     */
    List<StandDown> all() {
        return new ArrayList<>(found.values());
    }
}
