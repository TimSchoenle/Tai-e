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

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

public class FlowLogTest {

    private static List<List<Integer>> of(FlowLog log, int source) {
        List<List<Integer>> pairs = new ArrayList<>();
        log.forEach(source, (target, tag) -> pairs.add(List.of(target, tag)));
        return pairs;
    }

    @Test
    void anEmptyLogHasNoPairs() {
        FlowLog log = new FlowLog();
        assertEquals(0, log.size());
        assertEquals(List.of(), of(log, 0));
    }

    /**
     * More pairs than two chunks hold, some sources without a pair.
     */
    @Test
    void eachSourceGivesItsPairsInTheOrderTheyWereAdded() {
        FlowLog log = new FlowLog();
        Map<Integer, List<List<Integer>>> expected = new TreeMap<>();
        Random random = new Random(1);
        int count = (2 << 18) + 5;
        for (int i = 0; i < count; i++) {
            int source = random.nextInt(1000) * 3;
            int target = Integer.MAX_VALUE - i;
            log.add(source, target, i % 7);
            expected.computeIfAbsent(source, s -> new ArrayList<>())
                    .add(List.of(target, i % 7));
        }
        assertEquals(count, log.size());
        for (int source = 0; source < 3010; source++) {
            assertEquals(expected.getOrDefault(source, List.of()), of(log, source));
        }
    }

    @Test
    void nothingIsAddedAfterTheFirstQuestion() {
        FlowLog log = new FlowLog();
        log.add(1, 2, 3);
        assertEquals(List.of(List.of(2, 3)), of(log, 1));
        assertThrows(IllegalStateException.class, () -> log.add(1, 2, 3));
    }
}
