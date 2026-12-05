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

import org.junit.jupiter.api.Test;

import java.util.List;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.assertEquals;

public class ForNameReportTest {

    @Test
    void theReportedCountsAreOneAndFiveTimesEachPowerOfTen() {
        assertEquals(List.of(10, 50, 100, 500, 1000, 5000, 10000), reported(10));
        assertEquals(List.of(2, 10, 20, 100, 200, 1000, 2000, 10000), reported(2));
    }

    @Test
    void aFirstOfOneReportsEveryCountBelowTenAndNotPositiveNone() {
        assertEquals(List.of(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 50, 100, 500, 1000, 5000, 10000), reported(1));
        assertEquals(List.of(), reported(0));
        assertEquals(List.of(), reported(-1));
        assertEquals(List.of(), reported(-10));
    }

    private static List<Integer> reported(int first) {
        return IntStream.rangeClosed(1, 10000)
                .filter(count -> InferenceModel.isReportedCount(count, first))
                .boxed()
                .toList();
    }
}
