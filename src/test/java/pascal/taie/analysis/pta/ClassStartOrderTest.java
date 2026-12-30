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

package pascal.taie.analysis.pta;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Option {@code class-start-exceptions}: the result does not depend on the
 * order of the solve ({@link OrderShuffleTest}), although the exceptions that
 * wait for the same method go on together.
 */
class ClassStartOrderTest {

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci", "cs:1-obj", "cs:1-call", "cs:1-type",
            "cs:1-obj;call-hubs:true;share-points-to-sets:true;pack-cold-sets:4;pack-cold-deltas:4"
                    + ";lambda-shared-edges:true;lambda-deterministic-order:true"})
    void theResultDoesNotDependOnTheOrder(String contexts) {
        String options = contexts + ";implicit-entries:false;only-app:true"
                + ";distinguish-string-constants:all;reflection-inference:string-constant"
                + ";reflection-members:true;proxy-classes:true"
                + ";initialize-default-superinterfaces:true;class-start-exceptions:true";
        assertEquals(List.of(), OrderShuffleTest.compare("classstarts", "ClassStarts", options));
    }
}
