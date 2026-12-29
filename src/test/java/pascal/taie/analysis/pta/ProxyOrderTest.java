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

import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.analysis.pta.plugin.reflection.ProxyModelTest;

import java.nio.file.Path;
import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Option {@code proxy-classes}: the result does not depend on the order of
 * the solve ({@link OrderShuffleTest}).
 */
class ProxyOrderTest {

    @ParameterizedTest
    @ValueSource(strings = {"TwoInterfaces", "SeveralClasses", "Reflective", "Exceptions",
            "ByConstructor", "BesideAnUnknownClass", "TestedInterface"})
    void theResultDoesNotDependOnTheOrder(String program, @TempDir Path classes) {
        ProxyModelTest.compile(classes);
        String options = ProxyModelTest.options("1-obj", true)
                + ";reflection-members:true;class-tests:true";
        assertEquals(List.of(), OrderShuffleTest.compare("Proxies$" + program, options,
                ProxyModelTest.arguments(classes, program, options)));
    }
}
