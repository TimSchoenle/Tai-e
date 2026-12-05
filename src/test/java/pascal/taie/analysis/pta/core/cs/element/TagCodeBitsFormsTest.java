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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;

/**
 * All of {@link OutEdgeFormsTest} with the option {@code tag-code-bits},
 * without the verification.
 */
class TagCodeBitsFormsTest extends OutEdgeFormsTest {

    private boolean verify;

    @BeforeEach
    void packCodes() {
        verify = MapBasedCSManager.verifyTagCodes;
        MapBasedCSManager.verifyTagCodes = false;
        MapBasedCSManager.setTagCodeBits(true);
    }

    @AfterEach
    void reset() {
        MapBasedCSManager.verifyTagCodes = verify;
        MapBasedCSManager.setTagCodeBits(false);
    }
}
