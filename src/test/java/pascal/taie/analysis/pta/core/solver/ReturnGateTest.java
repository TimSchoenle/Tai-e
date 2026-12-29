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
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * {@link ReturnGate#either}: one gate is enough, for both questions.
 */
class ReturnGateTest {

    @Test
    void oneOfTwoGatesIsEnough() {
        for (boolean first : new boolean[] {false, true}) {
            for (boolean second : new boolean[] {false, true}) {
                ReturnGate held = ReturnGate.either(gate(first, false), gate(second, false));
                assertEquals(first || second, held.holds(null, null));
                assertEquals(false, held.covers(null));
                ReturnGate covered = ReturnGate.either(gate(false, first), gate(false, second));
                assertEquals(false, covered.holds(null, null));
                assertEquals(first || second, covered.covers(null));
            }
        }
    }

    private static ReturnGate gate(boolean holds, boolean covers) {
        return new ReturnGate() {
            @Override
            public boolean holds(CSCallSite site, JMethod callee) {
                return holds;
            }

            @Override
            public boolean covers(Invoke invoke) {
                return covers;
            }
        };
    }
}
