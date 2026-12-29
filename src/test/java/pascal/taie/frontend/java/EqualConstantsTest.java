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

package pascal.taie.frontend.java;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;

import java.util.HashSet;
import java.util.Objects;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Two ways that push the same constant and meet: the value has a definition
 * on both ways, not only on the one the front end read first. Fixture
 * {@code frontend/java/entry/EqualConstants}.
 */
public class EqualConstantsTest {

    private static final String MAIN = "EqualConstants";

    @ParameterizedTest
    @ValueSource(strings = {"smallInt", "wideOne", "below"})
    void everyWayDefinesWhatItUses(String method) {
        Main.main("-cp", "src/test/resources/frontend/java/entry", "-m", MAIN, "-a", "cfg");
        IR ir = Objects.requireNonNull(Objects.requireNonNull(
                World.get().getClassHierarchy().getClass(MAIN)).getDeclaredMethod(method)).getIR();
        assertEquals(2, waysToReturn(ir, 0, new HashSet<>(ir.getParams())), method);
    }

    /**
     * Follows the ways of a body without a loop.
     *
     * @return the number of ways that return
     */
    private static int waysToReturn(IR ir, int from, Set<Var> defined) {
        int at = from;
        while (true) {
            Stmt stmt = ir.getStmt(at);
            stmt.getUses().stream().filter(Var.class::isInstance).forEach(use ->
                    assertTrue(defined.contains(use), () -> use + " has no definition on a way to " + stmt));
            if (stmt instanceof DefinitionStmt<?, ?> definition && definition.getLValue() instanceof Var variable) {
                defined.add(variable);
            }
            if (stmt instanceof Return) {
                return 1;
            }
            if (stmt instanceof If test) {
                return waysToReturn(ir, test.getTarget().getIndex(), new HashSet<>(defined))
                        + waysToReturn(ir, at + 1, defined);
            }
            at = stmt instanceof Goto jump ? jump.getTarget().getIndex() : at + 1;
        }
    }
}
