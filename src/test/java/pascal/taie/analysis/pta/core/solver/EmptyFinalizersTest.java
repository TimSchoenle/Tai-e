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

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Signatures;
import pascal.taie.util.collection.Sets;

import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code empty-finalizers-unregistered}: which objects
 * {@code Finalizer.register} gets. Fixture {@code pta/finalizers/Finalizers}.
 */
class EmptyFinalizersTest {

    private static final String MAIN = "Finalizers";

    private static Set<String> off;

    private static Set<String> on;

    @BeforeAll
    static void solve() {
        off = registered(false);
        on = registered(true);
    }

    @Test
    void offEveryOverrideRegisters() {
        assertEquals(Set.of("Empty", "BelowEmpty", "Full", "BelowFull", "EmptyBelowFull",
                "BelowEmptyBelowFull", "FullBelowEmpty", "Idle", "Constant"), off);
    }

    @Test
    void onlyTheOneReturnInstructionIsEmpty() {
        assertTrue(!on.contains("Empty"), on::toString);
        assertTrue(!on.contains("Constant"), on::toString);
        assertTrue(on.contains("Full"), on::toString);
        assertTrue(on.contains("Idle"), on::toString);
    }

    @Test
    void anEmptyOverrideCountsBelowAFinalizerThatIsNotEmpty() {
        assertTrue(!on.contains("EmptyBelowFull"), on::toString);
        assertTrue(on.contains("FullBelowEmpty"), on::toString);
    }

    @Test
    void aClassWithoutItsOwnHasThatOfItsSuperclass() {
        assertTrue(!on.contains("BelowEmpty"), on::toString);
        assertTrue(!on.contains("BelowEmptyBelowFull"), on::toString);
        assertTrue(on.contains("BelowFull"), on::toString);
    }

    @Test
    void onNothingIsRegisteredThatWasNotBefore() {
        assertTrue(off.containsAll(on), on::toString);
    }

    /**
     * @return the classes of the fixture whose objects reach
     * {@code Finalizer.register}, without the name of the outer class
     */
    private static Set<String> registered(boolean unregistered) {
        Main.main("-cp", "src/test/resources/pta/finalizers", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:false;"
                        + DefaultSolver.EMPTY_FINALIZERS + ":" + unregistered);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JMethod register = Objects.requireNonNull(World.get().getClassHierarchy()
                .getJREMethod(Signatures.FINALIZER_REGISTER));
        return pta.getPointsToSet(register.getIR().getParam(0)).stream()
                .map(o -> o.getType().getName())
                .filter(name -> name.startsWith(MAIN + "$"))
                .map(name -> name.substring(MAIN.length() + 1))
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }
}
