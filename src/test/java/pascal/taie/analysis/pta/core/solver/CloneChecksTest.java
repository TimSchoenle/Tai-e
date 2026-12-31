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
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Sets;

import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code clone-checks-cloneable}: what is not {@code Cloneable} does
 * not come out of {@code Object.clone()}, and the exception comes out in its
 * place. Fixture {@code pta/copies/CloneChecked}.
 */
class CloneChecksTest {

    private static final String MAIN = "CloneChecked";

    private static final Set<String> EXCEPTION = Set.of("java.lang.CloneNotSupportedException");

    @Test
    void offCloneGivesBackEveryReceiverAndThrowsNothing() {
        PointerAnalysisResult pta = run(false, "");
        assertTrue(sink(pta, "shared").contains("CloneChecked$Plain"));
        assertTrue(sink(pta, "reflected").contains("CloneChecked$Plain"));
        assertEquals(Set.of(), sink(pta, "caughtShared"));
        // the handler of a reflective call gets what the library wraps as well
        assertTrue(sink(pta, "caughtReflected").stream().noneMatch(EXCEPTION::contains));
    }

    @Test
    void onOnlyWhatIsCloneableComesBackAndTheOthersThrow() {
        check(run(true, ""));
    }

    @Test
    void onTheSameHoldsWithTheRingsOfExceptions() {
        check(run(true, "exception-rings:true;"));
    }

    private static void check(PointerAnalysisResult pta) {
        // a superclass or an interface below Cloneable is as good as Cloneable itself
        assertEquals(Set.of("CloneChecked$Direct", "CloneChecked$BelowDirect",
                "CloneChecked$ByInterface", "CloneChecked$BelowInterface"), sink(pta, "shared"));
        assertEquals(EXCEPTION, sink(pta, "caughtShared"));
        assertEquals(Set.of("CloneChecked$Good"), sink(pta, "good"));
        // no receiver of this call is refused, so it throws nothing
        assertEquals(Set.of(), sink(pta, "caughtGood"));
        assertEquals(Set.of("java.lang.Object[]"), sink(pta, "array"));
        Set<String> reflected = sink(pta, "reflected");
        assertTrue(reflected.contains("CloneChecked$Direct"), reflected::toString);
        assertTrue(!reflected.contains("CloneChecked$Plain"), reflected::toString);
        assertTrue(sink(pta, "caughtReflected").containsAll(EXCEPTION));
    }

    private static PointerAnalysisResult run(boolean on, String more) {
        Main.main("-cp", "src/test/resources/pta/copies", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:false;"
                        + DefaultSolver.COPIES_PER_CALL_SITE + ":true;"
                        + CloneChecks.OPTION + ":" + on + ";" + more);
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static Set<String> sink(PointerAnalysisResult pta, String name) {
        JMethod sink = Objects.requireNonNull(World.get().getClassHierarchy()
                .getMethod("<" + MAIN + ": void " + name + "(java.lang.Object)>"));
        return pta.getPointsToSet(sink.getIR().getParam(0)).stream()
                .map(o -> o.getType().getName())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }
}
