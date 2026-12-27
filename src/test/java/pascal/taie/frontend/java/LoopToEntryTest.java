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

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Nop;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.Arrays;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;

/**
 * A jump to the first instruction of a method: the value a loop writes into
 * a parameter reaches the loop body. Fixture
 * {@code frontend/java/entry/LoopToEntry}.
 */
public class LoopToEntryTest {

    private static final String MAIN = "LoopToEntry";

    /**
     * Both a real run's receivers, {@code Node} and {@code Last}, are found.
     */
    @ParameterizedTest
    @ValueSource(strings = {"doWhile", "switched", "plain"})
    void loopBodySeesTheOverwrittenParameter(String method) {
        for (boolean ssa : new boolean[]{false, true}) {
            assertEquals(Set.of("<LoopToEntry$Node: void visit()>",
                            "<LoopToEntry$Last: void visit()>"),
                    visited(method, ssa), method + " ssa " + ssa);
        }
    }

    /**
     * A method without a jump to its first instruction keeps its body.
     */
    @Test
    void otherMethodsGetNoExtraStatement() {
        Main.buildWorld("-cp", "src/test/resources/frontend/java/entry", "-m", MAIN);
        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN));
        JMethod plain = Objects.requireNonNull(main.getDeclaredMethod("plain"));
        assertFalse(plain.getIR().stmts().anyMatch(Nop.class::isInstance));
    }

    private static Set<String> visited(String method, boolean ssa) {
        String[] args = {"-cp", "src/test/resources/frontend/java/entry", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:true", "--ssa"};
        Main.main(ssa ? args : Arrays.copyOf(args, args.length - 1));
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN));
        Invoke visit = Objects.requireNonNull(main.getDeclaredMethod(method)).getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("visit"))
                .findFirst().orElseThrow();
        return pta.getCallGraph().getCalleesOf(visit).stream()
                .map(JMethod::getSignature)
                .collect(Collectors.toSet());
    }
}
