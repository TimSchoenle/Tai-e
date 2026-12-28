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

package pascal.taie.analysis.pta.core.cs.selector;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.SplitsFixture;
import pascal.taie.analysis.pta.core.cs.selector.other.FewSelector;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;

import java.nio.file.Path;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The options that split further calls ({@link SplittingSelector}). Fixtures
 * {@code pta/splits}: {@code app} is the application, {@code lib} its library.
 */
class SplittingSelectorTest {

    private static SplitsFixture fixture;

    @BeforeAll
    static void compile(@TempDir Path classes) {
        fixture = new SplitsFixture(classes);
    }

    // ---- throwable-receiver-contexts

    @Test
    void throwablesShareTheirCauses() {
        receivers("Throwables", "printStackTrace", "").forEach(found ->
                assertTrue(found.containsAll(Set.of("WrapsA", "WrapsB", "CauseA", "CauseB"))));
    }

    /**
     * A throwable without a cause is its own.
     */
    @Test
    void eachThrowableHasItsOwnCause() {
        assertEquals(List.of(Set.of("WrapsA", "CauseA"), Set.of("WrapsB", "CauseB")),
                receivers("Throwables", "printStackTrace", "throwable-receiver-contexts:true"));
    }

    private static PointerAnalysisResult run(String main, String options) {
        Main.main(fixture.arguments(main, "only-app:false;cs:1-"
                + FewSelector.class.getName() + ';' + options));
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return for each call of the named method in main, in order, the simple
     * names of the classes of its receiver objects
     */
    private static List<Set<String>> receivers(String main, String callee, String options) {
        PointerAnalysisResult pta = run(main, options);
        JClass jclass = Objects.requireNonNull(World.get().getClassHierarchy().getClass(main));
        return Objects.requireNonNull(jclass.getDeclaredMethod("main")).getIR()
                .invokes(false)
                .filter(call -> call.getMethodRef().getName().equals(callee))
                .map(Invoke::getInvokeExp)
                .map(exp -> pta.getPointsToSet(((InvokeInstanceExp) exp).getBase()).stream()
                        .map(obj -> obj.getType().getName())
                        .map(name -> name.substring(name.indexOf('$') + 1))
                        .collect(Collectors.toSet()))
                .toList();
    }
}
