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

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.SplitsFixture;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;

import java.nio.file.Path;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-caller-class}. Fixture
 * {@code pta/splits/app/CallerNames}.
 */
class CallerClassNamesTest {

    private static SplitsFixture fixture;

    @BeforeAll
    static void compile(@TempDir Path classes) {
        fixture = new SplitsFixture(classes);
    }

    private static final String OPTIONS = "only-app:true;reflection-inference:string-constant;"
            + "plugins:[" + FrameNamesPlugin.class.getName() + ']';

    private static final String ON = ";reflection-caller-class:true";

    /** The object of an unknown class, which the frames give in any case. */
    private static final String UNKNOWN = "unknown";

    @Test
    void withoutTheOptionTheClassIsUnknown() {
        PointerAnalysisResult pta = run("CallerNames", "");
        assertEquals(Set.of(UNKNOWN), namesAskedIn(pta, "CallerNames$First", "define"));
        assertEquals(Set.of("callerClass", "itself", "callerByFunction",
                "libraryCallerClass",
                "byInstance", "main", "<clinit>"), unresolved(pta));
    }

    @Test
    void theClassesOfTheCallersAreTheResults() {
        PointerAnalysisResult pta = run("CallerNames", ON);
        assertEquals(Set.of("CallerNames$First", "CallerNames$Second", UNKNOWN),
                namesAskedIn(pta, "CallerNames$First", "define"));
        assertEquals(Set.of(UNKNOWN), namesAskedIn(pta, "CallerNames", "main"));
    }

    /**
     * Frame 1 is another question, and a method that is called through a
     * function object, or by a library, has a caller the frames may show
     * otherwise.
     * The others may have a caller that the call graph does not show.
     */
    @Test
    void onlyTheAnsweredCallLeavesTheUnknownOnes() {
        assertEquals(Set.of("itself", "callerByFunction", "libraryCallerClass",
                "byInstance", "main", "<clinit>"),
                unresolved(run("CallerNames", ON)));
    }

    /**
     * The classes are results all the same.
     */
    @Test
    void aCallerOfUnknownOriginAnswersNothing() {
        PointerAnalysisResult pta = run(SplitsFixture.sourceArguments("CallerNames", OPTIONS + ON));
        assertEquals(Set.of("callerClass", "itself", "callerByFunction",
                "libraryCallerClass",
                "byInstance", "main", "<clinit>"), unresolved(pta));
        assertEquals(Set.of("CallerNames$First", "CallerNames$Second", UNKNOWN),
                namesAskedIn(pta, "CallerNames$First", "define"));
    }

    @Test
    void aProgramWithoutSuchACallIsRefused() {
        Throwable thrown = assertThrows(Throwable.class, () -> run("Functions", ON));
        while (!(thrown instanceof ConfigException) && thrown.getCause() != null) {
            thrown = thrown.getCause();
        }
        assertTrue(String.valueOf(thrown.getMessage()).contains("finds no call"), thrown::toString);
    }

    @Test
    void whatTheApplicationIsMustBeKnown() {
        Throwable thrown = assertThrows(Throwable.class, () ->
                run(fixture.argumentsWithoutApplication("CallerNames", OPTIONS + ON)));
        while (!(thrown instanceof ConfigException) && thrown.getCause() != null) {
            thrown = thrown.getCause();
        }
        assertTrue(String.valueOf(thrown.getMessage()).contains("-acp"), thrown::toString);
    }

    private static PointerAnalysisResult run(String main, String options) {
        return run(fixture.arguments(main, OPTIONS + options));
    }

    private static PointerAnalysisResult run(String[] arguments) {
        Main.main(arguments);
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static Set<String> unresolved(PointerAnalysisResult pta) {
        return pta.<Set<Invoke>>getResult(UnresolvedReflection.KEY).stream()
                .map(call -> call.getContainer().getName())
                .collect(Collectors.toSet());
    }

    /**
     * @return the classes whose name the method asks for
     */
    private static Set<String> namesAskedIn(PointerAnalysisResult pta, String type, String method) {
        JClass jclass = Objects.requireNonNull(World.get().getClassHierarchy().getClass(type));
        return Objects.requireNonNull(jclass.getDeclaredMethod(method)).getIR().invokes(false)
                .filter(call -> call.getMethodRef().getName().equals("getName"))
                .map(call -> ((InvokeInstanceExp) call.getInvokeExp()).getBase())
                .flatMap(base -> pta.getPointsToSet(base).stream())
                .map(obj -> obj.getAllocation() instanceof ClassLiteral known
                        ? known.getTypeValue().getName() : UNKNOWN)
                .collect(Collectors.toSet());
    }
}
