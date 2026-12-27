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

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.invokedynamic.LambdaAnalysis;
import pascal.taie.analysis.pta.plugin.invokedynamic.LambdaClasses;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * What a plugin outside of the packages of the analysis can ask, without
 * reflection.
 */
class PluginAccessTest {

    /**
     * Takes over {@code StaticHelper#pass} and asks the solver about it.
     */
    public static final class Taking implements Plugin {

        private static boolean ofTaken;

        private static boolean ofOther;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            solver.addIgnoredMethod(method("pass"));
        }

        @Override
        public void onFinish() {
            ofTaken = solver.isIgnoredMethod(method("pass"));
            ofOther = solver.isIgnoredMethod(method("main"));
        }

        private static JMethod method(String name) {
            JClass main = Objects.requireNonNull(
                    World.get().getClassHierarchy().getClass("StaticHelper"));
            return Objects.requireNonNull(main.getDeclaredMethod(name));
        }
    }

    @Test
    void theSolverTellsWhichMethodsPluginsTookOver() {
        Main.main("-cp", "src/test/resources/pta/contextsensitivity", "-m", "StaticHelper",
                "-a", PointerAnalysis.ID + "=implicit-entries:false;only-app:true;plugins:["
                        + Taking.class.getName() + "]");
        assertTrue(Taking.ofTaken);
        assertFalse(Taking.ofOther);
    }

    /**
     * The types are the ones the analysis gives the lambdas' objects.
     */
    @Test
    void theTypeOfALambdaIsReadWithoutTheAnalysis() {
        String[] program = {"-cp", "src/test/resources/world", "-m", "LambdaAdded"};
        Main.main(program[0], program[1], program[2], program[3],
                "-a", PointerAnalysis.ID + "=implicit-entries:false;only-app:true");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<String> analysed = pta.getObjects().stream()
                .filter(LambdaAnalysis::isLambdaObj)
                .map(o -> o.getType().getName())
                .collect(Collectors.toSet());

        Main.buildWorld(program);
        LambdaClasses classes = new LambdaClasses(
                World.get().getClassHierarchy(), World.get().getTypeSystem());
        Set<String> read = Objects.requireNonNull(World.get().getClassHierarchy()
                        .getClass("LambdaAdded")).getDeclaredMethods().stream()
                .flatMap(m -> m.getIR().invokes(true))
                .filter(i -> i.isDynamic() && LambdaAnalysis.isLambdaMetaFactory(i))
                .map(i -> classes.typeOf((InvokeDynamic) i.getInvokeExp()).getName())
                .collect(Collectors.toSet());
        assertEquals(2, read.size(), read::toString);
        assertEquals(analysed, read);
    }
}
