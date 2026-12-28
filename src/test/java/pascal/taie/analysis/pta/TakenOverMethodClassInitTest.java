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
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * A call of a static method or constructor starts its class (JVM Spec. 5.5),
 * also when a plugin takes over the analysis of the method. Fixture
 * {@code pta/classinit/TakenOver}.
 */
class TakenOverMethodClassInitTest {

    /**
     * Takes over the methods named {@code taken} and a constructor.
     */
    public static final class Taking implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            take("ByCall", "taken");
            take("ByConstructor", "<init>");
            take("Uncalled", "taken");
        }

        private void take(String inner, String method) {
            JClass owner = Objects.requireNonNull(World.get().getClassHierarchy()
                    .getClass("TakenOver$" + inner));
            solver.addIgnoredMethod(Objects.requireNonNull(owner.getDeclaredMethod(method)));
        }
    }

    @Test
    void aCallOfATakenOverMethodStartsItsClass() {
        assertEquals(Set.of("TakenOver$ByCall.<clinit>", "TakenOver$ByConstructor.<clinit>"),
                callersOfStarted(";plugins:[" + Taking.class.getName() + "]"));
    }

    @Test
    void withoutThePluginTheBodiesRunToo() {
        assertEquals(Set.of("TakenOver$ByCall.<clinit>", "TakenOver$ByConstructor.<clinit>",
                        "TakenOver$ByCall.taken", "TakenOver$ByConstructor.<init>"),
                callersOfStarted(""));
    }

    private static Set<String> callersOfStarted(String options) {
        Main.main("-cp", "src/test/resources/pta/classinit", "-m", "TakenOver",
                "-a", PointerAnalysis.ID + "=implicit-entries:false;only-app:true" + options);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        return pta.getCallGraph().edges()
                .filter(e -> e.getCallee().getName().equals("started"))
                .map(e -> e.getCallSite())
                .map(Invoke::getContainer)
                .map(TakenOverMethodClassInitTest::name)
                .collect(Collectors.toSet());
    }

    private static String name(JMethod method) {
        return method.getDeclaringClass().getName() + "." + method.getName();
    }
}
