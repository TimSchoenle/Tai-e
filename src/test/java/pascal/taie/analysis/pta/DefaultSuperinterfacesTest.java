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

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.language.classes.JMethod;

import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code initialize-default-superinterfaces} under the client
 * run's options (fixture {@code DefaultSuperinterfaces}): it initializes
 * exactly the superinterfaces the JVM initializes, and without it none, as
 * before. It only adds facts.
 */
class DefaultSuperinterfacesTest {

    private static final String OPTION = "initialize-default-superinterfaces:true;";

    /**
     * Reached without the option: {@code early} and {@code alone} through the
     * static field reads, {@code sink} through {@code Own}'s initializer.
     */
    private static final Set<String> OFF = Set.of("early", "alone", "sink");

    private static final Set<String> ON = Set.of("early", "alone", "sink",
            "direct", "noInitializer", "own", "base", "parent", "privateMethod",
            "cycle", "earlyBase", "lambda", "marker");

    private record Facts(Set<String> effects, Set<String> methods, Set<String> edges,
                         Set<String> pointsTo) {
    }

    private static Facts solve(String cs, String options) {
        Main.main("-cp", "src/test/resources/pta/clinit", "-m", "DefaultSuperinterfaces",
                "-a", "pta=cs:" + cs + ";implicit-entries:true;only-app:false;"
                        + "handle-invokedynamic:false;reflection-inference:string-constant;"
                        + "reflection-members:true;reflection-members-unify:true;"
                        + "collect-throw-results:false;log-statistics:false;"
                        + "release-solver-state:true;share-points-to-sets:true;"
                        + "call-hubs:true;lambda-shared-edges:true;"
                        + "lambda-skip-repeated-call:true;"
                        + "lambda-shared-receiver-groups:true;"
                        + "lambda-deterministic-order:true;pack-cold-deltas:65536;"
                        + "release-pointer-flow-graph:true;progress-interval:60;" + options);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<String> effects = pta.getCallGraph().reachableMethods()
                .filter(m -> inEffects(m) && !m.isStaticInitializer())
                .map(JMethod::getName)
                .collect(Collectors.toCollection(TreeSet::new));
        Set<String> methods = pta.getCallGraph().reachableMethods()
                .map(JMethod::getSignature)
                .collect(Collectors.toCollection(TreeSet::new));
        Set<String> edges = pta.getCallGraph().edges()
                .map(e -> e.getKind() + " " + e.getCallSite() + " -> " + e.getCallee())
                .collect(Collectors.toCollection(TreeSet::new));
        Set<String> pointsTo = pta.getCSVars().stream()
                .filter(v -> v.getPointsToSet() != null && inEffects(v.getVar().getMethod()))
                .flatMap(v -> v.getPointsToSet().objects().map(o -> v + " -> " + o))
                .collect(Collectors.toCollection(TreeSet::new));
        return new Facts(effects, methods, edges, pointsTo);
    }

    private static boolean inEffects(JMethod method) {
        return method.getDeclaringClass().getName().equals("Effects");
    }

    private static void assertOnlyAdds(String what, Set<String> off, Set<String> on) {
        Set<String> lost = new TreeSet<>(off);
        lost.removeAll(on);
        assertEquals(Set.of(), lost, "lost " + what);
        assertTrue(on.size() > off.size(), "the option adds " + what);
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call"})
    void initializesTheSuperinterfacesTheJvmInitializes(String cs) {
        Facts off = solve(cs, "");
        Facts on = solve(cs, OPTION);
        assertEquals(new TreeSet<>(OFF), off.effects(), "effects without the option");
        assertEquals(new TreeSet<>(ON), on.effects(), "effects with the option");
        assertOnlyAdds("methods", off.methods(), on.methods());
        assertOnlyAdds("call edges", off.edges(), on.edges());
        assertOnlyAdds("points-to facts", off.pointsTo(), on.pointsTo());
    }
}
