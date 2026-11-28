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

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.pts.PointsToSet;

import java.util.ArrayList;
import java.util.List;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code lambda-deterministic-order} of LambdaAnalysis: with it,
 * two solves of one program, between which every object gets other identity
 * hash codes, add the lambda facts in the same order
 * ({@link LambdaOrderRecorder}); with or without it, the solve reaches the
 * same facts. {@code LambdaManyInvocations} has more lambda invocations on
 * one receiver variable and more lambda objects in one method than a hybrid
 * set keeps in insertion order, so without the option its fact order follows
 * the identity hash codes. Without the option the order of the other lambda
 * programs is pinned by {@code LambdaEdgeOrderTest}.
 */
class LambdaDeterministicOrderTest {

    private static final String ON = "lambda-deterministic-order:true;";

    private static final String OFF = "lambda-deterministic-order:false;";

    /**
     * Receives the values of {@link #perturbIdentityHashes}.
     */
    private static volatile int sink;

    /**
     * The facts of one solve as sorted lines: the CS call edges, the
     * reachable CS methods and every CS variable's points-to set.
     */
    private record Facts(List<String> csEdges, List<String> csMethods,
                         List<String> csPointsTo) {
    }

    private static void solve(String main, String cs, String options) {
        Main.main("-cp", "src/test/resources/pta/lambda",
                "-m", main,
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:true;"
                        + "handle-invokedynamic:true;" + options
                        + "plugins:[" + LambdaOrderRecorder.class.getName() + "];");
    }

    private static List<String> order(String main, String cs, String options) {
        solve(main, cs, options);
        return List.copyOf(LambdaOrderRecorder.EVENTS);
    }

    private static Facts facts(String main, String cs, String options) {
        solve(main, cs, options);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        List<String> csEdges = pta.getCSCallGraph().edges()
                .map(e -> e.getKind() + " " + e.getCallSite() + " -> " + e.getCallee())
                .sorted()
                .toList();
        List<String> csMethods = pta.getCSCallGraph().reachableMethods()
                .map(Object::toString)
                .sorted()
                .toList();
        List<String> csPointsTo = pta.getCSVars().stream()
                .map(v -> v + " -> " + pointsToText(v.getPointsToSet()))
                .sorted()
                .toList();
        return new Facts(csEdges, csMethods, csPointsTo);
    }

    private static String pointsToText(@Nullable PointsToSet pts) {
        if (pts == null) {
            return "[]";
        }
        return pts.objects().map(Object::toString)
                .collect(Collectors.toCollection(TreeSet::new)).toString();
    }

    /**
     * Gives the next objects other identity hash codes than in the solve
     * before: draws codes for many objects from this thread's generator.
     *
     * @return a value read from the objects, so they are not optimized away
     */
    private static int perturbIdentityHashes(int seed) {
        List<Object> objects = new ArrayList<>();
        int sum = 0;
        for (int i = 0; i < 10_000 + 997 * seed; ++i) {
            Object o = new Object();
            objects.add(o);
            sum += System.identityHashCode(o);
        }
        return sum + objects.size();
    }

    @ParameterizedTest
    @CsvSource({
            "LambdaManyInvocations, ci", "LambdaManyInvocations, 1-obj",
            "LambdaManyInvocations, 1-call", "LambdaMix, 2-obj",
            "LambdaSharedReceiver, 1-obj", "LambdaSharedTargets, 1-obj",
            "LambdaContexts, 2-obj", "Streams, 1-obj"})
    void deterministicOrderRepeatsTheFactOrder(String main, String cs) {
        List<String> first = order(main, cs, ON);
        sink += perturbIdentityHashes(1);
        List<String> second = order(main, cs, ON);
        sink += perturbIdentityHashes(2);
        List<String> third = order(main, cs, ON);
        assertTrue(first.size() > 0, "the solve records facts");
        assertEquals(first, second, "fact order of the second solve");
        assertEquals(first, third, "fact order of the third solve");
    }

    /**
     * Without the option the fact order of {@code LambdaManyInvocations}
     * follows the identity hash codes: of five solves, not all agree. (The
     * chance that five random bucket orders of 24 invocations agree is
     * negligible.) This shows that the solves of
     * {@link #deterministicOrderRepeatsTheFactOrder} would differ without the
     * insertion order.
     */
    @ParameterizedTest
    @CsvSource({"LambdaManyInvocations, ci", "LambdaManyInvocations, 1-obj"})
    void identityOrderDiffersBetweenSolves(String main, String cs) {
        List<String> first = order(main, cs, OFF);
        boolean differs = false;
        for (int i = 1; i <= 4 && !differs; ++i) {
            sink += perturbIdentityHashes(i);
            differs = !first.equals(order(main, cs, OFF));
        }
        assertTrue(differs, "five solves without the option agree on the fact order");
    }

    @ParameterizedTest
    @CsvSource({
            "LambdaManyInvocations, ci", "LambdaManyInvocations, 1-obj",
            "LambdaManyInvocations, 1-call", "LambdaMix, 2-obj", "LambdaMix, 1-call",
            "LambdaSharedReceiver, 1-obj", "LambdaSharedTargets, 1-obj",
            "LambdaReceiver, 2-obj", "LambdaSelfReceiver, 2-obj", "Streams, 1-obj",
            "LambdaInstanceMethod, 1-call", "LambdaConstructor, 1-call",
            "LambdaStaticMethod, 1-call", "LambdaContexts, 2-obj",
            "LambdaRedundantEdge, 1-call", "Args, 1-obj", "ImpreciseLambdas, 1-obj"})
    void deterministicOrderKeepsTheFacts(String main, String cs) {
        Facts off = facts(main, cs, OFF);
        Facts on = facts(main, cs, ON);
        assertTrue(off.csEdges().size() > 0, "the solve has call edges");
        assertEquals(off.csEdges(), on.csEdges(), "CS call edges");
        assertEquals(off.csMethods(), on.csMethods(), "reachable CS methods");
        assertEquals(off.csPointsTo(), on.csPointsTo(), "CS points-to sets");
        assertNotEquals(0, on.csPointsTo().size(), "the solve has points-to sets");
    }
}
