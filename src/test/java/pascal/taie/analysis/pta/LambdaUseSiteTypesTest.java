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
import org.junit.jupiter.api.Timeout;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;

import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code lambda-use-site-types}: a lambda object runs at an interface
 * call only if its spun class implements the named interface and declares
 * the called method (functional method, bridge, marker interfaces).
 */
public class LambdaUseSiteTypesTest {

    private static final String USE_SITES = "LambdaUseSites";

    private static final List<String> ALWAYS = List.of(
            "supplierRan", "interfaceBridgeRan", "bridgeRan", "markerRan", "chainedGetterRan");

    private static final String JOIN = "plugins:[pascal.taie.analysis.pta.LambdaJoinPlugin];";

    private static CallGraph<Invoke, JMethod> callGraph(String main, String extra) {
        Main.main("-cp", "src/test/resources/pta/lambda", "-m", main,
                "-a", "pta=cs:ci;handle-invokedynamic:true;" + extra);
        PointerAnalysisResult result = World.get().getResult(PointerAnalysis.ID);
        return result.getCallGraph();
    }

    private static Set<String> reachedNames(CallGraph<Invoke, JMethod> callGraph, String main) {
        return callGraph.reachableMethods()
                .filter(m -> m.getDeclaringClass().getName().equals(main))
                .map(JMethod::getName)
                .collect(Collectors.toSet());
    }

    /**
     * @return whether the call {@code viaRef.get()} in {@code chained} of the
     * fixture has an edge to the lambda method that calls {@code body}: the
     * call of a lambda object that the method reference's receiver holds
     */
    private static boolean chainedCallRuns(CallGraph<Invoke, JMethod> callGraph, String body) {
        List<Invoke> viaRefCalls = callGraph.reachableMethods()
                .filter(m -> m.getDeclaringClass().getName().equals(USE_SITES)
                        && m.getName().equals("chained"))
                .flatMap(m -> m.getIR().invokes(false))
                .filter(i -> i.getMethodRef().getName().equals("get")
                        && i.getMethodRef().getDeclaringClass().getName()
                        .equals("java.util.function.Supplier"))
                .toList();
        assertEquals(1, viaRefCalls.size(), "calls viaRef.get() in chained");
        return callGraph.getCalleesOf(viaRefCalls.get(0)).stream()
                .anyMatch(callee -> callee.getName().startsWith("lambda$")
                        && callee.getIR().invokes(false)
                        .anyMatch(i -> i.getMethodRef().getName().equals(body)));
    }

    @Test
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void withoutTheOptionTheMethodNameAloneDecides() {
        CallGraph<Invoke, JMethod> callGraph = callGraph(USE_SITES, JOIN);
        Set<String> reached = reachedNames(callGraph, USE_SITES);
        ALWAYS.forEach(name -> assertTrue(reached.contains(name), name));
        assertTrue(reached.contains("wrongGetterRan"), "wrongGetterRan");
        assertTrue(chainedCallRuns(callGraph, "chainedGetterRan"), "chained getter call");
        // No control for the chained supplier call here: that edge does not exist
        // without the option either, because LambdaAnalysis#mayBeLambdaReceiverType
        // already filters the chained receiver; such an assertion would be red
        // regardless of the option and prove nothing about it.
    }

    /**
     * {@code chainedSupplierRan} itself stays reachable with the option: javac
     * passes the bound receiver of {@code joinG(..)::get} through
     * {@code Objects.requireNonNull}, which the context-insensitive analysis
     * merges with the JDK's calls of it, so the supplier lambda object reaches
     * {@code Supplier.get} calls of the JDK, where it runs type-correctly. The
     * test asks for the call edge the option removes instead.
     */
    @Test
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void withTheOptionALambdaRunsOnlyThroughItsInterfaces() {
        CallGraph<Invoke, JMethod> callGraph = callGraph(USE_SITES,
                JOIN + "lambda-use-site-types:true;");
        Set<String> reached = reachedNames(callGraph, USE_SITES);
        ALWAYS.forEach(name -> assertTrue(reached.contains(name), name));
        assertFalse(reached.contains("wrongGetterRan"), "wrongGetterRan");
        assertTrue(chainedCallRuns(callGraph, "chainedGetterRan"), "chained getter call");
        assertFalse(chainedCallRuns(callGraph, "chainedSupplierRan"), "chained supplier call");
    }

    /**
     * The fixture of {@link LambdaReceiverTest} (method references on lambda
     * objects, a marker interface, a bound and an unbound reference) keeps
     * every body with the option.
     */
    @Test
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void methodReferencesOnLambdaObjectsKeepTheirBodies() {
        Set<String> reached = reachedNames(
                callGraph("LambdaReceiver", "lambda-use-site-types:true;"), "LambdaReceiver");
        List<String> unreached = List.of(
                "boundBody", "unboundBody", "nestedBody", "lambdaOfRefBody",
                "markBody", "markerSamBody",
                "boundArgSink", "boundReturnSink", "unboundArgSink", "unboundReturnSink",
                "staticBody", "holderBody", "ctorBody", "cycleBody",
                "lateBody").stream()
                .filter(name -> !reached.contains(name))
                .toList();
        assertEquals(List.of(), unreached, "unreached bodies");
    }
}
