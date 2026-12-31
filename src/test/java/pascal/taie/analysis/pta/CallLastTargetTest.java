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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.pta.CallBatchingEquivalenceTest.Snapshot;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.frontend.java.classes.DefaultClassLoader;
import pascal.taie.frontend.java.classes.PhantomClassBuilder;
import pascal.taie.frontend.java.classes.PhantomClassSource;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchyImpl;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code perf-call-last-target} changes no result and no order, and a kept target is not used
 * after the class hierarchy changed.
 */
class CallLastTargetTest {

    private static final String VERIFY = "spd.lasttarget.verify";

    /**
     * Drops the hierarchy's answers at every new method, as a class added in the middle of a solve does.
     */
    public static class ChangingHierarchy extends SolverOrderRecorder {

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            super.onNewCSMethod(csMethod);
            ClassHierarchyImpl hierarchy = hierarchy();
            hierarchy.setDefaultClassLoader(hierarchy.getDefaultClassLoader());
        }
    }

    /**
     * Puts a method that is no callee in place of the targets that the calls of a variable just kept.
     */
    public static class WrongTargets extends SolverOrderRecorder {

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            super.onNewPointsToSet(csVar, pts);
            int version = hierarchy().getDispatchVersion();
            JMethod wrong = World.get().getMainMethod();
            for (Invoke call : csVar.getVar().getInvokes()) {
                pts.forEach(obj -> {
                    Type type = obj.getObject().getType();
                    if (call.keptTarget(type, version) != null) {
                        call.keepTarget(type, wrong, version);
                    }
                });
            }
        }
    }

    @AfterEach
    void verifyOff() {
        System.clearProperty(VERIFY);
    }

    /**
     * @param more further options separated by {@code ;}, or empty
     */
    @ParameterizedTest
    @CsvSource(delimiter = '|', value = {
            "blocks | Blocks | ci |", "blocks | Blocks | 1-call |", "blocks | Blocks | 2-obj |",
            "blocks | SharedCallee | 1-obj |",
            // the same call in several contexts: here the kept targets are used
            "basic | RepeatedCall | 1-call |", "basic | RepeatedCall | 2-obj |", "basic | RepeatedCall | ci |",
            "lambda | LambdaMix | 2-obj |", "lambda | LambdaSharedReceiver | 1-call |",
            "basic | Interface | 1-call |", "basic | Dispatch | 2-obj |",
            "getters | Getters | ci | trivial-getters:true",
            "blocks | Blocks | 1-call | share-points-to-sets:true;pack-cold-sets:4;pack-cold-deltas:4",
            "reflection | ReflectiveAction | 1-call | reflection-inference:null;"
                    + "reflection-log:src/test/resources/pta/reflection/ReflectiveAction.log"})
    void keptTargetsChangeNoResultAndNoOrder(String dir, String main, String cs, String more) {
        List<String> off = more == null ? List.of() : Arrays.asList(more.split(";"));
        List<String> on = new ArrayList<>(off);
        on.add("perf-call-last-target:true");
        for (Class<? extends SolverOrderRecorder> plugin
                : List.of(SolverOrderRecorder.class, ChangingHierarchy.class)) {
            Snapshot expected = CallBatchingEquivalenceTest.run(dir, main, cs, "batched", off, plugin);
            assertTrue(expected.events().size() > 0, "the solve records events");
            assertEquals(0, keptAtCalls(), "without the option no call keeps a target");
            for (boolean verify : new boolean[] {false, true}) {
                System.setProperty(VERIFY, Boolean.toString(verify));
                Snapshot found = CallBatchingEquivalenceTest.run(dir, main, cs, "batched", on, plugin);
                if (plugin == SolverOrderRecorder.class) {
                    assertTrue(keptAtCalls() > 0, "with the option calls keep targets");
                }
                assertEquals(expected.events(), found.events(), "solver events in order");
                assertEquals(expected.edges(), found.edges(), "call edges");
                assertEquals(expected.reached(), found.reached(), "reachable methods");
                assertEquals(expected.pointsTo(), found.pointsTo(), "points-to sets");
            }
        }
    }

    /**
     * A kept target answers for its own type and version only, and the hierarchy's version changes with
     * a new loader and with a new class.
     */
    @Test
    void keptTargetEndsWithItsTypeAndVersion() {
        CallBatchingEquivalenceTest.run("basic", "Dispatch", "ci", "batched", List.of());
        ClassHierarchyImpl hierarchy = hierarchy();
        Invoke call = World.get().getMainMethod().getIR().invokes(false)
                .filter(Invoke::isVirtual).findFirst().orElseThrow();
        Type type = World.get().getMainMethod().getDeclaringClass().getType();
        Type other = hierarchy.getJREClass("java.lang.Object").getType();
        int version = hierarchy.getDispatchVersion();
        Object target = new Object();
        assertNull(call.keptTarget(type, version));
        call.keepTarget(type, target, version);
        assertSame(target, call.keptTarget(type, version));
        assertNull(call.keptTarget(other, version), "another type");

        hierarchy.setDefaultClassLoader(hierarchy.getDefaultClassLoader());
        int withLoader = hierarchy.getDispatchVersion();
        assertNotEquals(version, withLoader);
        assertNull(call.keptTarget(type, withLoader), "the hierarchy got a loader");

        PhantomClassSource source = new PhantomClassSource("AddedLater", false);
        JClass added = new DefaultClassLoader(List.of(source)).loadClass("AddedLater");
        added.build(new PhantomClassBuilder(World.get().getTypeSystem(), source));
        hierarchy.addClass(added);
        assertNotEquals(withLoader, hierarchy.getDispatchVersion(), "the hierarchy got a class");
    }

    /**
     * @return the reached calls that hold a target of the hierarchy as it is now
     */
    private static long keptAtCalls() {
        CallGraph<Invoke, JMethod> calls = World.get()
                .<PointerAnalysisResult>getResult(PointerAnalysis.ID).getCallGraph();
        int version = hierarchy().getDispatchVersion();
        List<Type> types = hierarchy().allClasses().<Type>map(JClass::getType).toList();
        return calls.reachableMethods()
                .flatMap(m -> m.getIR().invokes(false))
                .filter(call -> types.stream().anyMatch(type -> call.keptTarget(type, version) != null))
                .count();
    }

    @Test
    void verifyEndsTheSolveAtAWrongTarget() {
        System.setProperty(VERIFY, "true");
        Throwable end = assertThrows(Throwable.class, () -> CallBatchingEquivalenceTest.run(
                "basic", "RepeatedCall", "1-call", "batched", List.of("perf-call-last-target:true"),
                WrongTargets.class));
        while (end.getCause() != null) {
            end = end.getCause();
        }
        assertTrue(String.valueOf(end.getMessage()).startsWith("kept target "), end::toString);
    }

    private static ClassHierarchyImpl hierarchy() {
        return (ClassHierarchyImpl) World.get().getClassHierarchy();
    }
}
