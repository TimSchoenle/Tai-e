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

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * What the rules tell of their refusals ({@link LeftOut}), and which option
 * holds the held targets of a call ({@link HeldTargets#decisions}).
 */
class LeftOutTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    @Test
    void aThingCountsOncePerRuleAndPlace() {
        Tests.testPTA(false, "reflsound", "ArgsArity");
        List<Invoke> calls = World.get().getClassHierarchy().applicationClasses()
                .flatMap(c -> c.getDeclaredMethods().stream()).filter(m -> !m.isAbstract())
                .flatMap(m -> m.getIR().invokes(false)).limit(2).toList();
        JMethod method = calls.get(0).getContainer();
        LeftOut leftOut = new LeftOut();
        assertEquals(List.of(), leftOut.rows());
        for (String thing : new String[]{"d", "c", "b", "d", "a", "c"}) {
            leftOut.add("one", calls.get(0), thing);
            leftOut.add("two", method, 1, thing);
        }
        leftOut.add("one", calls.get(1), "z");
        leftOut.add("three", calls.get(1), "z");
        leftOut.forget("three", calls.get(1));
        leftOut.add("three", calls.get(1), "y");
        assertEquals(List.of(
                new LeftOut.Row("one", method, calls.get(0), LeftOut.THIS, 4, List.of("a", "b", "c", "d")),
                new LeftOut.Row("two", method, null, 1, 4, List.of("a", "b", "c", "d")),
                new LeftOut.Row("one", calls.get(1).getContainer(), calls.get(1), LeftOut.THIS, 1, List.of("z")),
                new LeftOut.Row("three", calls.get(1).getContainer(), calls.get(1), LeftOut.THIS, 1, List.of("y"))), leftOut.rows());
    }

    /**
     * A place that lost more than a row can name has the first names only.
     */
    @Test
    void aRowOfVeryManyThingsIsCut() {
        Tests.testPTA(false, "reflsound", "ArgsArity");
        JMethod method = World.get().getMainMethod();
        LeftOut leftOut = new LeftOut();
        for (int i = 1000; i < 2001; i++) {
            leftOut.add("all", method, i < 2000 ? 0 : 1, "x" + i);
            leftOut.add("cut", method, 0, "x" + i);
        }
        LeftOut.Row all = leftOut.rows().get(0);
        assertEquals(1000, all.number());
        assertEquals(1000, all.names().size());
        LeftOut.Row cut = leftOut.rows().get(1);
        assertEquals("cut", cut.rule());
        assertEquals(1001, cut.number());
        assertEquals(List.of("x1000", "x1001", "x1002"), cut.names());
    }

    /**
     * Option {@code reflection-trampoline-invocable} refuses at one call.
     */
    @Test
    void aCallTellsTheMethodsAnOptionRefuses() {
        PointerAnalysisResult pta = run("TrampolineDeclared", MethodUtilRelay.UTIL, TrampolineInvocable.OPTION);
        String reason = TrampolineInvocable.standDownReason(World.get().getClassHierarchy(), true,
                TrampolineUnnamed.PINS, new ArrayList<>());
        assumeTrue(reason == null, "the rule stands down: " + reason);
        List<LeftOut.Row> rows = rows(pta, TrampolineInvocable.OPTION);
        assertEquals(1, rows.size(), rows::toString);
        LeftOut.Row row = rows.get(0);
        assertEquals(TrampolineUnnamed.TRAMPOLINE,
                row.method().getDeclaringClass().getName());
        assertInstanceOf(Invoke.class, row.stmt());
        assertEquals(row.number(), row.names().size());
        assertTrue(row.number() > 3, row::toString);
        assertTrue(row.names().containsAll(List.of(
                "<java.lang.invoke.MethodHandles: java.lang.invoke.MethodHandles$Lookup lookup()>",
                "<java.lang.reflect.Method: java.lang.String getName()>")), row::toString);
    }

    /**
     * Option {@code reflection-mbean-interface-methods} keeps members from
     * two parameters.
     */
    @Test
    void aParameterTellsTheMembersKeptFromIt() {
        PointerAnalysisResult pta = run("MBeanIfaceMethods",
                MBeanInterfaceMethods.STANDARD + "," + MBeanInterfaceMethods.CONVERTING, MBeanInterfaceMethods.OPTION);
        String reason = MBeanInterfaceMethods.standDownReason(World.get().getClassHierarchy(), true,
                MBeanInterfaceMethods.PINS);
        assumeTrue(reason == null, "the rule stands down: " + reason);
        List<LeftOut.Row> rows = rows(pta, MBeanInterfaceMethods.OPTION);
        assertEquals(2, rows.size(), rows::toString);
        for (LeftOut.Row row : rows) {
            assertNull(row.stmt());
            assertEquals(0, row.param());
            assertTrue(row.number() >= 3, row::toString);
            assertTrue(row.names().contains("<MBeanIfaceMethods$Api: void hidden()>"), row::toString);
        }
    }

    /**
     * The elements of an array of one length do not reach the callees with
     * another number of parameters.
     */
    @Test
    void aCallTellsTheArraysThatDoNotReachItsCallees() {
        Tests.testPTA(false, "reflsound", "ArgsArity", "reflection-inference:string-constant",
                "reflection-members:true", "reflection-args-arity:true");
        List<LeftOut.Row> rows = rows(World.get().getResult(PointerAnalysis.ID), "reflection-args-arity");
        assertFalse(rows.isEmpty());
        assertTrue(rows.stream().anyMatch(row -> row.names().contains(
                "arrays of length 1 for callees with 2 parameters")), rows::toString);
    }

    @Test
    void aCallWithHeldTargetsTellsTheOptionThatHoldsThem() {
        Tests.testPTA(false, "reflsound", "RelayJopt", "reflection-inference:string-constant",
                "reflection-members:true", "reflection-relay-targets:true");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<Decisions.Decision> decisions = pta.getResult(Decisions.KEY);
        List<Decisions.Decision> by = decisions.stream().filter(one -> one.kind().equals("held-by")).toList();
        assertEquals(1, by.size(), by::toString);
        assertEquals("reflection-relay-targets", by.get(0).answer());
        assertTrue(decisions.stream().filter(one -> one.kind().equals("held-target"))
                .allMatch(one -> one.place() == by.get(0).place()));
        assertTrue(decisions.stream().anyMatch(one -> one.kind().equals("held-target")));
    }

    private static List<LeftOut.Row> rows(PointerAnalysisResult pta, String rule) {
        LeftOut leftOut = pta.getResult(LeftOut.KEY);
        return leftOut.rows().stream().filter(row -> row.rule().equals(rule)).toList();
    }

    private static PointerAnalysisResult run(String main, String classes, String option) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all", "reflection-inference:string-constant",
                "reflection-members:true", "reflection-members-unify:true",
                "reflection-box-arguments:true", option + ":true");
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", main,
                "--input-classes", classes, "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }
}
