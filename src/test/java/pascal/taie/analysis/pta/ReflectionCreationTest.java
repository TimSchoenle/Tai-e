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
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.pta.plugin.util.Decisions;

import java.util.Arrays;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The options that rule out targets of reflective constructor calls by the
 * code: each removes exactly the expected call edges of the fixture and none
 * that a run of it takes ({@code REAL} is the output of its main method).
 */
public class ReflectionCreationTest {

    private static final Set<String> REAL = Set.of(
                    "assigned BoxNot(String,Object)",
                    "boxed Box(Boolean,Object)",
                    "boxed BoxPrim(boolean,Object)",
                    "boxedNot Box(Boolean,Object)",
                    "boxedNot BoxNot(String,Object)",
                    "copied BoxNot(String,Object)",
                    "empty NoArg()",
                    "emptyArity NoArg()",
                    "exact NoArg(String)",
                    "exact OneOther(String)",
                    "exactNull One(Pointer)",
                    "half1 One(Pointer)",
                    "half1 OneOther(String)",
                    "handled BoxNot(String,Object)",
                    "handled OneOther(String)",
                    "hidden BoxNot(String,Object)",
                    "hidden OneOther(String)",
                    "late BoxNot(String,Object)",
                    "late OneOther(String)",
                    "lateMaker Late(Two,String)",
                    "make BoxNot(String,Object)",
                    "make OneOther(String)",
                    "narrow One(Pointer)",
                    "narrow OneOther(String)",
                    "negated1 NoArg(String)",
                    "negated1 OneOther(String)",
                    "notFinal NoArg(String)",
                    "notFinal OneOther(String)",
                    "other1 OneOther(String)",
                    "otherStore OneOther(String)",
                    "passed BoxNot(String,Object)",
                    "reflected BoxNot(String,Object)",
                    "reflected OneOther(String)",
                    "skipped1 One(Pointer)",
                    "skipped1 OneOther(String)",
                    "stale1 One(Pointer)",
                    "stale1 OneOther(String)",
                    "staleOne1 One(Pointer)",
                    "staleOne1 OneOther(String)",
                    "stored1 One(Pointer)",
                    "stored1 OneOther(String)",
                    "tested1 One(Pointer)",
                    "twoDefs NoArg(String)",
                    "twoDefs OneOther(String)",
                    "twoReturns1 One(Pointer)",
                    "twoReturns1 OneOther(String)",
                    "wide BoxNot(String,Object)",
                    "wide One(Pointer)",
                    "wide OneOther(String)");

    /**
     * The calls that only a caller without a call edge makes.
     */
    private static final Set<String> HIDDEN = Set.of("hidden BoxNot(String,Object)");

    private static Set<String> edges(String... opts) {
        String[] all = Arrays.copyOf(opts, opts.length + 1);
        all[opts.length] = "reflection-members:true";
        Tests.testPTA(false, "reflsound", "CreationSites", all);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        return pta.getCallGraph().edges()
                .filter(e -> e.getCallee().isConstructor()
                        && e.getCallee().getDeclaringClass().getName().startsWith("CreationSites$")
                        && !e.getCallSite().getContainer().isConstructor())
                .map(e -> e.getCallSite().getContainer().getName() + " "
                        + simple(e.getCallee().getDeclaringClass().getName())
                        + e.getCallee().getParamTypes().stream().map(t -> simple(t.getName()))
                        .collect(Collectors.joining(",", "(", ")")))
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static String simple(String name) {
        return name.substring(Math.max(name.lastIndexOf('.'), name.lastIndexOf('$')) + 1);
    }

    private static Set<String> removedBy(String... opts) {
        Set<String> removed = edges();
        Set<String> left = edges(opts);
        assertTrue(removed.containsAll(left), "added edges");
        removed.removeAll(left);
        return removed;
    }

    private static void assertRemoved(Set<String> expected, String... opts) {
        Set<String> removed = removedBy(opts);
        assertEquals(new TreeSet<>(expected), removed);
        removed.retainAll(REAL);
        assertEquals(Set.of(), removed);
    }

    @Test
    void withAllOptionsOffEveryConstructorThatRunsIsACallEdge() {
        Set<String> missing = new TreeSet<>(REAL);
        missing.removeAll(edges());
        assertEquals(Set.of(), missing);
    }

    @Test
    void offIsTheDefault() {
        assertEquals(edges(), edges("reflection-box-arguments:false",
                "reflection-exact-params:false", "reflection-tested-constructors:false",
                "reflection-empty-arrays:false", "reflection-caller-arguments:false"));
    }

    @Test
    void aBoxedPrimitiveIsNeverNull() {
        assertRemoved(Set.of(
                    "boxed BoxNot(String,Object)"), "reflection-box-arguments:true");
    }

    @Test
    void aLookupReturnsTheParameterTypesAskedFor() {
        assertRemoved(Set.of(
                    "exactNull NoArg(String)",
                    "exactNull OneOther(String)"), "reflection-exact-params:true");
    }

    @Test
    void theResultNamesEachMemberALookupWasRefused() {
        edges("reflection-exact-params:true");
        Set<Decisions.Decision> decisions = World.get().<PointerAnalysisResult>getResult(PointerAnalysis.ID)
                .getResult(Decisions.KEY);
        Set<String> refused = decisions.stream().filter(one -> one.kind().equals("lookup-refused"))
                .filter(one -> one.place().getContainer().getName().equals("exactNull"))
                .map(Decisions.Decision::answer).collect(Collectors.toCollection(TreeSet::new));
        assertTrue(refused.stream().anyMatch(member -> member.contains("NoArg")
                && member.contains("java.lang.String")), refused.toString());
        assertTrue(refused.stream().anyMatch(member -> member.contains("OneOther")
                && member.contains("java.lang.String")), refused.toString());
    }

    @Test
    void aMethodReturnsTheConstructorsItHasTested() {
        assertRemoved(Set.of(
                    "tested1 NoArg(String)",
                    "tested1 OneOther(String)"), "reflection-tested-constructors:true");
    }

    @Test
    void aConstantEmptyArrayPassesNoArgument() {
        assertRemoved(Set.of(
                    "empty Box(Boolean,Object)",
                    "empty BoxNot(String,Object)",
                    "empty BoxPrim(boolean,Object)",
                    "empty NoArg(String)",
                    "empty One(Pointer)",
                    "empty OneOther(String)",
                    "emptyArity Box(Boolean,Object)",
                    "emptyArity BoxNot(String,Object)",
                    "emptyArity BoxPrim(boolean,Object)",
                    "emptyArity NoArg(String)",
                    "emptyArity One(Pointer)",
                    "emptyArity OneOther(String)"), "reflection-empty-arrays:true");
    }

    @Test
    void theOptionsTogetherRemoveNoConstructorThatRuns() {
        Set<String> removed = removedBy("reflection-box-arguments:true",
                "reflection-exact-params:true", "reflection-tested-constructors:true",
                "reflection-empty-arrays:true");
        removed.retainAll(REAL);
        assertEquals(Set.of(), removed);
    }

    /**
     * The premise of the option is that a call without a call edge does not
     * happen; the edge it alone takes is the only one lost.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:ci", "cs:ci;call-hubs:true", "cs:1-obj", "cs:1-obj;call-hubs:true"})
    void aCalleeGetsTheArgumentCountsOfItsCallers(String opts) {
        String[] on = (opts + ";reflection-caller-arguments:true").split(";");
        Set<String> removed = edges(opts.split(";"));
        Set<String> left = edges(on);
        assertTrue(removed.containsAll(left), "added edges");
        removed.removeAll(left);
        assertEquals(new TreeSet<>(Set.of(
                    "hidden Box(Boolean,Object)",
                    "hidden BoxNot(String,Object)",
                    "hidden BoxPrim(boolean,Object)",
                    "hidden NoArg()",
                    "late NoArg()",
                    "narrow Box(Boolean,Object)",
                    "narrow BoxNot(String,Object)",
                    "narrow BoxPrim(boolean,Object)",
                    "narrow NoArg()",
                    "wide NoArg()")), removed);
        removed.retainAll(REAL);
        assertEquals(HIDDEN, removed);
    }

    @Test
    void callerArgumentsAreRefusedWithLazyMembers() {
        RuntimeException e = assertThrows(RuntimeException.class,
                () -> edges("reflection-caller-arguments:true", "reflection-members-lazy:0"));
        Throwable t = e;
        while (t.getCause() != null) {
            t = t.getCause();
        }
        assertTrue(String.valueOf(t.getMessage()).contains("reflection-caller-arguments"),
                String.valueOf(t));
    }
}
