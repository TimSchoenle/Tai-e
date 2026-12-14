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

package pascal.taie.analysis.pta.plugin.natives;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * s119 fx48: the elements of a list or an array arrive in the typed array
 * that {@code toArray(T[])} (both branches), {@code toArray(IntFunction)},
 * {@code Arrays.copyOf(U[], int, Class)} and
 * {@code Arrays.copyOfRange(U[], int, int, Class)} return, with the JDK
 * analysed. Fixture {@code pta/toarray/ToArrayFlow}; each sink parameter
 * must hold the element class of its case. Run under {@code cs:ci} alone and
 * with the array and cast options of the trials. Cases P and Q (s120 fx50)
 * make arrays whose component is an array; fixture {@code ArrayGetClass}
 * pins which {@code getClass} calls on arrays are answered.
 */
class ToArrayElementsTest {

    private static final String MAIN = "ToArrayFlow";

    /** Sink method name to the element class it must receive. */
    private static final Map<String, String> CASES = Map.of(
            "useA", "ToArrayFlow$A",
            "useB", "ToArrayFlow$B",
            "useC", "ToArrayFlow$C",
            "useD", "ToArrayFlow$D",
            "useE", "ToArrayFlow$E",
            "useF", "ToArrayFlow$F",
            "useP", "ToArrayFlow$P[]",
            "useQ", "ToArrayFlow$Q[]");

    /** The fork's array, cast and element options of the trials (trial44 X). */
    private static final String TRIAL_OPTIONS = "cast-operand-filter:true;"
            + "array-store-incremental-filter:true;array-index-edge-fingerprints:true;"
            + "array-self-stores:true;premise-sort-own-elements:true;"
            + "share-points-to-sets:true;pfg-transfer-union:true;pfg-cycle-collapse:true;worklist-order:lrf;";

    /** Fixture of the other JDK copy routines (added with the second fix version). */
    private static final String SIBLINGS = "ToArraySiblings";

    /** Sink method name of ToArraySiblings to the element class it must receive. */
    private static final Map<String, String> SIBLING_CASES = Map.of(
            "useG", "ToArraySiblings$G",
            "useH", "ToArraySiblings$H",
            "useI", "ToArraySiblings$I",
            "useJ", "ToArraySiblings$J",
            "useK", "ToArraySiblings$K",
            "useL", "ToArraySiblings$L",
            "useM", "ToArraySiblings$M",
            "useN", "ToArraySiblings$N",
            "useO", "ToArraySiblings$O",
            "useP", "ToArraySiblings$P");

    /** Fixture of getClass on arrays (s120 fx50). */
    private static final String GET_CLASS = "ArrayGetClass";

    @Test
    void elementsArriveUnderCi() {
        assertEveryCase(CASES, sinks(MAIN, CASES, run(MAIN, "")));
    }

    @Test
    void elementsArriveUnderTheTrialOptions() {
        assertEveryCase(CASES, sinks(MAIN, CASES, run(MAIN, TRIAL_OPTIONS)));
    }

    @Test
    @Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void elementsOfTheOtherCopyRoutinesArrive() {
        assertEveryCase(SIBLING_CASES, sinks(SIBLINGS, SIBLING_CASES, run(SIBLINGS, "")));
    }

    /**
     * An application {@code getClass} on an array whose class object goes
     * anywhere but a typed copy ({@code useClass(s.getClass())}) gets no
     * class object of the array type, as in the base. s120 fx51: answering
     * every application getClass on an array made ever deeper array types
     * (the medium solve never converged); only typed copies are answered,
     * as in library code.
     */
    @Test
    void applicationGetClassOutsideATypedCopyStaysUnanswered() {
        PointerAnalysisResult pta = run(GET_CLASS, "");
        Set<String> classes = pta.getPointsToSet(param(GET_CLASS, "useClass")).stream()
                .map(Obj::getAllocation)
                .filter(ClassLiteral.class::isInstance)
                .map(c -> ((ClassLiteral) c).getTypeValue().getName())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        assertFalse(classes.contains("ArrayGetClass$S[]"), () -> "class objects " + classes);
    }

    @Test
    void applicationTypedCopyGetClassIsAnswered() {
        PointerAnalysisResult pta = run(GET_CLASS, "");
        Set<String> copies = pta.getPointsToSet(param(GET_CLASS, "useCopy")).stream()
                .map(o -> o.getType().getName())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        assertTrue(copies.contains("ArrayGetClass$T[]"), () -> "copies " + copies);
    }

    /**
     * s120 fx52: a typed copy whose class passes through locals
     * ({@code c = a.getClass(); d = c; copyOf(a, n, d)}) is answered. The
     * frontend folds these moves away (the IR passes the getClass result
     * itself), so this pins that fold as much as the rule.
     */
    @Test
    void applicationTypedCopyThroughALocalIsAnswered() {
        PointerAnalysisResult pta = run(GET_CLASS, "");
        Map<String, Set<String>> copies = Maps.newOrderedMap();
        for (String sink : new String[] {"useCopyLocal", "useCopyChain"}) {
            copies.put(sink, sinkTypes(pta, sink));
        }
        assertTrue(copies.get("useCopyLocal").contains("ArrayGetClass$V[]")
                && copies.get("useCopyChain").contains("ArrayGetClass$X[]"),
                () -> "copies " + copies);
    }

    /**
     * s120 fx52: a move the IR keeps as a {@code Copy} (out of a local with
     * two getClass definitions: {@code c = a.getClass(); loop { d = c;
     * r = copyOf(r, n, d); c = r.getClass(); }}) whose target has no other
     * definition is followed; the site is answered.
     */
    @Test
    void applicationTypedCopyThroughAKeptCopyIsAnswered() {
        Set<String> copies = sinkTypes(run(GET_CLASS, ""), "useCopyLoop");
        assertTrue(copies.contains("ArrayGetClass$Y[]"), () -> "copies " + copies);
    }

    /**
     * s120 fx52: a {@code Copy} whose target merges the class with another
     * definition ({@code d = c} or {@code d = Object[].class}) is not
     * followed; the site stays unanswered, as in the base.
     */
    @Test
    void applicationTypedCopyThroughAMergeStaysUnanswered() {
        Set<String> copies = sinkTypes(run(GET_CLASS, ""), "useCopyMerge");
        assertFalse(copies.contains("ArrayGetClass$Z[]"), () -> "copies " + copies);
    }

    private static Set<String> sinkTypes(PointerAnalysisResult pta, String sink) {
        return pta.getPointsToSet(param(GET_CLASS, sink)).stream()
                .map(o -> o.getType().getName())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    /**
     * s120 fx52: a class local that also goes elsewhere
     * ({@code useClassW(c)}) leaves the site unanswered, as in the base.
     */
    @Test
    void applicationClassLocalWithAnotherUseStaysUnanswered() {
        PointerAnalysisResult pta = run(GET_CLASS, "");
        Set<String> classes = pta.getPointsToSet(param(GET_CLASS, "useClassW")).stream()
                .map(Obj::getAllocation)
                .filter(ClassLiteral.class::isInstance)
                .map(c -> ((ClassLiteral) c).getTypeValue().getName())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        assertFalse(classes.contains("ArrayGetClass$W[]"), () -> "class objects " + classes);
    }

    @Test
    void libraryGetClassReachingOnlyGetNameStaysUnanswered() {
        PointerAnalysisResult pta = run(GET_CLASS, "");
        JMethod objectToString = Objects.requireNonNull(World.get().getClassHierarchy()
                .getMethod("<java.lang.Object: java.lang.String toString()>"));
        Set<String> receivers = pta.getPointsToSet(objectToString.getIR().getThis()).stream()
                .map(o -> o.getType().getName())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        assertTrue(receivers.contains("ArrayGetClass$U[]"), () -> "receivers " + receivers);
        Var cls = objectToString.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("getClass"))
                .map(Invoke::getResult)
                .filter(Objects::nonNull)
                .findFirst().orElseThrow();
        assertEquals(Set.of(), pta.getPointsToSet(cls));
    }

    private static Var param(String main, String name) {
        JMethod m = Objects.requireNonNull(World.get().getClassHierarchy()
                .getMethod("<" + main + ": void " + name + "(java.lang.Object)>"));
        return m.getIR().getParam(0);
    }

    private static void assertEveryCase(Map<String, String> cases, Map<String, Set<String>> sinks) {
        Set<String> missing = cases.entrySet().stream()
                .filter(c -> !sinks.get(c.getKey()).contains(c.getValue()))
                .map(Map.Entry::getKey)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        assertTrue(missing.isEmpty(), () -> "missing " + missing + " in " + sinks);
    }

    private static PointerAnalysisResult run(String main, String options) {
        Main.main("-cp", "src/test/resources/pta/toarray", "-m", main,
                "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:false;"
                        + options);
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return per sink method of the fixture, the classes of the objects its
     * parameter points to
     */
    private static Map<String, Set<String>> sinks(String main, Map<String, String> cases,
                                                  PointerAnalysisResult pta) {
        Map<String, Set<String>> sinks = Maps.newOrderedMap();
        for (String name : cases.keySet()) {
            JMethod m = Objects.requireNonNull(World.get().getClassHierarchy()
                    .getMethod("<" + main + ": void " + name + "(java.lang.Object)>"));
            sinks.put(name, pta.getPointsToSet(m.getIR().getParam(0)).stream()
                    .map(o -> o.getType().getName())
                    .collect(Collectors.toCollection(Sets::newOrderedSet)));
        }
        return sinks;
    }
}
