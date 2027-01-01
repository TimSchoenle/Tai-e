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
import org.junit.jupiter.api.Timeout;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.MergedArrayObjs;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflective-array-merge:K} (s120 fx61): an
 * {@code Array.newInstance(Class, int)} site in a context whose component
 * classes exceed K makes one merged array object for the components after
 * the first K, and every use of the arrays it stands for keeps its
 * elements: casts to a component's array type, getClass at a typed copy,
 * {@code Arrays.copyOf(T[], int)}, {@code clone()} and {@code toArray(T[])}.
 * Fixture {@code pta/arraymerge/ArrayMerge}.
 */
class ReflectiveArrayMergeTest {

    private static final String MAIN = "ArrayMerge";

    /** Sink method name to the element class it must receive. */
    private static final Map<String, String> CASES = Map.of(
            "useA", "ArrayMerge$A",
            "useB", "ArrayMerge$B",
            "useG", "ArrayMerge$G",
            "useH", "ArrayMerge$H",
            "useK", "ArrayMerge$K",
            "useL", "ArrayMerge$L");

    /** The array copy option the clone and copyOf cases go through. */
    private static final String COPIES = "copies-per-call-site:true;";

    /** Only the merged array at a site above the threshold. */
    private static final String ALONE = "reflective-array-merge-alone:true;";

    /** The fork's array, cast and element options of the trials (as ToArrayElementsTest). */
    private static final String TRIAL_OPTIONS = "cast-operand-filter:true;"
            + "array-store-incremental-filter:true;array-index-edge-fingerprints:true;"
            + "array-self-stores:true;premise-sort-own-elements:true;"
            + "share-points-to-sets:true;pfg-transfer-union:true;pfg-cycle-collapse:true;worklist-order:lrf;";

    @Test
    void offKeepsOneArrayPerComponent() {
        assertEquals(Set.of("ArrayMerge$A[]", "ArrayMerge$B[]"), countSiteTypes(run(COPIES)));
    }

    @Test
    void componentsWithinTheThresholdKeepTheirOwnArrays() {
        assertEquals(Set.of("ArrayMerge$A[]", "ArrayMerge$B[]"),
                countSiteTypes(run(COPIES + "reflective-array-merge:2;")));
    }

    @Test
    void componentsAboveTheThresholdMakeOneObject() {
        Set<Obj> objs = countSiteObjs(run(COPIES + "reflective-array-merge:0;"));
        assertEquals(1, objs.size(), () -> "objects " + objs);
        assertTrue(MergedArrayObjs.isMerged(objs.iterator().next()), () -> "objects " + objs);
    }

    @Test
    void elementsArriveOff() {
        assertEveryCase(sinks(run(COPIES)));
    }

    @Test
    void elementsArriveThroughMergedArrays() {
        PointerAnalysisResult pta = run(COPIES + "reflective-array-merge:0;");
        assertEveryCase(sinks(pta));
        // a merged object passes no check that no array of a reference component passes
        for (String sink : new String[] {"useString", "useInts"}) {
            JMethod m = Objects.requireNonNull(World.get().getClassHierarchy()
                    .getMethod("<" + MAIN + ": void " + sink + "(java.lang.Object)>"));
            assertEquals(Set.of(), pta.getPointsToSet(m.getIR().getParam(0)), sink);
        }
        // a load from the merged array into a B[] variable gets only arrays
        JMethod useRow = Objects.requireNonNull(World.get().getClassHierarchy()
                .getMethod("<" + MAIN + ": void useRow(java.lang.Object)>"));
        Set<String> rows = pta.getPointsToSet(useRow.getIR().getParam(0)).stream()
                .map(o -> o.getType().getName())
                .collect(Collectors.toSet());
        assertTrue(rows.contains("ArrayMerge$B[]")
                && rows.stream().allMatch(name -> name.endsWith("[]")), () -> "rows " + rows);
    }

    /**
     * getClass at the typed copy of {@code Arrays.copyOfRange(T[], int, int)}
     * on the merged array of make() gives the class of each member's array
     * type, not of its declared {@code Object[]}.
     */
    @Test
    void getClassOfAMergedArrayGivesTheClassesOfItsMembers() {
        PointerAnalysisResult pta = run(COPIES + "reflective-array-merge:0;");
        JMethod copy = Objects.requireNonNull(World.get().getClassHierarchy().getMethod(
                "<java.util.Arrays: java.lang.Object[] copyOfRange(java.lang.Object[],int,int)>"));
        Var cls = copy.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("getClass"))
                .map(Invoke::getResult)
                .filter(Objects::nonNull)
                .findFirst().orElseThrow();
        Set<String> classes = pta.getPointsToSet(cls).stream()
                .map(Obj::getAllocation)
                .filter(ClassLiteral.class::isInstance)
                .map(c -> ((ClassLiteral) c).getTypeValue().getName())
                .collect(Collectors.toSet());
        assertTrue(classes.contains("ArrayMerge$G[]") && !classes.contains("java.lang.Object[]"),
                () -> "classes " + classes);
    }

    @Test
    void aThresholdOfOneKeepsTheFirstComponentSeparate() {
        Set<Obj> objs = countSiteObjs(run(COPIES + "reflective-array-merge:1;"));
        assertEquals(2, objs.size(), () -> "objects " + objs);
        long merged = objs.stream().filter(MergedArrayObjs::isMerged).count();
        assertEquals(1, merged, () -> "objects " + objs);
    }

    @Test
    @Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void elementsArriveThroughMergedArraysUnderTheTrialOptions() {
        assertEveryCase(sinks(run(COPIES + TRIAL_OPTIONS + "reflective-array-merge:0;")));
    }

    /**
     * The result names every array type of a merged object, also the one that
     * keeps its own array, and nothing when no object is merged.
     */
    @Test
    void theResultNamesTheMembersOfTheMergedArrays() {
        for (int threshold : new int[] {0, 1}) {
            PointerAnalysisResult pta = run(COPIES + "reflective-array-merge:" + threshold + ";");
            Obj merged = countSiteObjs(pta).stream().filter(MergedArrayObjs::isMerged)
                    .findFirst().orElseThrow();
            Map<Obj, Set<ArrayType>> members = pta.getResult(MergedArrayMembers.KEY);
            assertEquals(Set.of("ArrayMerge$A[]", "ArrayMerge$B[]"),
                    members.get(merged).stream().map(ArrayType::getName).collect(Collectors.toSet()));
            assertEquals(pta.getObjects().stream().filter(MergedArrayObjs::isMerged)
                    .collect(Collectors.toSet()), members.keySet());
        }
        assertEquals(Map.of(), run(COPIES + "reflective-array-merge:100000;")
                .getResult(MergedArrayMembers.KEY));
        assertFalse(run(COPIES).hasResult(MergedArrayMembers.KEY));
    }

    /**
     * Option {@code reflective-array-merge-alone}: a site above the
     * threshold makes its merged array and no other, which still brings
     * every element and names every class.
     */
    @Test
    void aSiteAboveTheThresholdMakesOnlyItsMergedArray() {
        PointerAnalysisResult beside = run(COPIES + "reflective-array-merge:1;");
        Map<String, Set<String>> before = sinks(beside);
        Set<String> members = membersOf(beside, "countSite");
        Set<String> ofMake = membersOf(beside, "make"); // asked before the next run makes a new world
        PointerAnalysisResult pta = run(COPIES + ALONE + "reflective-array-merge:1;");
        Set<Obj> objs = siteObjs(pta, "countSite");
        assertEquals(1, objs.size(), () -> "objects " + objs);
        assertTrue(MergedArrayObjs.isMerged(objs.iterator().next()), () -> "objects " + objs);
        assertEquals(before, sinks(pta));
        assertEquals(Set.of("ArrayMerge$A[]", "ArrayMerge$B[]"), members);
        assertEquals(members, membersOf(pta, "countSite"));
        assertEquals(ofMake, membersOf(pta, "make"));
    }

    /**
     * A site at the threshold keeps every array of its own.
     */
    @Test
    void aSiteWithinTheThresholdIsNotChanged() {
        assertEquals(Set.of("ArrayMerge$A[]", "ArrayMerge$B[]"),
                countSiteTypes(run(COPIES + ALONE + "reflective-array-merge:2;")));
    }

    /**
     * An array made before the site was above the threshold stays, and its
     * class is a member all the same.
     */
    @Test
    void aSiteThatExceedsTheThresholdLateKeepsTheArrayItMade() {
        PointerAnalysisResult pta = run(COPIES + ALONE + "reflective-array-merge:1;");
        Set<Obj> objs = siteObjs(pta, "lateSite");
        assertEquals(1, objs.stream().filter(MergedArrayObjs::isMerged).count(), () -> "objects " + objs);
        assertEquals(Set.of("ArrayMerge$S[]"), objs.stream()
                .filter(o -> !MergedArrayObjs.isMerged(o))
                .map(o -> o.getType().getName()).collect(Collectors.toSet()));
        assertEquals(Set.of("ArrayMerge$S[]", "ArrayMerge$B[]"), membersOf(pta, "lateSite"));
    }

    private static Set<String> membersOf(PointerAnalysisResult pta, String site) {
        Obj merged = siteObjs(pta, site).stream().filter(MergedArrayObjs::isMerged)
                .findFirst().orElseThrow();
        Map<Obj, Set<ArrayType>> members = pta.getResult(MergedArrayMembers.KEY);
        return members.get(merged).stream()
                .map(ArrayType::getName).collect(Collectors.toSet());
    }

    @Test
    void aThresholdBelowOffIsRefused() {
        ConfigException e = assertThrows(ConfigException.class,
                () -> ReflectiveArrayMerge.checkedThreshold(-2));
        assertEquals("reflective-array-merge must be -1 or at least 0, given -2", e.getMessage());
        assertEquals(-1, ReflectiveArrayMerge.checkedThreshold(-1));
        assertEquals(0, ReflectiveArrayMerge.checkedThreshold(0));
    }

    private static Set<Obj> countSiteObjs(PointerAnalysisResult pta) {
        return siteObjs(pta, "countSite");
    }

    private static Set<Obj> siteObjs(PointerAnalysisResult pta, String name) {
        JMethod site = Objects.requireNonNull(World.get().getClassHierarchy()
                .getMethod("<" + MAIN + ": java.lang.Object " + name + "(java.lang.Class)>"));
        Var result = site.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("newInstance"))
                .map(Invoke::getResult)
                .filter(Objects::nonNull)
                .findFirst().orElseThrow();
        return Sets.newSet(pta.getPointsToSet(result));
    }

    private static Set<String> countSiteTypes(PointerAnalysisResult pta) {
        return countSiteObjs(pta).stream()
                .map(o -> o.getType().getName())
                .collect(Collectors.toSet());
    }

    private static void assertEveryCase(Map<String, Set<String>> sinks) {
        Set<String> missing = CASES.entrySet().stream()
                .filter(c -> !sinks.get(c.getKey()).contains(c.getValue()))
                .map(Map.Entry::getKey)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        assertTrue(missing.isEmpty(), () -> "missing " + missing + " in " + sinks);
    }

    private static PointerAnalysisResult run(String options) {
        Main.main("-cp", "src/test/resources/pta/arraymerge", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:false;"
                        + options);
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return per sink method of the fixture, the classes of the objects its
     * parameter points to
     */
    private static Map<String, Set<String>> sinks(PointerAnalysisResult pta) {
        Map<String, Set<String>> sinks = Maps.newOrderedMap();
        for (String name : CASES.keySet()) {
            JMethod m = Objects.requireNonNull(World.get().getClassHierarchy()
                    .getMethod("<" + MAIN + ": void " + name + "(java.lang.Object)>"));
            sinks.put(name, pta.getPointsToSet(m.getIR().getParam(0)).stream()
                    .map(o -> o.getType().getName())
                    .collect(Collectors.toCollection(Sets::newOrderedSet)));
        }
        return sinks;
    }
}
