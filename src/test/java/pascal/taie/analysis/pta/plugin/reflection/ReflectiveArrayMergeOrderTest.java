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
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.MergedArrayObjs;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The result of option {@code reflective-array-merge:K} under several orders
 * of the work list (s120 od1). Fixture {@code pta/arraymerge/ArrayMergeOrder}.
 */
class ReflectiveArrayMergeOrderTest {

    private static final String MAIN = "ArrayMergeOrder";

    private static final String[] ORDERS = {"fifo", "topo", "lrf"};

    /**
     * Without the option every order gives the same arrays and methods.
     */
    @Test
    void offIsOrderIndependent() {
        assertOneValue(observe("reflective-array-merge:-1;", true));
    }

    /**
     * Which component classes keep their own array depends on the order; how
     * many do, and whether a site has a merged array, must not.
     */
    @Test
    void numberOfArraysIsOrderIndependent() {
        Map<String, String> byOrder = observe("reflective-array-merge:2;", true);
        byOrder.replaceAll((order, arrays) -> arrays.replaceAll("\\$[B-E]\\[]", ""));
        assertOneValue(byOrder);
    }

    /**
     * The reached methods must not depend on the order, and no method of the
     * run without the option may be missing. X.hashCode is the sign that
     * getClass on the merged array answers for the B[] array: the merged array
     * stands for a typed copy that takes the X (no real run reaches it, see
     * the fixture).
     */
    @Test
    void reachedMethodsAreOrderIndependent() {
        assertOneValue(observe("reflective-array-merge:2;", false));
        for (String order : ORDERS) {
            Set<String> off = reached(run("reflective-array-merge:-1;worklist-order:" + order + ";"));
            Set<String> merged = reached(run("reflective-array-merge:2;worklist-order:" + order + ";"));
            assertTrue(merged.containsAll(off), () -> order + " " + off + " " + merged);
            assertTrue(merged.contains("<ArrayMergeOrder$X: int hashCode()>"), () -> order + " " + merged);
        }
    }

    private static void assertOneValue(Map<String, String> byOrder) {
        assertEquals(1, Set.copyOf(byOrder.values()).size(), byOrder::toString);
    }

    private static Map<String, String> observe(String option, boolean arrays) {
        Map<String, String> byOrder = Maps.newOrderedMap();
        for (String order : ORDERS) {
            PointerAnalysisResult pta = run(option + "worklist-order:" + order + ";");
            byOrder.put(order, arrays
                    ? "make " + arraysOf(pta, "java.lang.Object make(java.lang.Class)")
                    + " copy " + arraysOf(pta, "java.lang.Object[] copy(java.lang.Object[])")
                    : reached(pta).toString());
        }
        return byOrder;
    }

    private static Set<String> arraysOf(PointerAnalysisResult pta, String subsignature) {
        JMethod site = Objects.requireNonNull(World.get().getClassHierarchy()
                .getMethod("<" + MAIN + ": " + subsignature + ">"));
        Var result = site.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("newInstance"))
                .map(Invoke::getResult)
                .filter(Objects::nonNull)
                .findFirst().orElseThrow();
        return pta.getPointsToSet(result).stream()
                .map(o -> MergedArrayObjs.isMerged(o) ? "<merged>" : o.getType().getName())
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static Set<String> reached(PointerAnalysisResult pta) {
        return pta.getCallGraph().reachableMethods()
                .map(JMethod::getSignature)
                .filter(s -> s.startsWith("<" + MAIN))
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static PointerAnalysisResult run(String options) {
        Main.main("-cp", "src/test/resources/pta/arraymerge", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:false;"
                        + options);
        return World.get().getResult(PointerAnalysis.ID);
    }
}
