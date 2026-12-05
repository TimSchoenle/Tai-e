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

package pascal.taie.analysis.pta.core.cs.element;

import org.junit.jupiter.api.Test;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.solver.Identity;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.language.type.Type;

import java.lang.reflect.Field;
import java.lang.reflect.Modifier;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.function.Predicate;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The filters of an {@link AbstractPointer}, kept without a field of their
 * own, against {@link OldAbstractPointer}, which has the field.
 */
class PointerFiltersTest {

    private static final int INDEX = 100_000;

    private static final class NewPointer extends AbstractPointer {
        NewPointer(int index) {
            super(index);
        }

        @Override
        public Type getType() {
            return null;
        }
    }

    private static final class OldPointer extends OldAbstractPointer {
        OldPointer(int index) {
            super(index);
        }

        @Override
        public Type getType() {
            return null;
        }
    }

    /**
     * Equal to the filters of its id: an add of an equal one adds nothing.
     */
    private record Filter(int id) implements Predicate<CSObj> {
        @Override
        public boolean test(CSObj obj) {
            return true;
        }
    }

    private static List<Integer> targets(Pointer pointer) {
        List<Integer> targets = new ArrayList<>();
        pointer.getOutEdges().forEach(e -> targets.add(e.target().getIndex()));
        return targets;
    }

    private static void assertSame(Pointer expected, Pointer actual, String at) {
        assertEquals(INDEX, actual.getIndex(), at);
        assertEquals(new ArrayList<>(expected.getFilters()),
                new ArrayList<>(actual.getFilters()), at);
        assertEquals(expected.getFilters().isEmpty(), actual.getFilters().isEmpty(), at);
        assertEquals(expected.getOutDegree(), actual.getOutDegree(), at);
        assertEquals(targets(expected), targets(actual), at);
        Object oldDedup = oldDedup(expected);
        Object dedup = OutEdgeArrays.dedup(actual);
        assertEquals(oldDedup == null, dedup == null, at);
        assertEquals(OutEdgeFormsTest.entries(oldDedup), OutEdgeFormsTest.entries(dedup), at);
        assertEquals(OutEdgeFormsTest.isEverAdded(oldDedup),
                OutEdgeFormsTest.isEverAdded(dedup), at);
    }

    private static Object oldDedup(Pointer pointer) {
        try {
            Field field = OldAbstractPointer.class.getDeclaredField("dedup");
            field.setAccessible(true);
            return field.get(pointer);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    /**
     * @return the names of the types of the instance fields, sorted.
     */
    private static List<String> fieldTypes(Class<?> type) {
        return Arrays.stream(type.getDeclaredFields())
                .filter(f -> !Modifier.isStatic(f.getModifiers()))
                .map(f -> f.getType().getSimpleName()).sorted().toList();
    }

    /**
     * Filters added before, between and after out edges, in every form of
     * the dedup state, and removals, leave the edges, the dedup and the
     * index as they are.
     */
    @Test
    void randomOperationsMatchTheOldClass() {
        for (int seed = 0; seed < 120; seed++) {
            Random random = new Random(seed);
            int targetCount = new int[]{6, 60, 300, 70_000}[seed % 40 == 39 ? 3 : seed % 3];
            int steps = targetCount == 70_000 ? 80_000 : targetCount * 3;
            // the first filter at a random step, at the start in some runs
            int firstFilter = seed % 4 == 0 ? 0 : random.nextInt(steps);
            boolean removes = seed % 2 == 1;
            Pointer[] targets = new Pointer[targetCount];
            for (int i = 0; i < targetCount; i++) {
                targets[i] = TestElements.pointer(i);
            }
            Pointer expected = new OldPointer(INDEX);
            Pointer actual = new NewPointer(INDEX);
            for (int step = 0; step < steps; step++) {
                String at = "seed " + seed + " step " + step;
                int op = random.nextInt(1_000);
                if (step == firstFilter || step > firstFilter && op < 20) {
                    Filter filter = new Filter(random.nextInt(30));
                    expected.addFilter(filter);
                    actual.addFilter(filter);
                } else if (removes && op < 23 && step > steps / 3) {
                    int mod = 2 + random.nextInt(9);
                    expected.removeEdgesIf(e -> e.target().getIndex() % mod == 1);
                    actual.removeEdgesIf(e -> e.target().getIndex() % mod == 1);
                } else {
                    Pointer target = targets[targetCount == 70_000
                            ? Math.min(step, targetCount - 1) : random.nextInt(targetCount)];
                    assertEquals(
                            expected.addEdge(new PointerFlowEdge(FlowKind.CAST, expected, target),
                                    Identity.get()) == null,
                            actual.addEdge(new PointerFlowEdge(FlowKind.CAST, actual, target),
                                    Identity.get()) == null, at);
                }
                if (step % Math.max(1, steps / 60) == 0) {
                    assertSame(expected, actual, at);
                }
            }
            assertSame(expected, actual, "seed " + seed);
            assertFalse(actual.getFilters().isEmpty());
            expected.releaseEdgeDedup();
            actual.releaseEdgeDedup();
            assertSame(expected, actual, "seed " + seed + " dedup released");
            assertThrows(IllegalStateException.class, () -> actual.addEdge(
                    new PointerFlowEdge(FlowKind.CAST, actual, targets[0])));
            // a filter after the release leaves the pointer released
            actual.addFilter(new Filter(40));
            assertThrows(IllegalStateException.class, () -> actual.addEdge(
                    new PointerFlowEdge(FlowKind.CAST, actual, targets[0])));
            assertEquals(targets(expected), targets(actual));
            actual.releaseOutEdges();
            assertThrows(IllegalStateException.class, actual::getOutEdges);
            assertTrue(actual.getFilters().contains(new Filter(40)));
            assertEquals(INDEX, actual.getIndex());
        }
    }

    @Test
    void aReleaseBeforeTheFirstFilterStays() {
        Pointer pointer = new NewPointer(0);
        pointer.releaseOutEdges();
        pointer.addFilter(new Filter(1));
        assertEquals(1, pointer.getFilters().size());
        assertEquals(0, pointer.getIndex());
        assertThrows(IllegalStateException.class, pointer::getOutDegree);
        assertThrows(IllegalStateException.class, () -> pointer.addEdge(
                new PointerFlowEdge(FlowKind.CAST, pointer, TestElements.pointer(1))));
    }

    @Test
    void aPointerWithoutFiltersHasNone() {
        assertTrue(new NewPointer(3).getFilters().isEmpty());
        assertEquals(Integer.MAX_VALUE, new NewPointer(Integer.MAX_VALUE).getIndex());
        assertThrows(IllegalArgumentException.class, () -> new NewPointer(-1));
    }

    /**
     * A pointer holds four fields: with the two of a variable (or of an
     * instance field) and the 8-byte header that is 32 bytes; a fifth one
     * makes it 48 at an object alignment of 16 bytes.
     */
    @Test
    void aPointerHasFourFields() {
        // 4 bytes each: three references and an int, then two references
        assertEquals(List.of("Object", "Object[]", "PointsToSet", "int"),
                fieldTypes(AbstractPointer.class));
        assertEquals(List.of("Context", "Var"), fieldTypes(CSVar.class));
        assertEquals(List.of("CSObj", "JField"), fieldTypes(InstanceField.class));
    }
}
