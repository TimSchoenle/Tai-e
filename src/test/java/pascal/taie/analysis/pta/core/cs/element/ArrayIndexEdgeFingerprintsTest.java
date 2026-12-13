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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.solver.Identity;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code array-index-edge-fingerprints}: array index pointers
 * with the option answer every out-edge operation as those without it, and
 * keep a tagged table once they have more than
 * {@link OutEdgeIndex#LINEAR_ENTRIES} out edges; other pointers and pointers
 * of a solve without the option keep untagged tables.
 */
class ArrayIndexEdgeFingerprintsTest {

    @AfterEach
    void reset() {
        MapBasedCSManager.setArrayIndexEdgeFingerprints(false);
    }

    private static ArrayIndex arrayIndex() {
        return new ArrayIndex(TestElements.objects(1)[0], 0);
    }

    private static Object dedup(Pointer pointer) {
        try {
            Field field = AbstractPointer.class.getDeclaredField("dedup");
            field.setAccessible(true);
            return field.get(pointer);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    private static String describe(PointerFlowEdge edge) {
        return edge == null ? "null" : edge.target().getIndex() + " " + edge.kind();
    }

    private static List<String> outEdges(Pointer pointer) {
        List<String> edges = new ArrayList<>();
        pointer.getOutEdges().forEach(edge -> edges.add(describe(edge)));
        pointer.forEachOutTransfer((edge, target, transfer) -> edges.add(
                target.getIndex() + " " + transfer.getClass().getSimpleName()));
        return edges;
    }

    /**
     * One offer of an edge from the source to the target, of a form chosen
     * by {@code op}: an edge without transfer, one with {@link Identity}, or
     * one with {@link Identity} united as the option
     * {@code pfg-transfer-union} does; of the kind {@link FlowKind#OTHER}
     * now and then. The option is set to {@code tagged} first.
     */
    private static String offer(boolean tagged, Pointer source, Pointer target, int op) {
        MapBasedCSManager.setArrayIndexEdgeFingerprints(tagged);
        FlowKind kind = op % 7 == 0 ? FlowKind.OTHER : FlowKind.ARRAY_LOAD;
        PointerFlowEdge edge = new PointerFlowEdge(kind, source, target);
        return switch (op % 3) {
            case 0 -> describe(source.addEdge(edge));
            case 1 -> describe(source.addEdge(edge, Identity.INSTANCE));
            default -> {
                PointerFlowEdge added = source.addEdge(edge, Identity.INSTANCE);
                yield describe(added != null ? added : source.uniteEdge(edge, Identity.INSTANCE));
            }
        };
    }

    @ParameterizedTest
    @ValueSource(ints = {5, 9, 40, 300, 70_000})
    void taggedTablesAnswerAsUntagged(int targets) {
        Random random = new Random(targets);
        Pointer[] pool = new Pointer[targets];
        for (int i = 0; i < targets; ++i) {
            pool[i] = TestElements.pointer(i * 3 + 1);
        }
        ArrayIndex plain = arrayIndex();
        ArrayIndex tagged = arrayIndex();
        int offers = targets * 2;
        for (int i = 0; i < offers; ++i) {
            Pointer target = pool[random.nextInt(targets)];
            int op = random.nextInt(21);
            assertEquals(offer(false, plain, target, op), offer(true, tagged, target, op),
                    "offer " + i);
        }
        assertEquals(plain.getOutDegree(), tagged.getOutDegree());
        assertEquals(outEdges(plain), outEdges(tagged));
        assertFalse(OutEdgeIndex.isTagged(dedup(plain)), "without the option");
        // where a table is tagged: taggedExactlyWhereIndexed
        // a removal turns both into sets of every target ever added
        MapBasedCSManager.setArrayIndexEdgeFingerprints(false);
        plain.removeEdgesIf(edge -> edge.target().getIndex() % 9 == 1);
        MapBasedCSManager.setArrayIndexEdgeFingerprints(true);
        tagged.removeEdgesIf(edge -> edge.target().getIndex() % 9 == 1);
        for (int i = 0; i < targets; ++i) {
            Pointer target = pool[random.nextInt(targets)];
            int op = random.nextInt(21);
            assertEquals(offer(false, plain, target, op), offer(true, tagged, target, op),
                    "offer after removal " + i);
        }
        assertEquals(outEdges(plain), outEdges(tagged));
    }

    /**
     * A table is built for the capacity of the edge array, which may exceed
     * {@link OutEdgeIndex#LINEAR_ENTRIES} before the out degree does: the
     * pointer with the option has a tagged table exactly when the one without
     * it has a table. (Added after the first run of
     * {@link #taggedTablesAnswerAsUntagged}, whose form check expected a
     * table only above that out degree and failed for 9 targets; that check
     * was removed by the coordinator's ruling, s118 fx4: its expectation was
     * wrong, as the table is built for the edge-array capacity.)
     */
    @ParameterizedTest
    @ValueSource(ints = {3, 5, 6, 7, 9, 12, 40, 300})
    void taggedExactlyWhereIndexed(int targets) {
        Random random = new Random(targets);
        ArrayIndex plain = arrayIndex();
        ArrayIndex tagged = arrayIndex();
        for (int i = 0; i < targets * 2; ++i) {
            Pointer target = TestElements.pointer(random.nextInt(targets) * 3 + 1);
            int op = random.nextInt(21);
            assertEquals(offer(false, plain, target, op), offer(true, tagged, target, op));
            assertFalse(OutEdgeIndex.isTagged(dedup(plain)), "without the option");
            assertEquals(dedup(plain) != null, OutEdgeIndex.isTagged(dedup(tagged)),
                    "tagged where indexed, offer " + i);
        }
    }

    /**
     * Targets whose indexes share the home slot and the fingerprint are told
     * apart by reading them.
     */
    @Test
    void equalFingerprintsAreToldApart() {
        MapBasedCSManager.setArrayIndexEdgeFingerprints(true);
        ArrayIndex source = arrayIndex();
        // indexes that differ only in bits that neither hash reads are
        // rare; many targets give many equal fingerprints (256 values)
        int targets = 3000;
        for (int i = 0; i < targets; ++i) {
            Pointer target = TestElements.pointer(i);
            assertEquals(i + " ARRAY_LOAD", describe(source.addEdge(
                    new PointerFlowEdge(FlowKind.ARRAY_LOAD, source, target), Identity.INSTANCE)));
        }
        assertTrue(OutEdgeIndex.isTagged(dedup(source)));
        for (int i = 0; i < targets; ++i) {
            Pointer target = TestElements.pointer(i);
            assertNull(source.addEdge(new PointerFlowEdge(FlowKind.ARRAY_LOAD, source, target),
                    Identity.INSTANCE), "present " + i);
        }
        for (int i = targets; i < 2 * targets; ++i) {
            Pointer target = TestElements.pointer(i);
            assertEquals(i + " ARRAY_LOAD", describe(source.addEdge(
                    new PointerFlowEdge(FlowKind.ARRAY_LOAD, source, target), Identity.INSTANCE)));
        }
        assertEquals(2 * targets, source.getOutDegree());
    }

    /**
     * Only array index pointers get tagged tables.
     */
    @Test
    void otherPointersKeepUntaggedTables() {
        MapBasedCSManager.setArrayIndexEdgeFingerprints(true);
        Pointer source = TestElements.pointer(1_000_000);
        for (int i = 0; i < 300; ++i) {
            source.addEdge(new PointerFlowEdge(FlowKind.LOCAL_ASSIGN, source,
                    TestElements.pointer(i)), Identity.INSTANCE);
        }
        Object table = dedup(source);
        assertTrue(table instanceof char[] || table instanceof int[], "indexed");
        assertFalse(OutEdgeIndex.isTagged(table));
    }

    @Test
    void tableForms() {
        Object[] slots = OutEdgeArray.append(null, 0, TestElements.pointer(7), FlowKind.ARRAY_LOAD);
        assertNull(OutEdgeIndex.build(slots, OutEdgeIndex.LINEAR_ENTRIES, 1, true));
        Object small = OutEdgeIndex.build(slots, OutEdgeIndex.LINEAR_ENTRIES + 1, 1, true);
        assertTrue(OutEdgeIndex.isTagged(small));
        assertTrue(OutEdgeIndex.capacity(small) >= OutEdgeIndex.LINEAR_ENTRIES + 1);
        assertEquals(0, OutEdgeIndex.find(small, slots, 7));
        assertEquals(-1, OutEdgeIndex.find(small, slots, 8));
        assertFalse(OutEdgeIndex.isTagged(OutEdgeIndex.build(slots, 70_000, 1, false)));
        assertFalse(OutEdgeIndex.isTagged(OutEdgeIndex.build(slots, 300, 1, false)));
        assertTrue(OutEdgeIndex.isTagged(OutEdgeIndex.build(slots, 70_000, 1, true)));
    }
}
