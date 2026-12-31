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
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.analysis.pta.core.solver.Identity;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.core.solver.TypeFilter;
import pascal.taie.language.type.IntType;
import pascal.taie.language.type.LongType;
import pascal.taie.language.type.Type;

import java.lang.reflect.Proxy;
import java.util.ArrayList;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The options {@code pfg-shared-array-edges} and {@code pfg-other-edge-tags}:
 * with either, every pointer answers every operation as without them, and
 * has the same edges in the same order.
 */
class SharedEdgeListsTest {

    private static final int ARRAYS = 24;

    private static final int VALUES = 12;

    private static final int READERS = 90;

    private final Transfer[] transfers = {
            Identity.get(), typeFilter(IntType.INT), typeFilter(LongType.LONG)};

    @AfterEach
    void reset() {
        set(false, false);
    }

    private static void set(boolean shared, boolean tags) {
        MapBasedCSManager.setSharedArrayEdges(shared);
        MapBasedCSManager.setOtherEdgeTags(tags);
    }

    private static TypeFilter typeFilter(Type type) {
        ClassLoader loader = SharedEdgeListsTest.class.getClassLoader();
        Object manager = Proxy.newProxyInstance(loader, new Class<?>[]{CSManager.class},
                (proxy, method, args) -> null);
        return new TypeFilter(type, (Solver) Proxy.newProxyInstance(loader,
                new Class<?>[]{Solver.class}, (proxy, method, args) ->
                        method.getName().equals("getCSManager") ? manager : null));
    }

    private static CSVar variable(int index) {
        return new CSVar(null, new TrieContext.Factory<>().getEmptyContext(), index) {
            @Override
            public String toString() {
                return "v" + index;
            }
        };
    }

    private static ArrayIndex arrayIndex(int index) {
        return new ArrayIndex(TestElements.objects(1)[0], index);
    }

    private static String describe(PointerFlowEdge edge) {
        if (edge == null) {
            return "null";
        }
        StringBuilder text = new StringBuilder().append(edge.source().getIndex()).append("->")
                .append(edge.target().getIndex()).append(' ').append(edge.kind());
        edge.forEachTransfer(transfer -> text.append(' ').append(describe(transfer)));
        return text.toString();
    }

    private static String describe(Transfer transfer) {
        return transfer == Identity.INSTANCE ? "all" : Integer.toString(transfer.hashCode());
    }

    /**
     * What a pointer tells about its edges, by each way to ask.
     */
    private static List<String> edges(Pointer pointer) {
        List<String> all = new ArrayList<>();
        pointer.getOutEdges().forEach(edge -> all.add(describe(edge)));
        all.add("transfers");
        pointer.forEachOutTransfer((edge, target, transfer) ->
                all.add(target.getIndex() + " " + describe(transfer)));
        all.add("positions");
        for (int i = 0; i < pointer.getOutDegree(); i++) {
            PointerFlowEdge edge = pointer.outEdgeObjectAt(i);
            if (edge == null) {
                all.add(pointer.outTargetAt(i).getIndex() + " " + describe(pointer.outTransferAt(i)));
            } else {
                edge.forEachTransfer(transfer ->
                        all.add(edge.target().getIndex() + " " + describe(transfer)));
            }
        }
        return all;
    }

    /**
     * Runs the operations that the seed gives. Most arrays get the loads,
     * and most values the stores, in one order, each as far as it has come,
     * now and then with another edge between them.
     *
     * @return every answer, and a hash of the edges of the pointer after
     * each step
     */
    private List<String> run(int seed, boolean shared, boolean tags, boolean removals) {
        set(shared, tags);
        Random random = new Random(seed);
        Pointer[] arrays = new Pointer[ARRAYS];
        Pointer[] values = new Pointer[VALUES];
        Pointer[] readers = new Pointer[READERS];
        int index = 0;
        for (int i = 0; i < ARRAYS; i++) {
            arrays[i] = arrayIndex(index++);
        }
        for (int i = 0; i < VALUES; i++) {
            values[i] = variable(index++);
        }
        for (int i = 0; i < READERS; i++) {
            readers[i] = variable(index++);
        }
        int[] next = new int[ARRAYS + VALUES];
        List<String> told = new ArrayList<>();
        for (int step = 0; step < 3000; step++) {
            int who = random.nextInt(ARRAYS + VALUES);
            boolean load = who < ARRAYS;
            Pointer source = load ? arrays[who] : values[who - ARRAYS];
            Pointer[] targets = load ? readers : arrays;
            boolean inOrder = random.nextInt(60) != 0;
            int at = inOrder ? next[who]++ % targets.length : random.nextInt(targets.length);
            Pointer target = targets[at];
            Transfer transfer = transfers[inOrder ? at % 3 : random.nextInt(3)];
            FlowKind kind = random.nextInt(100) == 0 ? FlowKind.OTHER
                    : random.nextInt(50) == 0 ? FlowKind.LOCAL_ASSIGN
                    : load ? FlowKind.ARRAY_LOAD : FlowKind.ARRAY_STORE;
            if (load && random.nextInt(20) == 0) {
                // a copy between arrays
                target = arrays[random.nextInt(ARRAYS)];
                kind = FlowKind.OTHER;
            }
            PointerFlowEdge edge = new PointerFlowEdge(kind, source, target);
            int op = random.nextInt(200);
            if (op < 2) {
                told.add(describe(source.addEdge(edge)));
            } else if (op < 40 && kind != FlowKind.OTHER) {
                // with a transfer the flow graph only unites the kind OTHER
                told.add(describe(source.addEdge(edge, transfer)));
            } else if (op == 40 && removals) {
                int rest = random.nextInt(5);
                source.removeEdgesIf(e -> e.target().getIndex() % 5 == rest);
            } else if (op == 41) {
                source.addFilter(o -> true);
                told.add(Integer.toString(source.getFilters().size()));
            } else {
                // as the flow graph does with the option pfg-transfer-union
                PointerFlowEdge added = kind == FlowKind.OTHER ? null
                        : source.addEdge(edge, transfer);
                told.add(describe(added != null ? added : source.uniteEdge(edge, transfer)));
            }
            told.add(step + ": " + edges(source).hashCode());
        }
        List<Pointer> sources = new ArrayList<>(List.of(arrays));
        sources.addAll(List.of(values));
        sources.forEach(Pointer::releaseEdgeDedup);
        MapBasedCSManager.releaseSharedEdgeDedup();
        for (Pointer source : sources) {
            told.addAll(edges(source));
            assertThrows(IllegalStateException.class, () -> source.addEdge(
                    new PointerFlowEdge(FlowKind.ARRAY_LOAD, source, readers[0]),
                    Identity.INSTANCE));
        }
        return told;
    }

    @ParameterizedTest
    @CsvSource({"true,false,false", "false,true,false", "true,true,false", "true,true,true"})
    void everyAnswerIsThatWithoutTheOptions(boolean shared, boolean tags, boolean removals) {
        for (int seed = 0; seed < 12; seed++) {
            assertEquals(run(seed, false, false, removals), run(seed, shared, tags, removals),
                    "seed " + seed);
        }
    }

    /**
     * Two thousand arrays with the same loads store them once; one that
     * gets another load in between goes on in a list of its own.
     */
    @Test
    void equalEdgesAreStoredOnce() {
        set(true, false);
        CSVar[] readers = new CSVar[41];
        for (int i = 0; i < readers.length; i++) {
            readers[i] = variable(5000 + i);
        }
        for (int i = 0; i < 2000; i++) {
            Pointer array = arrayIndex(i);
            for (int reader = 0; reader < 40; reader++) {
                CSVar target = i == 1000 && reader == 30 ? readers[40] : readers[reader];
                assertNotNull(array.addEdge(new PointerFlowEdge(FlowKind.ARRAY_LOAD,
                        array, target), Identity.INSTANCE));
            }
            assertEquals(40, array.getOutDegree());
        }
        assertEquals("edges=80000 lists=2 entries=80 copied_entries=30 unshared_pointers=0",
                MapBasedCSManager.sharedEdgeCounters());
    }

    /**
     * Three arrays with the loads {@code a b c}: one gets {@code b} with
     * another filter, and two leave the list for the same load {@code d},
     * one after {@code a} and one after {@code a b}.
     */
    @Test
    void listsPartAtTheEdgeAndTagAndPositionThatDiffer() {
        CSVar[] readers = new CSVar[4];
        for (int i = 0; i < readers.length; i++) {
            readers[i] = variable(5000 + i);
        }
        // the reader of each load, and the number of its transfer
        int[][][] loads = {{{0, 0}, {1, 1}, {2, 0}}, {{0, 0}, {1, 2}, {2, 0}},
                {{0, 0}, {3, 0}}, {{0, 0}, {1, 1}, {3, 0}}};
        List<List<String>> told = new ArrayList<>();
        for (boolean shared : new boolean[]{false, true}) {
            set(shared, false);
            List<String> all = new ArrayList<>();
            for (int i = 0; i < loads.length; i++) {
                Pointer array = arrayIndex(i);
                for (int[] load : loads[i]) {
                    array.addEdge(new PointerFlowEdge(FlowKind.ARRAY_LOAD, array,
                            readers[load[0]]), transfers[load[1]]);
                }
                all.addAll(edges(array));
            }
            told.add(all);
        }
        assertEquals(told.get(0), told.get(1));
        assertTrue(MapBasedCSManager.sharedEdgeCounters().startsWith("edges=11 lists=4 "));
    }

    @Test
    void withoutTheOptionNothingIsShared() {
        assertNull(MapBasedCSManager.sharedEdgeCounters());
    }

    /**
     * More filters than a column of tags holds.
     */
    @Test
    void manyFiltersAreShared() {
        Transfer[] filters = new Transfer[400];
        for (int i = 0; i < filters.length; i++) {
            filters[i] = typeFilter(IntType.INT);
        }
        ArrayIndex[] arrays = new ArrayIndex[1200];
        for (int i = 0; i < arrays.length; i++) {
            arrays[i] = arrayIndex(i);
        }
        List<List<String>> told = new ArrayList<>();
        for (boolean shared : new boolean[]{false, true}) {
            set(shared, false);
            List<String> all = new ArrayList<>();
            for (int value = 0; value < 5; value++) {
                Pointer source = variable(5000 + value);
                for (int i = 0; i < arrays.length - value * 7; i++) {
                    all.add(describe(source.addEdge(new PointerFlowEdge(FlowKind.ARRAY_STORE,
                            source, arrays[i]), filters[i % filters.length])));
                }
                all.addAll(edges(source));
            }
            told.add(all);
        }
        assertEquals(told.get(0), told.get(1));
        assertTrue(MapBasedCSManager.sharedEdgeCounters().startsWith("edges=5930 lists=1 entries=1200 "));
    }
}
