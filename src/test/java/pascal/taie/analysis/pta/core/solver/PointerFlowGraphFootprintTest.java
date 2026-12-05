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

package pascal.taie.analysis.pta.core.solver;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.OutEdgeArrays;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.plugin.Plugin;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Layout of the pointer flow graph's out-edge store after an analysis of
 * the whole JDK (context-insensitive) and of the application only
 * (1-object): up to 211 edges every entry of an out-edge array is two
 * slots, an edge object and null, or a target and a tag (a {@link FlowKind}
 * or a {@link TypeFilter.EdgeTag}); above, one slot, and a code of one byte
 * if the array has several tags. Prints the bytes per edge of the edge
 * arrays, of the dedup sets and of the type filters' tags (array header
 * 16 bytes, object header 12 bytes, 4-byte references, 8-byte alignment)
 * for the comparison of layouts, and the bytes the same edges took with two
 * slots for every edge.
 */
public class PointerFlowGraphFootprintTest {

    /**
     * Edges up to which an array that grows by half stays at 255 entries
     * or less.
     */
    private static final int PAIRED_EDGES = 211;

    @ParameterizedTest
    @CsvSource(delimiter = '|', value = {
            "src/test/resources/pta/lambda|ImpreciseLambdas|implicit-entries:true;"
                    + "only-app:false;handle-invokedynamic:true;",
            "src/test/resources/pta/lambda|LambdaContexts|cs:1-obj;implicit-entries:false;"
                    + "handle-invokedynamic:true;",
    })
    void everyOutEdgeTakesTwoSlotsOrOneInLargeArrays(String classPath, String main, String options) {
        FootprintProbe.edges = -1;
        FootprintProbe.malformed = -1;
        Main.main("-java", "8", "-cp", classPath, "-m", main, "-a",
                "pta=" + options + "plugins:[" + FootprintProbe.class.getName() + "];");
        assertTrue(FootprintProbe.edges > 0, "no out edge measured");
        assertEquals(0, FootprintProbe.malformed,
                "malformed edge arrays");
        assertEquals(List.of(), FootprintProbe.oversized);
        assertTrue(FootprintProbe.filtered > 0, "no pointer with a filter");
        if (main.equals("ImpreciseLambdas")) {
            assertTrue(FootprintProbe.large > 0, "no large edge array");
            assertTrue(FootprintProbe.columns > 0, "no edge array with a tag column");
            assertTrue(FootprintProbe.columns < FootprintProbe.large, "none with one tag");
        }
    }

    /**
     * @return the bytes of a dedup table with room for the entries, of the
     * element type for the entries, rounded up to 8 bytes.
     */
    private static long tableBytes(int entries) {
        int slots = (int) ((entries * 20L + 16) / 17);
        int bytes = entries <= 0xFF ? 1 : entries <= 0xFFFF ? 2 : 4;
        return entries <= 8 ? 0 : align(16 + align((long) bytes * slots));
    }

    private static long align(long bytes) {
        return (bytes + 7) & ~7L;
    }

    private static long arrayBytes(int length) {
        return align(16L + 4L * length);
    }

    /**
     * @return the length of the array of two slots per edge, growing by
     * half, that the edges took before large arrays had one slot per edge.
     */
    private static int pairedLength(int edges) {
        int capacity = 1;
        while (capacity < edges) {
            capacity += Math.max(1, capacity >> 1);
        }
        return 2 * capacity;
    }

    /**
     * @return the bytes of the array and, with a tag column, of the codes,
     * the tags and the column object.
     */
    private static long bytes(Object[] slots) {
        byte[] codes = OutEdgeArrays.codes(slots);
        long bytes = arrayBytes(slots.length);
        if (codes != null) {
            bytes += align(16L + codes.length) + arrayBytes(OutEdgeArrays.tags(slots).length)
                    + align(12 + 8);
        }
        return bytes;
    }

    /**
     * Sums, at onFinish, the out degrees and the bytes of the out-edge
     * arrays and dedup sets of all pointers, mock pointers included, and
     * of the tags the type filters hold for them.
     */
    public static class FootprintProbe implements Plugin {

        static long edges;

        static long malformed;

        /**
         * The number of arrays with more than {@link #PAIRED_EDGES} edges,
         * their edges and their bytes.
         */
        static long large;

        static long largeEdges;

        static long largeBytes;

        /**
         * The number of these arrays with a tag column.
         */
        static long columns;

        /**
         * The arrays and tables that take more bytes than they may.
         */
        static List<String> oversized;

        /**
         * The number of pointers with a filter.
         */
        static long filtered;

        private Solver solver;

        private int methods;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        /**
         * Adds a filter that keeps every object to the parameters of the
         * first 64 methods (a small program has no more) and of every 16th.
         */
        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            int method = methods++;
            if (method < 64 || method % 16 == 0) {
                csMethod.getMethod().getIR().getParams().forEach(param ->
                        solver.addPointerFilter(solver.getCSManager().getCSVar(
                                csMethod.getContext(), param), obj -> true));
            }
        }

        @Override
        public void onFinish() {
            try {
                measure();
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }

        private void measure() throws ReflectiveOperationException {
            CSManager csManager = solver.getCSManager();
            Class<?> type = Class.forName(
                    "pascal.taie.analysis.pta.core.cs.element.AbstractPointer");
            Field edgesField = type.getDeclaredField("edges");
            edgesField.setAccessible(true);
            Set<TypeFilter.EdgeTag> tags = Collections.newSetFromMap(new IdentityHashMap<>());
            long count = 0;
            long bad = 0;
            long slots = 0;
            long edgeBytes = 0;
            long dedupBytes = 0;
            long pairedBytes = 0;
            long largePairedBytes = 0;
            columns = 0;
            oversized = new ArrayList<>();
            large = 0;
            largeEdges = 0;
            largeBytes = 0;
            filtered = 0;
            for (Pointer p : Stream.concat(csManager.pointers(), csManager.mockPointers()).toList()) {
                count += p.getOutDegree();
                Object[] array = (Object[]) edgesField.get(p);
                if (array != null) {
                    long bytes = bytes(array);
                    long paired = arrayBytes(pairedLength(p.getOutDegree()));
                    slots += array.length;
                    edgeBytes += bytes;
                    pairedBytes += paired;
                    int used = p.getOutDegree();
                    if (used > PAIRED_EDGES) {
                        ++large;
                        largeEdges += used;
                        largeBytes += bytes;
                        largePairedBytes += paired;
                        Object[] column = OutEdgeArrays.tags(array);
                        columns += column != null ? 1 : 0;
                        // a column: one byte an entry, its tags and itself
                        long more = column == null ? 0
                                : align(16L + array.length) + arrayBytes(256) + align(12 + 8);
                        if (array.length > used + used / 8 + 5
                                || bytes > arrayBytes(array.length) + more) {
                            oversized.add(p + ": " + used + " edges, " + array.length
                                    + " slots, " + bytes + " bytes");
                        }
                    } else if (bytes != paired) {
                        oversized.add(p + ": " + used + " edges, " + bytes + " bytes, not " + paired);
                    }
                    if (!OutEdgeArrays.wellFormed(array, tag -> {
                        if (tag instanceof TypeFilter.EdgeTag edgeTag) {
                            tags.add(edgeTag);
                        }
                    })) {
                        ++bad;
                    }
                }
                Object set = OutEdgeArrays.dedup(p);
                filtered += p.getFilters().isEmpty() ? 0 : 1;
                long setBytes = 0;
                if (set instanceof byte[] bytes) {
                    setBytes = align(16L + bytes.length);
                } else if (set instanceof char[] chars) {
                    setBytes = align(16L + 2L * chars.length);
                } else if (set instanceof int[] ints) {
                    setBytes = arrayBytes(ints.length);
                } else if (set != null) {
                    // the dedup state after a removal: this analysis removes no edge
                    ++bad;
                }
                dedupBytes += setBytes;
                // up to 211 edges the table for the capacity of the array,
                // above for the entries of the last rebuild and half of them
                int degree = p.getOutDegree();
                int room = degree > PAIRED_EDGES ? degree + degree / 2 : pairedLength(degree) / 2;
                if (degree > PAIRED_EDGES ? setBytes > tableBytes(room)
                        : setBytes != tableBytes(room)) {
                    oversized.add(p + ": " + degree + " edges, table of " + setBytes
                            + " bytes, not " + tableBytes(room));
                }
            }
            Field filtersField = DefaultSolver.class.getDeclaredField("typeFilters");
            filtersField.setAccessible(true);
            int filters = ((Map<?, ?>) filtersField.get(solver)).size();
            Map<TypeFilter, Integer> tagsPerFilter = new IdentityHashMap<>();
            tags.forEach(t -> tagsPerFilter.merge(t.filter(), 1, Integer::sum));
            long multiKind = tagsPerFilter.values().stream().filter(n -> n > 1).count();
            // two reference fields per filter (upper bound: they may fit
            // into padding), one tag object each, one array per filter
            // with tags of more than one kind
            long tagBytes = 8L * filters + align(12 + 8) * tags.size()
                    + arrayBytes(FlowKind.values().length) * multiKind;
            edges = count;
            malformed = bad;
            System.out.printf("PFG footprint: edges=%d slots=%d edge_array_bytes=%d"
                            + " dedup_bytes=%d type_filters=%d tags=%d multi_kind_filters=%d"
                            + " tag_bytes=%d edge_bytes_per_edge=%.2f dedup_bytes_per_edge=%.2f"
                            + " tag_bytes_per_edge=%.2f paired_edge_array_bytes=%d large_arrays=%d"
                            + " tag_columns=%d large_edges=%d large_bytes=%d"
                            + " large_paired_bytes=%d%n",
                    count, slots, edgeBytes, dedupBytes, filters, tags.size(), multiKind,
                    tagBytes, (double) edgeBytes / count, (double) dedupBytes / count,
                    (double) tagBytes / count, pairedBytes, large, columns, largeEdges,
                    largeBytes, largePairedBytes);
        }
    }
}
