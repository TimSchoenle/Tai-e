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

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.OutEdgeArrays;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.language.type.Type;
import pascal.taie.util.AnalysisException;

import java.lang.reflect.Array;
import java.lang.reflect.Field;
import java.lang.reflect.Proxy;
import java.util.ArrayList;
import java.util.EnumSet;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.function.Consumer;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The out-edge store under the option {@code pfg-transfer-union}: a pair of
 * pointers keeps every transfer and kind offered for it, a pair that was
 * offered one of each takes what it takes without the option.
 */
class TransferUnionStoreTest {

    private static final int FILTERS = 40;

    private static final Transfer ID = Identity.INSTANCE;

    /** The kinds but {@link FlowKind#OTHER}. */
    private static final FlowKind[] KINDS = EnumSet.complementOf(EnumSet.of(FlowKind.OTHER))
            .toArray(new FlowKind[0]);

    private static final class Other extends OtherEdge {
        Other(Pointer source, Pointer target) {
            super(source, target);
        }
    }

    /** A kind of edge that only a plugin could have. */
    private static final class Special extends PointerFlowEdge {
        Special(FlowKind kind, Pointer source, Pointer target) {
            super(kind, source, target);
        }
    }

    private record Custom(int id) implements Transfer {
        @Override
        public PointsToSet apply(PointerFlowEdge edge, PointsToSet input) {
            return input;
        }
    }

    private record NamedType(int id) implements Type {
        @Override
        public String getName() {
            return "T" + id;
        }
    }

    private final Pointer source = TestElements.pointer(5000);

    private final Pointer[] targets = new Pointer[1600];

    private final TypeFilter[] filters = new TypeFilter[FILTERS];

    private final PointerFlowGraph pfg = new PointerFlowGraph(null, true, null);

    TransferUnionStoreTest() {
        for (int i = 0; i < targets.length; i++) {
            targets[i] = TestElements.pointer(i);
        }
        ClassLoader loader = getClass().getClassLoader();
        Object manager = Proxy.newProxyInstance(loader, new Class<?>[]{CSManager.class},
                (proxy, method, args) -> null);
        Solver solver = (Solver) Proxy.newProxyInstance(loader, new Class<?>[]{Solver.class},
                (proxy, method, args) -> method.getName().equals("getCSManager") ? manager : null);
        for (int i = 0; i < FILTERS; i++) {
            // the second half equals the first one
            filters[i] = new TypeFilter(new NamedType(i % (FILTERS / 2)), solver);
        }
    }

    private PointerFlowEdge offer(FlowKind kind, int target, Transfer transfer) {
        return pfg.addEdge(new PointerFlowEdge(kind, source, targets[target]), transfer);
    }

    private PointerFlowEdge offerOther(int target, Transfer transfer) {
        return pfg.addEdge(new Other(source, targets[target]), transfer);
    }

    private List<PointerFlowEdge> edgesTo(int target) {
        return source.getOutEdges().stream().filter(e -> e.target() == targets[target]).toList();
    }

    private PointerFlowEdge onlyEdgeTo(int target) {
        List<PointerFlowEdge> edges = edgesTo(target);
        assertEquals(1, edges.size());
        return edges.get(0);
    }

    /** Whether the only transfer to the target is stored without an object. */
    private boolean hasNoObject(int target) {
        List<Boolean> objects = new ArrayList<>();
        source.forEachOutTransfer((edge, to, transfer) -> {
            if (to == targets[target]) {
                objects.add(edge != null);
            }
        });
        return objects.equals(List.of(false));
    }

    private static Object field(Pointer pointer, String name) {
        try {
            Field field = pointer.getClass().getSuperclass().getDeclaredField(name);
            field.setAccessible(true);
            return field.get(pointer);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    private void fill(int count) {
        for (int i = 100; i < 100 + count; i++) {
            offer(FlowKind.RETURN, i, ID);
        }
    }

    /**
     * Two filters, each way: both are kept, and the edge that is returned
     * makes the solver apply the second one to the whole set.
     */
    @ParameterizedTest
    @ValueSource(ints = {0, 20, 300})
    void twoFiltersAreBothKept(int more) {
        assertNotNull(offer(FlowKind.CAST, 0, filters[0]));
        fill(more);
        PointerFlowEdge united = offer(FlowKind.CAST, 0, filters[1]);
        assertNotNull(united);
        assertEquals(Set.of(filters[0], filters[1]), united.getTransfers());
        assertEquals(Set.of(filters[0], filters[1]), onlyEdgeTo(0).getTransfers());
        assertNull(offer(FlowKind.CAST, 0, filters[0]));
        assertNull(offer(FlowKind.CAST, 0, filters[1]));
        // an equal filter of another solver object
        assertNull(offer(FlowKind.CAST, 0, filters[FILTERS / 2]));
        assertEquals(1 + more, source.getOutDegree());
    }

    @ParameterizedTest
    @ValueSource(ints = {0, 20, 300})
    void identityTakesThePlaceOfAFilter(int more) {
        assertNotNull(offer(FlowKind.CAST, 0, filters[0]));
        fill(more);
        assertNotNull(offer(FlowKind.CAST, 0, ID));
        assertEquals(Set.of(ID), onlyEdgeTo(0).getTransfers());
        assertEquals(Set.of(FlowKind.CAST), onlyEdgeTo(0).kinds());
        // a paired array holds it as a tag, a split one as an object
        assertEquals(more < 300, hasNoObject(0));
        assertNull(offer(FlowKind.CAST, 0, filters[0]));
        assertNull(offer(FlowKind.CAST, 0, filters[2]));
        assertEquals(Set.of(ID), onlyEdgeTo(0).getTransfers());
    }

    @ParameterizedTest
    @ValueSource(ints = {0, 20, 300})
    void identityCoversTheFiltersOfItsPair(int more) {
        assertNotNull(offer(FlowKind.CAST, 0, ID));
        fill(more);
        Object[] slots = ((Object[]) field(source, "edges")).clone();
        assertNull(offer(FlowKind.CAST, 0, filters[0]));
        assertArrayEquals(slots, (Object[]) field(source, "edges"));
        // a custom transfer may pass what is not in its input
        assertNotNull(offer(FlowKind.CAST, 0, new Custom(1)));
        assertNull(offer(FlowKind.CAST, 0, new Custom(1)));
        assertEquals(Set.of(ID, new Custom(1)), onlyEdgeTo(0).getTransfers());
        assertNotNull(offer(FlowKind.CAST, 1, new Custom(2)));
        assertNotNull(offer(FlowKind.CAST, 1, ID));
        assertEquals(Set.of(ID, new Custom(2)), onlyEdgeTo(1).getTransfers());
    }

    /** Every kind offered is there, whatever the order and the transfer. */
    @ParameterizedTest
    @ValueSource(ints = {0, 20, 300})
    void everyKindIsKept(int more) {
        fill(more);
        Set<FlowKind> both = Set.of(FlowKind.LOCAL_ASSIGN, FlowKind.CAST);
        Object[][] offers = {
                {FlowKind.LOCAL_ASSIGN, ID}, {FlowKind.CAST, filters[0]}};
        for (int first = 0; first < 2; first++) {
            for (int i = 0; i < 3; i++) {
                Object[] offer = offers[(first + i) % 2];
                PointerFlowEdge added = offer((FlowKind) offer[0], first, (Transfer) offer[1]);
                // covered offers need no replay
                assertEquals(i == 0 || i == 1 && first == 1, added != null);
            }
            PointerFlowEdge edge = onlyEdgeTo(first);
            assertEquals(both, edge.kinds());
            assertEquals(FlowKind.LOCAL_ASSIGN, edge.kind());
            assertEquals(Set.of(ID), edge.getTransfers());
        }
        // two filters of two kinds
        offer(FlowKind.CAST, 2, filters[0]);
        assertNotNull(offer(FlowKind.ARRAY_LOAD, 2, filters[1]));
        assertEquals(Set.of(FlowKind.CAST, FlowKind.ARRAY_LOAD), onlyEdgeTo(2).kinds());
        assertEquals(Set.of(filters[0], filters[1]), onlyEdgeTo(2).getTransfers());
    }

    /** A plain edge of the kind OTHER (dependency injection) joins its pair. */
    @Test
    void thePlainKindOtherIsKeptToo() {
        Set<FlowKind> both = Set.of(FlowKind.RETURN, FlowKind.OTHER);
        offer(FlowKind.RETURN, 0, ID);
        assertNull(offer(FlowKind.OTHER, 0, ID));
        assertEquals(both, onlyEdgeTo(0).kinds());
        offer(FlowKind.OTHER, 1, ID);
        assertNull(offer(FlowKind.RETURN, 1, ID));
        assertEquals(both, onlyEdgeTo(1).kinds());
        offer(FlowKind.RETURN, 2, filters[0]);
        assertNotNull(offer(FlowKind.OTHER, 2, filters[1]));
        assertEquals(both, onlyEdgeTo(2).kinds());
        assertEquals(Set.of(filters[0], filters[1]), onlyEdgeTo(2).getTransfers());
    }

    /**
     * A plain edge after edges of other classes gets an entry of its own,
     * which the next offer finds first.
     */
    @ParameterizedTest
    @ValueSource(ints = {0, 20, 300})
    void aPlainEdgeAfterAnOtherEdgeIsKeptInFront(int more) {
        Transfer taint = new Custom(1);
        offerOther(0, taint);
        fill(more);
        assertNotNull(offer(FlowKind.INSTANCE_STORE, 0, ID));
        List<PointerFlowEdge> edges = edgesTo(0);
        assertEquals(2, edges.size());
        assertSame(PointerFlowEdge.class, edges.get(0).getClass());
        assertEquals(FlowKind.INSTANCE_STORE, edges.get(0).kind());
        assertEquals(Set.of(ID), edges.get(0).getTransfers());
        assertSame(Other.class, edges.get(1).getClass());
        assertEquals(Set.of(taint), edges.get(1).getTransfers());
        assertNull(offer(FlowKind.INSTANCE_STORE, 0, ID));
        assertNull(offerOther(0, taint));
        assertNotNull(offerOther(0, new Custom(2)));
        assertNotNull(offer(FlowKind.INSTANCE_STORE, 0, new Custom(3)));
        assertEquals(2 + more, source.getOutDegree());
        assertTrue(OutEdgeArrays.wellFormed((Object[]) field(source, "edges")));
    }

    @Test
    void anEdgeOfAPluginsClassUnitesWithItsOwnClassOnly() {
        offer(FlowKind.CAST, 0, filters[0]);
        Transfer custom = new Custom(1);
        assertNotNull(pfg.addEdge(new Special(FlowKind.CAST, source, targets[0]), custom));
        assertNull(pfg.addEdge(new Special(FlowKind.CAST, source, targets[0]), custom));
        assertNotNull(pfg.addEdge(new Special(FlowKind.RETURN, source, targets[0]), ID));
        assertNotNull(offer(FlowKind.CAST, 0, filters[1]));
        List<PointerFlowEdge> edges = edgesTo(0);
        assertEquals(2, edges.size());
        assertEquals(Set.of(filters[0], filters[1]), edges.get(0).getTransfers());
        assertEquals(Set.of(custom, ID), edges.get(1).getTransfers());
        assertEquals(Set.of(FlowKind.CAST, FlowKind.RETURN), edges.get(1).kinds());
    }

    /**
     * Once edges were removed (interactive taint analysis), a target may be
     * known without an entry: a plain edge is kept all the same.
     */
    @Test
    void aRemovedTargetTakesAPlainEdge() {
        for (int i = 0; i < 20; i++) {
            offerOther(i, new Custom(1));
        }
        offer(FlowKind.RETURN, 19, ID);
        source.removeEdgesIf(Other.class::isInstance);
        assertEquals(1, source.getOutDegree());
        assertNotNull(offer(FlowKind.RETURN, 0, filters[0]));
        assertNull(offer(FlowKind.RETURN, 0, filters[0]));
        assertNotNull(offer(FlowKind.RETURN, 0, filters[1]));
        assertNull(offer(FlowKind.RETURN, 19, ID));
        assertNotNull(offerOther(0, new Custom(1)));
        assertNotNull(offerOther(1, new Custom(1)));
        assertNotNull(offer(FlowKind.RETURN, 1, ID));
        assertSame(PointerFlowEdge.class, edgesTo(1).get(0).getClass());
        assertEquals(5, source.getOutDegree());
    }

    @Test
    void releasedPointersRefuse() {
        offer(FlowKind.CAST, 0, filters[0]);
        source.releaseEdgeDedup();
        PointerFlowEdge edge = new PointerFlowEdge(FlowKind.CAST, source, targets[0]);
        assertThrows(IllegalStateException.class, () -> pfg.addEdge(edge, ID));
        assertThrows(IllegalStateException.class, () -> source.uniteEdge(edge, ID));
        assertEquals(Set.of(filters[0]), onlyEdgeTo(0).getTransfers());
        source.releaseOutEdges();
        assertThrows(IllegalStateException.class, () -> source.uniteEdge(edge, ID));
    }

    @Test
    void withoutTheOptionTheFirstTransferWins() {
        PointerFlowGraph off = new PointerFlowGraph(null, false, null);
        assertNotNull(off.addEdge(new PointerFlowEdge(FlowKind.CAST, source, targets[0]), filters[0]));
        assertNull(off.addEdge(new PointerFlowEdge(FlowKind.RETURN, source, targets[0]), ID));
        assertEquals(Set.of(filters[0]), onlyEdgeTo(0).getTransfers());
        assertEquals(Set.of(FlowKind.CAST), onlyEdgeTo(0).kinds());
    }

    /**
     * What the pairs of one class of edges were offered.
     */
    private static final class Pair {

        final Set<FlowKind> kinds = EnumSet.noneOf(FlowKind.class);

        final Set<Transfer> transfers = new HashSet<>();

        boolean covers(Transfer transfer) {
            return transfers.contains(transfer)
                    || transfers.contains(ID) && transfer instanceof TypeFilter;
        }
    }

    /**
     * Random offers, with edges of other classes and removals of those: an
     * offer that no held transfer covers is returned; what is stored covers
     * what was offered and nothing else; the kinds are exactly the offered
     * ones; a pair of one kind and one transfer has no edge object.
     */
    @ParameterizedTest
    @ValueSource(ints = {6, 30, 270, 1500})
    void randomOffersAreAllKept(int count) {
        for (int seed = 0; seed < 40; seed++) {
            Random random = new Random(seed);
            TransferUnionStoreTest test = new TransferUnionStoreTest();
            Map<Integer, Pair> plain = new HashMap<>();
            Map<Integer, Pair> other = new HashMap<>();
            // some seeds use few tags, some more than a column holds
            int kinds = seed % 3 == 0 ? 1 : seed % 3 == 1 ? 2 : KINDS.length;
            int used = seed % 3 == 2 ? FILTERS : 2;
            boolean removes = seed % 4 == 3;
            for (int step = 0; step < 3 * count; step++) {
                String at = "count " + count + " seed " + seed + " step " + step;
                int target = random.nextInt(count);
                int op = random.nextInt(100);
                if (removes && op == 0) {
                    test.source.removeEdgesIf(Other.class::isInstance);
                    other.clear();
                    continue;
                }
                if (seed % 2 == 1 && op < 10) {
                    Custom custom = new Custom(random.nextInt(3));
                    Pair pair = other.computeIfAbsent(target, t -> new Pair());
                    assertEquals(pair.transfers.add(custom),
                            test.offerOther(target, custom) != null, at);
                    continue;
                }
                FlowKind kind = op < 13 && seed % 5 == 0 ? FlowKind.OTHER
                        : KINDS[random.nextInt(kinds)];
                Transfer transfer = op > 97 ? new Custom(random.nextInt(2))
                        : random.nextBoolean() ? ID : test.filters[random.nextInt(used)];
                Pair pair = plain.computeIfAbsent(target, t -> new Pair());
                boolean covered = pair.covers(transfer);
                PointerFlowEdge added = test.offer(kind, target, transfer);
                assertEquals(!covered, added != null, at);
                if (added != null) {
                    assertTrue(added.getTransfers().contains(transfer), at);
                    assertSame(test.targets[target], added.target(), at);
                }
                pair.kinds.add(kind);
                pair.transfers.add(transfer);
                if (step % 101 == 0 || step == 3 * count - 1) {
                    test.assertHolds(plain, other, at);
                }
            }
        }
    }

    private void assertHolds(Map<Integer, Pair> plain, Map<Integer, Pair> other, String at) {
        Map<Integer, PointerFlowEdge> plainEdges = new HashMap<>();
        Map<Integer, PointerFlowEdge> otherEdges = new HashMap<>();
        Set<Integer> objects = new HashSet<>();
        source.forEachOutTransfer((edge, target, transfer) -> {
            if (edge != null && edge.getClass() == PointerFlowEdge.class) {
                objects.add(target.getIndex());
            }
        });
        for (PointerFlowEdge edge : source.getOutEdges()) {
            boolean isPlain = edge.getClass() == PointerFlowEdge.class;
            assertNull((isPlain ? plainEdges : otherEdges).put(edge.target().getIndex(), edge), at);
        }
        assertEquals(plain.keySet(), plainEdges.keySet(), at);
        assertEquals(other.keySet(), otherEdges.keySet(), at);
        other.forEach((target, pair) ->
                assertEquals(pair.transfers, otherEdges.get(target).getTransfers(), at));
        plain.forEach((target, pair) -> {
            PointerFlowEdge edge = plainEdges.get(target);
            assertEquals(pair.kinds, edge.kinds(), at);
            Set<Transfer> held = edge.getTransfers();
            assertTrue(pair.transfers.containsAll(held), at);
            for (Transfer transfer : pair.transfers) {
                assertTrue(held.contains(transfer)
                        || held.contains(ID) && transfer instanceof TypeFilter, at);
            }
        });
        // all pairs were offered one kind and transfer: none has an object
        plain.forEach((target, pair) -> {
            Transfer only = pair.transfers.iterator().next();
            if (pair.kinds.size() == 1 && pair.transfers.size() == 1
                    && !(only instanceof Custom) && !pair.kinds.contains(FlowKind.OTHER)
                    && !other.containsKey(target) && !removedBefore()) {
                assertFalse(objects.contains(target), at);
            }
        });
        assertTrue(OutEdgeArrays.wellFormed((Object[]) field(source, "edges")), at);
        assertEquals(source.getOutDegree(), plain.size() + other.size(), at);
    }

    private boolean removedBefore() {
        Object dedup = field(source, "dedup");
        return dedup != null && !dedup.getClass().isArray();
    }

    /**
     * Pairs offered one kind and transfer, however often: the arrays, their
     * tags and the dedup tables are those without the option.
     */
    @ParameterizedTest
    @ValueSource(ints = {1, 2, 300})
    void pairsWithoutAConflictTakeWhatTheyTakeWithoutTheOption(int tags) {
        Pointer plain = TestElements.pointer(5001);
        PointerFlowGraph off = new PointerFlowGraph(null, false, null);
        Random random = new Random(1);
        for (int i = 0; i < 3000; i++) {
            int target = random.nextInt(targets.length);
            int tag = target % tags;
            FlowKind kind = KINDS[tag % KINDS.length];
            Transfer transfer = tag < KINDS.length ? ID : filters[tag / KINDS.length];
            PointerFlowEdge with = offer(kind, target, transfer);
            PointerFlowEdge without = off.addEdge(
                    new PointerFlowEdge(kind, plain, targets[target]), transfer);
            assertEquals(without != null, with != null);
            if (i % 50 == 0 || i == 2999) {
                Object[] slots = (Object[]) field(source, "edges");
                Object[] plainSlots = (Object[]) field(plain, "edges");
                assertEquals(plainSlots.length, slots.length);
                for (int s = 1; s < slots.length; s++) {
                    // a target or a tag, the same one
                    assertSame(plainSlots[s], slots[s]);
                }
                assertEquals(OutEdgeArrays.codes(plainSlots) == null,
                        OutEdgeArrays.codes(slots) == null);
                assertEquals(tableLength(plain), tableLength(source));
            }
        }
    }

    private static String tableLength(Pointer pointer) {
        Object table = field(pointer, "dedup");
        return table == null ? "none" : table.getClass() + " " + Array.getLength(table);
    }

    /** The verify mode sees a transfer that was not applied, and a kind. */
    @Test
    void theVerifierThrowsAtAMissingObject() {
        CSObj[] objs = TestElements.objects(2);
        PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));
        TransferUnionVerifier verifier = new TransferUnionVerifier();
        PointerFlowGraph graph = new PointerFlowGraph(null, true, verifier);
        assertNotNull(graph.addEdge(new PointerFlowEdge(FlowKind.CAST, source, targets[0]),
                new Custom(1)));
        assertNotNull(graph.addEdge(new PointerFlowEdge(FlowKind.RETURN, source, targets[0]), ID));
        verify(verifier);
        assertEquals("pairs=1 checked=1 unchecked=1 united=1", verifier.line());
        PointsToSet set = factory.make();
        set.addObject(objs[1]);
        source.setPointsToSet(set);
        assertThrows(AnalysisException.class, () -> verify(verifier));
        targets[0].addFilter(o -> o != objs[1]);
        verify(verifier);
        Pointer held = targets[1];
        graph.addEdge(new PointerFlowEdge(FlowKind.CAST, source, held), ID);
        assertNull(graph.addEdge(new PointerFlowEdge(FlowKind.RETURN, source, held), ID));
        assertThrows(AnalysisException.class, () -> verify(verifier));
        held.setPointsToSet(set);
        verify(verifier);
        source.removeEdgesIf(edge -> edge.target() == held);
        assertThrows(AnalysisException.class, () -> verify(verifier));
    }

    private void verify(TransferUnionVerifier verifier) {
        verifier.verify(Stream.of(source));
    }

    /** An edge of a source that was offered nothing is seen too. */
    @Test
    void theVerifierWalksEveryPointer() {
        TransferUnionVerifier verifier = new TransferUnionVerifier();
        offer(FlowKind.CAST, 0, ID);
        assertThrows(AnalysisException.class, () -> verify(verifier));
        verifier.offered(edge(FlowKind.CAST, 0), ID);
        verify(verifier);
        targets[1].addEdge(new PointerFlowEdge(FlowKind.CAST, targets[1], targets[2]), ID);
        assertThrows(AnalysisException.class,
                () -> verifier.verify(Stream.of(source, targets[1])));
    }

    private PointerFlowEdge edge(FlowKind kind, int target) {
        return new PointerFlowEdge(kind, source, targets[target]);
    }

    /** What is stored must be what was offered, the first offer included. */
    @Test
    void theVerifierThrowsAtAnotherUnion() {
        // a lost first filter
        assertVerifierThrows("lost", v -> {
            v.offered(edge(FlowKind.CAST, 0), filters[0]);
            v.offered(edge(FlowKind.CAST, 0), filters[1]);
        }, () -> offer(FlowKind.CAST, 0, filters[1]));
        // a custom transfer is not covered by Identity
        assertVerifierThrows("lost", v -> {
            v.offered(edge(FlowKind.CAST, 1), ID);
            v.offered(edge(FlowKind.CAST, 1), new Custom(1));
        }, () -> offer(FlowKind.CAST, 1, ID));
        assertVerifierThrows("lost", v -> {
            v.offered(new Other(source, targets[2]), new Custom(1));
            v.offered(new Other(source, targets[2]), new Custom(2));
        }, () -> offerOther(2, new Custom(1)));
        assertVerifierThrows("no edge",
                v -> v.offered(edge(FlowKind.CAST, 3), ID), () -> { });
        assertVerifierThrows("a transfer that was not offered",
                v -> v.offered(edge(FlowKind.CAST, 4), filters[0]),
                () -> offer(FlowKind.CAST, 4, ID));
        assertVerifierThrows("kinds",
                v -> v.offered(edge(FlowKind.CAST, 5), ID),
                () -> {
                    offer(FlowKind.CAST, 5, ID);
                    offer(FlowKind.RETURN, 5, ID);
                });
        assertVerifierThrows("kinds", v -> {
            v.offered(edge(FlowKind.CAST, 6), ID);
            v.offered(edge(FlowKind.RETURN, 6), ID);
        }, () -> offer(FlowKind.CAST, 6, ID));
        assertVerifierThrows("was not offered",
                v -> v.offered(edge(FlowKind.CAST, 7), ID),
                () -> {
                    offer(FlowKind.CAST, 7, ID);
                    offer(FlowKind.CAST, 8, ID);
                });
    }

    private void assertVerifierThrows(String message, Consumer<TransferUnionVerifier> offers,
                                      Runnable stores) {
        source.removeEdgesIf(edge -> true);
        TransferUnionVerifier verifier = new TransferUnionVerifier();
        offers.accept(verifier);
        stores.run();
        String thrown = assertThrows(AnalysisException.class, () -> verify(verifier)).getMessage();
        assertTrue(thrown.contains(message), thrown);
    }

    /** A plain edge of the kind OTHER joins its pair as any other does. */
    @ParameterizedTest
    @ValueSource(ints = {0, 20, 300})
    void aPlainOtherEdgeIsCoveredAndComesFirst(int more) {
        offer(FlowKind.RETURN, 0, ID);
        offerOther(1, new Custom(1));
        fill(more);
        assertNull(offer(FlowKind.OTHER, 0, filters[0]));
        assertEquals(Set.of(ID), onlyEdgeTo(0).getTransfers());
        assertEquals(Set.of(FlowKind.RETURN, FlowKind.OTHER), onlyEdgeTo(0).kinds());
        assertNotNull(offer(FlowKind.OTHER, 1, ID));
        assertSame(PointerFlowEdge.class, edgesTo(1).get(0).getClass());
        assertNotNull(offer(FlowKind.OTHER, 2, filters[0]));
        assertNull(offer(FlowKind.OTHER, 2, filters[0]));
        assertNotNull(offer(FlowKind.CAST, 2, ID));
        assertEquals(4 + more, source.getOutDegree());
        assertTrue(OutEdgeArrays.wellFormed((Object[]) field(source, "edges")));
        // the dedup table knows the target
        assertNotNull(offer(FlowKind.OTHER, 3, ID));
        fill(more);
        assertNull(offer(FlowKind.RETURN, 3, ID));
        assertEquals(5 + more, source.getOutDegree());
    }

    /** A plugin's edge of the kind OTHER that is no OtherEdge keeps its kinds. */
    @Test
    void aPluginsClassTakesTheKindOtherToo() {
        pfg.addEdge(new Special(FlowKind.CAST, source, targets[0]), ID);
        assertNull(pfg.addEdge(new Special(FlowKind.OTHER, source, targets[0]), ID));
        assertEquals(Set.of(FlowKind.CAST, FlowKind.OTHER), onlyEdgeTo(0).kinds());
    }
}
