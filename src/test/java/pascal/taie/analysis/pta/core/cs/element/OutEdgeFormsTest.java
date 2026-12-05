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
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.solver.Identity;
import pascal.taie.analysis.pta.core.solver.OtherEdge;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.core.solver.TypeFilter;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.HybridHashSet;

import java.io.IOException;
import java.io.InputStream;
import java.lang.reflect.Array;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.lang.reflect.Proxy;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.List;
import java.util.Random;
import java.util.function.Predicate;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The out-edge forms of {@link AbstractPointer} (paired, split with one tag,
 * split with tag codes) behave as the one form of {@link OldAbstractPointer}:
 * every operation returns the same, every reader sees the same edges in the
 * same order, and the same objects have a drawn identity hash code after
 * each operation.
 */
class OutEdgeFormsTest {

    private static final int FILTERS = 30;

    private static final int CUSTOMS = 12;

    /**
     * The flow kinds but {@link FlowKind#OTHER}. An edge of the kind OTHER
     * may be stored without an object as well, but unlike these the old
     * class keeps an object for it: see {@link #randomOtherEdgesMatchTheOldClass}.
     */
    private static final FlowKind[] KINDS = List.of(FlowKind.values()).stream()
            .filter(kind -> kind != FlowKind.OTHER).toArray(FlowKind[]::new);

    private static final class NewPointer extends AbstractPointer {
        NewPointer(int index) {
            super(index);
        }

        @Override
        public String toString() {
            return "new"; // no identity hash code in an exception message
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

    private static final class Other extends OtherEdge {
        Other(Pointer source, Pointer target) {
            super(source, target);
        }
    }

    /**
     * A type with an identity hash code, which hashing a {@link TypeFilter}
     * or an {@link TypeFilter.EdgeTag} draws.
     */
    private record TypeOf(int id, Object identity) implements Type {
        @Override
        public String getName() {
            return "T" + id;
        }

        @Override
        public boolean equals(Object o) {
            return this == o;
        }

        @Override
        public int hashCode() {
            return System.identityHashCode(identity);
        }
    }

    /**
     * A transfer with an identity hash code.
     */
    private static final class Custom implements Transfer {
        private final int id;

        Custom(int id) {
            this.id = id;
        }

        @Override
        public PointsToSet apply(PointerFlowEdge edge, PointsToSet input) {
            return input;
        }
    }

    /**
     * Tells whether the identity hash code of an object was drawn, without
     * drawing it: HotSpot keeps a drawn code in the header word of an
     * unlocked object. The position of the code in the word is found by an
     * object of a known code.
     */
    private static final class IdentityHashes {

        private static final Object UNSAFE;

        private static final Method GET_LONG;

        private static final int SHIFT;

        static {
            try {
                Class<?> type = Class.forName("sun.misc.Unsafe");
                Field field = type.getDeclaredField("theUnsafe");
                field.setAccessible(true);
                UNSAFE = field.get(null);
                GET_LONG = type.getMethod("getLong", Object.class, long.class);
            } catch (ReflectiveOperationException e) {
                throw new ExceptionInInitializerError(e);
            }
            Object o = new Object();
            int code = System.identityHashCode(o);
            int shift = 0;
            while (codeAt(o, shift) != code) {
                ++shift;
            }
            SHIFT = shift;
        }

        private static int codeAt(Object o, int shift) {
            try {
                return (int) ((long) GET_LONG.invoke(UNSAFE, o, 0L) >>> shift) & Integer.MAX_VALUE;
            } catch (ReflectiveOperationException e) {
                throw new IllegalStateException(e);
            }
        }

        static boolean isDrawn(Object o) {
            return codeAt(o, SHIFT) != 0;
        }
    }

    @Test
    void theProbeSeesADrawnCode() {
        Object o = new Object();
        assertFalse(IdentityHashes.isDrawn(o));
        System.identityHashCode(o);
        assertTrue(IdentityHashes.isDrawn(o));
    }

    /**
     * One source, of the new or of the old class, with its own targets,
     * types and transfers.
     */
    private static final class World {

        final Pointer source;

        final Pointer[] targets;

        /**
         * {@link Identity}, the type filters, then the custom transfers.
         */
        final List<Transfer> transfers = new ArrayList<>();

        /**
         * The holders of the identity hash codes of types and transfers.
         */
        final List<Object> hashed = new ArrayList<>();

        World(boolean old, int targetCount) {
            source = old ? new OldPointer(targetCount) : new NewPointer(targetCount);
            targets = new Pointer[targetCount];
            for (int i = 0; i < targetCount; i++) {
                targets[i] = TestElements.pointer(i);
            }
            transfers.add(Identity.get());
            Object manager = Proxy.newProxyInstance(getClass().getClassLoader(),
                    new Class<?>[]{CSManager.class}, (proxy, method, args) -> null);
            Solver solver = (Solver) Proxy.newProxyInstance(getClass().getClassLoader(),
                    new Class<?>[]{Solver.class}, (proxy, method, args) ->
                            method.getName().equals("getCSManager") ? manager : null);
            TypeOf type = null;
            for (int i = 0; i < FILTERS; i++) {
                Object identity = new Object();
                hashed.add(identity);
                // every second filter equals the one before it
                TypeOf own = i % 2 == 0 ? new TypeOf(i, identity) : type;
                transfers.add(new TypeFilter(own, solver));
                type = own;
            }
            for (int i = 0; i < CUSTOMS; i++) {
                Custom custom = new Custom(i);
                hashed.add(custom);
                transfers.add(custom);
            }
        }

        /**
         * @return an edge of the shape: 0 a plain edge, 1 a subclass of
         * kind OTHER.
         */
        PointerFlowEdge edge(int shape, FlowKind kind, int target) {
            return shape == 0 ? new PointerFlowEdge(kind, source, targets[target])
                    : new Other(source, targets[target]);
        }

        int transferId(Transfer transfer) {
            for (int i = 0; i < transfers.size(); i++) {
                if (transfers.get(i) == transfer) {
                    return i;
                }
            }
            throw new AssertionError("unknown transfer");
        }

        /**
         * @return the class, kind, target and transfers of the edge.
         */
        List<Object> describe(PointerFlowEdge edge) {
            if (edge == null) {
                return List.of();
            }
            assertSame(source, edge.source());
            assertSame(targets[edge.target().getIndex()], edge.target());
            List<Object> d = new ArrayList<>();
            d.add(edge.getClass());
            d.add(edge.kind());
            d.add(edge.target().getIndex());
            List<Integer> ids = new ArrayList<>();
            edge.forEachTransfer(t -> ids.add(transferId(t)));
            sortIfHashed(ids);
            d.addAll(ids);
            return d;
        }

        List<Object> outEdges() {
            List<Object> all = new ArrayList<>();
            source.getOutEdges().forEach(edge -> all.add(describe(edge)));
            return all;
        }

        /**
         * @return the target and transfers of each out edge, read by
         * position; an edge object's transfers also through
         * {@link PointerFlowEdge#allTransfersMatch}, checked against them
         */
        List<Object> outEdgesByPosition() {
            List<Object> all = new ArrayList<>();
            for (int entry = 0; entry < source.getOutDegree(); entry++) {
                PointerFlowEdge edge = source.outEdgeObjectAt(entry);
                Pointer target = source.outTargetAt(entry);
                List<Integer> ids = new ArrayList<>();
                if (edge != null) {
                    assertSame(edge.target(), target);
                    edge.forEachTransfer(t -> ids.add(transferId(t)));
                    for (int mod = 1; mod <= 3; mod++) {
                        int m = mod;
                        assertEquals(!ids.isEmpty() && ids.stream().allMatch(i -> i % m == 0),
                                edge.allTransfersMatch(t -> transferId(t) % m == 0),
                                "allTransfersMatch of " + ids + " mod " + m);
                    }
                } else {
                    ids.add(transferId(source.outTransferAt(entry)));
                }
                sortIfHashed(ids);
                List<Object> d = new ArrayList<>();
                d.add(target.getIndex());
                d.addAll(ids);
                all.add(d);
            }
            return all;
        }

        /**
         * @return {@link #outEdges()} without the class and kind of each
         */
        List<Object> outEdgesWithoutKinds() {
            List<Object> all = new ArrayList<>();
            for (Object d : outEdges()) {
                List<?> described = (List<?>) d;
                all.add(new ArrayList<>(described.subList(2, described.size())));
            }
            return all;
        }

        List<Object> outTransfers() {
            List<Object> all = new ArrayList<>();
            source.forEachOutTransfer((edge, target, transfer) -> {
                assertSame(targets[target.getIndex()], target);
                all.add(edge != null);
                all.add(target.getIndex());
                all.add(transferId(transfer));
            });
            return all;
        }

        BitSet draws(List<?> objects) {
            BitSet drawn = new BitSet();
            for (int i = 0; i < objects.size(); i++) {
                drawn.set(i, IdentityHashes.isDrawn(objects.get(i)));
            }
            return drawn;
        }
    }

    /**
     * The new and the old world, under the same operations.
     */
    private static final class Model {

        final World actual;

        final World expected;

        private final BitSet kindDraws;

        Model(int targets) {
            actual = new World(false, targets);
            expected = new World(true, targets);
            kindDraws = actual.draws(List.of(FlowKind.values()));
        }

        void assertSameDraws(String at) {
            assertEquals(expected.draws(expected.hashed), actual.draws(actual.hashed), at);
        }

        void assertSame(String at) {
            assertEquals(expected.source.getOutDegree(), actual.source.getOutDegree(), at);
            assertEquals(expected.outTransfers(), actual.outTransfers(), at);
            assertEquals(expected.outEdges(), actual.outEdges(), at);
            assertEquals(new BitSet(), actual.draws(List.of(actual.targets)), at);
            assertEquals(new BitSet(), expected.draws(List.of(expected.targets)), at);
            assertEquals(kindDraws, actual.draws(List.of(FlowKind.values())), at);
            assertFalse(IdentityHashes.isDrawn(actual.source), at);
            assertSameDraws(at);
            assertEquals(entries(oldField(expected.source, "dedup")),
                    entries(field(actual.source, "dedup")), at);
            Object[] slots = slots();
            if (slots != null && slots.length != 0) {
                assertTrue(OutEdgeArrays.wellFormed(slots), at);
            }
        }

        /**
         * @return the edge the new pointer returned, or null.
         */
        PointerFlowEdge add(int shape, FlowKind kind, int target, int transfer, String at) {
            PointerFlowEdge passed = actual.edge(shape, kind, target);
            PointerFlowEdge oldPassed = expected.edge(shape, kind, target);
            PointerFlowEdge got = actual.source.addEdge(passed, actual.transfers.get(transfer));
            PointerFlowEdge want =
                    expected.source.addEdge(oldPassed, expected.transfers.get(transfer));
            assertEquals(expected.describe(want), actual.describe(got), at);
            assertEquals(want == oldPassed, got == passed, at);
            return got;
        }

        /**
         * Adds an edge without a transfer, then a transfer to the edge that
         * was returned.
         */
        void addPlain(int shape, FlowKind kind, int target, int transfer, String at) {
            PointerFlowEdge passed = actual.edge(shape, kind, target);
            PointerFlowEdge oldPassed = expected.edge(shape, kind, target);
            PointerFlowEdge got = actual.source.addEdge(passed);
            PointerFlowEdge want = expected.source.addEdge(oldPassed);
            assertEquals(expected.describe(want), actual.describe(got), at);
            assertEquals(want == oldPassed, got == passed, at);
            if (want != null && transfer >= 0) {
                assertEquals(want.addTransfer(expected.transfers.get(transfer)),
                        got.addTransfer(actual.transfers.get(transfer)), at);
                assertEquals(expected.describe(want), actual.describe(got), at);
            }
        }

        void removeIf(Predicate<PointerFlowEdge> filter) {
            List<Object> want = new ArrayList<>();
            List<Object> got = new ArrayList<>();
            expected.source.removeEdgesIf(e -> {
                want.add(expected.describe(e));
                return filter.test(e);
            });
            actual.source.removeEdgesIf(e -> {
                got.add(actual.describe(e));
                return filter.test(e);
            });
            assertEquals(want, got);
        }

        Object[] slots() {
            return OutEdgeFormsTest.slots(actual.source);
        }
    }

    private static Object field(Pointer pointer, String name) {
        if (name.equals("dedup")) {
            return OutEdgeArrays.dedup(pointer);
        }
        try {
            Field field = AbstractPointer.class.getDeclaredField(name);
            field.setAccessible(true);
            return field.get(pointer);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    private static Object[] slots(Pointer pointer) {
        return (Object[]) field(pointer, "edges");
    }

    /**
     * @return the entry numbers in the dedup table (the first entry of each
     * target), or null if the dedup state is no table.
     */
    static BitSet entries(Object table) {
        if (table == null || !table.getClass().isArray()) {
            return null;
        }
        BitSet entries = new BitSet();
        for (int i = 0; i < Array.getLength(table); i++) {
            entries.set(table instanceof byte[] bytes ? bytes[i] & 0xFF
                    : table instanceof char[] chars ? chars[i] : ((int[]) table)[i]);
        }
        return entries;
    }

    private static byte[] codes(Object[] slots) {
        return OutEdgeArrays.codes(slots);
    }

    /**
     * The tags of the edges a random run adds.
     */
    enum Tags {
        ONE_KIND, ONE_FILTER, FEW, HUNDREDS, OBJECTS;

        FlowKind kind(Random random) {
            return switch (this) {
                case ONE_KIND, ONE_FILTER, OBJECTS -> FlowKind.ARRAY_LOAD;
                case FEW -> KINDS[random.nextInt(2)];
                case HUNDREDS -> KINDS[random.nextInt(KINDS.length)];
            };
        }

        int transfer(Random random) {
            return switch (this) {
                case ONE_KIND -> 0;
                case ONE_FILTER -> 1;
                case FEW -> random.nextInt(3);
                case HUNDREDS -> random.nextInt(1 + FILTERS);
                case OBJECTS -> 1 + FILTERS + random.nextInt(CUSTOMS);
            };
        }
    }

    /**
     * The targets and transfers of a walk, without whether an edge object
     * was given: the old class keeps an object per edge of the kind OTHER.
     */
    private static List<List<Integer>> walked(World world) {
        List<Integer> targets = new ArrayList<>();
        List<List<Integer>> transfers = new ArrayList<>();
        world.source.forEachOutTransfer((edge, target, transfer) -> {
            assertTrue(edge != null || transfer == Identity.INSTANCE
                    || transfer.getClass() == TypeFilter.class);
            int last = targets.size() - 1;
            if (last < 0 || targets.get(last) != target.getIndex()) {
                targets.add(target.getIndex());
                transfers.add(new ArrayList<>());
            }
            transfers.get(transfers.size() - 1).add(world.transferId(transfer));
        });
        transfers.forEach(OutEdgeFormsTest::sortIfHashed);
        transfers.add(targets);
        return transfers;
    }

    /**
     * Sorts the transfers of one edge if it may hold them in a hash set:
     * that reads them in the order of their identity hash codes, and each
     * world has its own objects.
     */
    private static void sortIfHashed(List<Integer> transfers) {
        if (transfers.size() >= new HybridHashSet<>().getThreshold()) {
            transfers.sort(null);
        }
    }

    private static void assertSameEdges(Model model, String at) {
        World actual = model.actual;
        World expected = model.expected;
        assertEquals(expected.source.getOutDegree(), actual.source.getOutDegree(), at);
        assertEquals(expected.outEdges(), actual.outEdges(), at);
        assertEquals(actual.outEdgesWithoutKinds(), actual.outEdgesByPosition(), at);
        assertEquals(walked(expected), walked(actual), at);
        assertEquals(new BitSet(), actual.draws(List.of(actual.targets)), at);
        assertEquals(model.kindDraws, actual.draws(List.of(FlowKind.values())), at);
        assertFalse(IdentityHashes.isDrawn(actual.source), at);
        assertEquals(entries(oldField(expected.source, "dedup")),
                entries(field(actual.source, "dedup")), at);
        assertEquals(isEverAdded(oldField(expected.source, "dedup")),
                isEverAdded(field(actual.source, "dedup")), at);
        assertEquals(List.copyOf(expected.source.getFilters()),
                List.copyOf(actual.source.getFilters()), at);
        Object[] slots = model.slots();
        assertTrue(slots == null || OutEdgeArrays.wellFormed(slots), at);
    }

    /**
     * @return whether the dedup state is the one after a removal.
     */
    static boolean isEverAdded(Object dedup) {
        return dedup != null && dedup.getClass().getSimpleName().equals("EverAdded");
    }

    /**
     * A filter of a pointer, equal to the others of its id.
     */
    private record PointerFilter(int id) implements Predicate<CSObj> {
        @Override
        public boolean test(CSObj obj) {
            return true;
        }
    }

    /**
     * Edges of the kind OTHER with the transfers {@link Identity} and
     * {@link TypeFilter}, which are now stored without an object, among
     * other kinds, subclasses, custom transfers, removals and, in most runs,
     * filters added to the pointer at random steps.
     */
    @Test
    void randomOtherEdgesMatchTheOldClass() {
        boolean uniform = false;
        boolean column = false;
        boolean filteredTable = false;
        boolean filteredEverAdded = false;
        for (int seed = 0; seed < 200; seed++) {
            Random random = new Random(seed);
            // apart, so that the filters leave the other choices as they are
            Random filterRandom = new Random(~seed);
            int targets = new int[]{20, 250, 400, 1_000}[seed % 4];
            int transfers = new int[]{1, 2, 4, 1 + FILTERS}[seed / 4 % 4];
            int mixed = seed / 16 % 3;
            boolean removes = seed % 3 == 2;
            Model model = new Model(targets);
            for (int step = 0; step < targets * 3; step++) {
                String at = "seed " + seed + " step " + step;
                int op = random.nextInt(1_000);
                int target = random.nextInt(targets);
                int transfer = random.nextInt(transfers);
                FlowKind kind = mixed > 0 && random.nextInt(8) < mixed
                        ? KINDS[random.nextInt(KINDS.length)] : FlowKind.OTHER;
                if (mixed > 0 && op < 20) {
                    model.add(1, FlowKind.OTHER, target, transfer, at);
                } else if (mixed > 0 && op < 40) {
                    model.add(0, kind, target, 1 + FILTERS + random.nextInt(CUSTOMS), at);
                } else if (mixed > 0 && op < 60) {
                    model.addPlain(0, kind, target, random.nextInt(transfers + 1) - 1, at);
                } else if (removes && op < 65 && step > targets / 2) {
                    int mod = 2 + random.nextInt(20);
                    model.removeIf(e -> e.target().getIndex() % mod == 1);
                } else {
                    model.add(0, kind, target, transfer, at);
                }
                if (seed % 5 != 0 && filterRandom.nextInt(40) == 0) {
                    PointerFilter filter = new PointerFilter(filterRandom.nextInt(20));
                    model.expected.source.addFilter(filter);
                    model.actual.source.addFilter(filter);
                }
                model.assertSameDraws(at);
                if (step % 61 == 0) {
                    assertSameEdges(model, at);
                    Object[] slots = model.slots();
                    boolean split = OutEdgeArray.isSplit(slots);
                    uniform |= split && slots[0] == FlowKind.OTHER;
                    column |= split && codes(slots) != null;
                    if (!model.actual.source.getFilters().isEmpty()) {
                        Object dedup = field(model.actual.source, "dedup");
                        filteredTable |= entries(dedup) != null;
                        filteredEverAdded |= isEverAdded(dedup);
                    }
                }
            }
            assertSameEdges(model, "seed " + seed);
        }
        assertTrue(uniform, "one tag");
        assertTrue(column, "codes");
        assertTrue(filteredTable, "filters and a table");
        assertTrue(filteredEverAdded, "filters after a removal");
    }

    /**
     * An edge of the kind OTHER takes no object until it has a second,
     * unequal transfer; then one object in its place keeps both.
     */
    @Test
    void anOtherEdgeGetsAnObjectWithItsSecondTransfer() {
        for (int targets : new int[]{3, 300}) {
            for (int first : new int[]{0, 1}) {
                Model model = new Model(targets);
                for (int i = 0; i < targets; i++) {
                    model.add(0, FlowKind.OTHER, i, first, "entry " + i);
                }
                Object[] slots = model.slots();
                boolean split = OutEdgeArray.isSplit(slots);
                assertEquals(targets == 300, split);
                assertSame(model.actual.targets[1], OutEdgeArray.get(slots, 1));
                assertSame(first == 0 ? FlowKind.OTHER
                                : ((TypeFilter) model.actual.transfers.get(1))
                                .edgeTag(FlowKind.OTHER),
                        OutEdgeArray.tag(slots, split, 1));
                // the same transfer again, or (filter 2) one equal to filter 1
                assertNull(model.add(0, FlowKind.OTHER, 1, first, "again"));
                if (first == 1) {
                    assertNull(model.add(0, FlowKind.OTHER, 1, 2, "equal filter"));
                }
                assertSame(model.actual.targets[1], OutEdgeArray.get(model.slots(), 1));
                PointerFlowEdge holder = model.add(0, FlowKind.OTHER, 1, 3, "second transfer");
                assertSame(holder, OutEdgeArray.get(model.slots(), 1));
                assertNull(model.add(0, FlowKind.OTHER, 1, 3, "second transfer again"));
                assertSame(holder, model.add(0, FlowKind.OTHER, 1, 5, "third transfer"));
                assertSame(model.actual.targets[0], OutEdgeArray.get(model.slots(), 0));
                assertSameEdges(model, targets + " targets, transfer " + first);
            }
        }
    }

    /**
     * A split array of edge objects only, then one of the kind OTHER.
     */
    @Test
    void aSplitArrayOfObjectsTakesAnOtherEdge() {
        Model model = new Model(400);
        for (int i = 0; i < 300; i++) {
            model.add(1, FlowKind.OTHER, i, 0, "object " + i);
        }
        assertTrue(OutEdgeArray.isSplit(model.slots()));
        assertSameEdges(model, "objects");
        model.add(0, FlowKind.OTHER, 300, 0, "other");
        assertTrue(OutEdgeArray.isSplit(model.slots()));
        assertSame(FlowKind.OTHER, model.slots()[0]);
        assertSameEdges(model, "other");
        model.add(0, FlowKind.CAST, 301, 1, "second tag");
        assertNotNull(codes(model.slots()));
        assertSameEdges(model, "second tag");
    }

    @ParameterizedTest
    @EnumSource(Tags.class)
    void randomOperationsMatchTheOldClass(Tags tags) {
        boolean uniform = false;
        boolean column = false;
        boolean largePaired = false;
        for (int seed = 0; seed < 200; seed++) {
            Random random = new Random(seed);
            int targets = new int[]{30, 250, 270, 600, 1500}[seed % 5];
            int steps = targets * 3;
            Model model = new Model(targets);
            // objects and OTHER edges among the edges without objects, or none
            int mixed = seed % 3;
            boolean removes = seed % 2 == 1;
            Tags now = tags;
            for (int step = 0; step < steps; step++) {
                String at = tags + " seed " + seed + " step " + step;
                if (step == targets / 3 && seed % 4 == 3) {
                    now = Tags.HUNDREDS;
                }
                int op = random.nextInt(1000);
                int target = random.nextInt(targets);
                int shape = random.nextInt(20) < mixed ? 1 : 0;
                if (mixed > 0 && op < 40) {
                    model.addPlain(shape, random.nextBoolean() ? FlowKind.OTHER : now.kind(random),
                            target, random.nextInt(1 + FILTERS + CUSTOMS + 1) - 1, at);
                } else if (mixed > 0 && op < 60) {
                    // a custom transfer: stored as an object
                    model.add(shape, random.nextBoolean() ? FlowKind.OTHER : now.kind(random),
                            target, 1 + FILTERS + random.nextInt(CUSTOMS), at);
                } else if (removes && op < 63 && step > targets / 2) {
                    int mod = 2 + random.nextInt(60);
                    int rest = random.nextInt(mod);
                    switch (random.nextInt(4)) {
                        case 0 -> model.removeIf(e -> e.kind().ordinal() % mod == rest);
                        case 1 -> model.removeIf(e -> e.kind() == FlowKind.OTHER);
                        case 2 -> model.removeIf(e -> false);
                        default -> model.removeIf(e -> e.target().getIndex() % mod == rest);
                    }
                    model.assertSame(at);
                } else {
                    model.add(shape, now.kind(random), target, now.transfer(random), at);
                }
                model.assertSameDraws(at);
                if (step % 97 == 0) {
                    model.assertSame(at);
                    Object[] slots = model.slots();
                    boolean split = OutEdgeArray.isSplit(slots);
                    uniform |= split && codes(slots) == null;
                    column |= split && codes(slots) != null;
                    largePaired |= !split && slots.length > 2 * OutEdgeArray.MAX_PAIRED;
                }
            }
            model.assertSame(tags + " seed " + seed);
            if (seed % 5 == 4) {
                model.removeIf(e -> true);
                model.assertSame("emptied");
                for (int i = 0; i < 300; i++) {
                    int target = random.nextInt(targets);
                    model.add(0, now.kind(random), target, now.transfer(random), "after emptied");
                    model.add(1, FlowKind.OTHER, target, 0, "after emptied");
                }
                model.assertSame("after emptied");
            }
            assertReleaseMatches(model);
        }
        assertEquals(tags != Tags.FEW && tags != Tags.HUNDREDS, uniform, "one tag");
        assertTrue(column, "codes");
        assertTrue(largePaired, "too many tags for codes");
    }

    private static void assertReleaseMatches(Model model) {
        Pointer source = model.actual.source;
        source.releaseEdgeDedup();
        model.expected.source.releaseEdgeDedup();
        model.assertSame("dedup released");
        assertThrows(IllegalStateException.class,
                () -> source.addEdge(model.actual.edge(0, KINDS[0], 0)));
        assertThrows(IllegalStateException.class,
                () -> source.addEdge(model.actual.edge(1, FlowKind.OTHER, 0), Identity.get()));
        model.removeIf(e -> e.target().getIndex() % 7 == 3);
        model.assertSame("removed after the release");
        source.releaseOutEdges();
        assertThrows(IllegalStateException.class, source::getOutEdges);
        assertThrows(IllegalStateException.class, source::getOutDegree);
        assertThrows(IllegalStateException.class, () -> source.removeEdgesIf(e -> false));
        assertThrows(IllegalStateException.class,
                () -> source.forEachOutTransfer((e, t, transfer) -> { }));
        assertThrows(IllegalStateException.class,
                () -> source.addEdge(model.actual.edge(0, KINDS[0], 0)));
    }

    /**
     * Duplicates of the first, the last and a middle target after every
     * addition up to 600, and around every size where a table, an array or
     * an entry number changes its form beyond.
     */
    @ParameterizedTest
    @EnumSource(value = Tags.class, names = {"ONE_KIND", "FEW", "OBJECTS"})
    void everyBoundaryMatchesTheOldClass(Tags tags) {
        Random random = new Random(1);
        int count = 70_000;
        Model model = new Model(count);
        for (int i = 0; i < count; i++) {
            String at = tags + " entry " + i;
            model.add(0, tags.kind(random), i, tags.transfer(random), at);
            if (i < 600 || i >= 61_400 && i < 61_500 || i >= 65_500 && i < 65_600) {
                for (int target : new int[]{0, i / 2, i}) {
                    assertNull(model.add(0, FlowKind.CAST, target, 1, at));
                }
                if (i + 1 < count) {
                    // not there yet
                    assertFalse(OutEdgeIndex.contains(field(model.actual.source, "dedup"),
                            model.slots(), i + 1), at);
                }
                assertEquals(i + 1, model.actual.source.getOutDegree(), at);
            }
            if (i < 600 && i % 8 == 0 || i == 61_448 || i == 65_534 || i == 65_535) {
                model.assertSame(at);
            }
        }
        model.assertSame(tags + " all");
        int[] entries = (int[]) field(model.actual.source, "dedup");
        assertTrue(OutEdgeIndex.capacity(entries) >= count);
        assertNull(model.add(0, FlowKind.CAST, count - 1, 1, "duplicate"));
        // the OTHER edge makes an object of the stored edge at its place
        model.addPlain(0, FlowKind.OTHER, 40_000, 2, "other");
        model.addPlain(1, FlowKind.OTHER, 69_999, 2, "other");
        model.removeIf(e -> e.target().getIndex() % 3 == 0);
        model.assertSame(tags + " removed");
        assertReleaseMatches(model);
    }

    /**
     * A reader that adds edges with a new tag to the pointer it reads sees
     * each entry with its own tag.
     */
    @Test
    void aTagAddedWhileReadingLeavesTheTagsOfTheOthers() {
        Model model = new Model(400);
        for (int i = 0; i < 300; i++) {
            model.add(0, FlowKind.ARRAY_LOAD, i, 0, "entry " + i);
        }
        Object[] slots = model.slots();
        assertTrue(OutEdgeArray.used(slots) < OutEdgeArray.capacity(slots));
        List<Integer> seen = new ArrayList<>();
        World world = model.actual;
        world.source.forEachOutTransfer((edge, target, transfer) -> {
            if (target.getIndex() == 0) {
                world.source.addEdge(world.edge(0, FlowKind.CAST, 300), world.transfers.get(5));
            }
            assertEquals(target.getIndex() < 300 ? 0 : 5, world.transferId(transfer));
            seen.add(target.getIndex());
        });
        assertSame(slots, model.slots());
        assertEquals(301, seen.size());
    }

    @Test
    void arraysOfAtMost255EntriesArePairedAndGrowByHalf() {
        Model model = new Model(212);
        for (int i = 0; i < 212; i++) {
            Object[] before = model.slots();
            model.add(0, FlowKind.ARRAY_LOAD, i, 0, "entry " + i);
            Object[] slots = model.slots();
            if (i < 211) {
                assertFalse(OutEdgeArray.isSplit(slots));
                int length = before == null ? 2 : before.length == 2 * i
                        ? 2 * (i + Math.max(1, i / 2)) : before.length;
                assertEquals(length, slots.length, "entry " + i);
                Object[] old = oldField(model.expected.source, "edges") instanceof Object[] o
                        ? o : null;
                assertEquals(old.length, slots.length);
                Object table = oldField(model.expected.source, "dedup");
                Object now = field(model.actual.source, "dedup");
                assertEquals(table == null, now == null);
                if (now != null) {
                    assertTrue(Arrays.equals((byte[]) table, (byte[]) now));
                }
            } else {
                assertTrue(OutEdgeArray.isSplit(slots));
                assertSame(FlowKind.ARRAY_LOAD, slots[0]);
                assertSame(model.actual.targets[0], slots[1]);
                assertSame(model.actual.targets[211], slots[212]);
            }
        }
    }

    private static Object oldField(Pointer pointer, String name) {
        try {
            Field field = OldAbstractPointer.class.getDeclaredField(name);
            field.setAccessible(true);
            return field.get(pointer);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    /**
     * The number of edges at which the arrays of both classes are full, so
     * that the next addition replaces both.
     */
    private static final int FULL = 711;

    /**
     * @param tags 1 for one tag, 2 for a column, 300 for a paired array of
     *             many tags
     * @return a model of {@link #FULL} edges, the target of the last one
     * being {@code FULL - 1}.
     */
    private static Model full(int tags) {
        return full(tags, false);
    }

    /**
     * @param objectFirst whether the first entry is an edge object
     */
    private static Model full(int tags, boolean objectFirst) {
        Model model = new Model(FULL + 400);
        if (objectFirst) {
            model.add(1, FlowKind.OTHER, 0, 0, "object");
        }
        for (int i = objectFirst ? 1 : 0; i < FULL; i++) {
            int tag = i % tags;
            model.add(0, KINDS[tag % KINDS.length], i, tag / KINDS.length, "entry " + i);
        }
        Object[] slots = model.slots();
        assertEquals(tags <= 255, OutEdgeArray.isSplit(slots));
        assertEquals(tags == 2, codes(slots) != null);
        assertEquals(2 * FULL, ((Object[]) oldField(model.expected.source, "edges")).length);
        if (tags <= 255) {
            assertEquals(FULL, OutEdgeArray.capacity(slots));
        }
        return model;
    }

    /**
     * An action on the edges of a world, run during a walk.
     */
    private interface Change {
        void apply(World world);
    }

    /**
     * @return the edge object passed to the source.
     */
    private static PointerFlowEdge add(World world, int shape, FlowKind kind, int target,
                                       int transfer) {
        PointerFlowEdge edge = world.edge(shape, kind, target);
        world.source.addEdge(edge, world.transfers.get(transfer));
        return edge;
    }

    private static List<Object> walk(World world, Change change) {
        List<Object> seen = new ArrayList<>();
        world.source.forEachOutTransfer((edge, target, transfer) -> {
            if (seen.isEmpty()) {
                change.apply(world);
            }
            seen.add(edge != null);
            seen.add(target.getIndex());
            seen.add(world.transferId(transfer));
        });
        return seen;
    }

    private static void assertSameWalk(int tags, Change change) {
        Model model = full(tags);
        Object[] before = model.slots();
        List<Object> want = walk(model.expected, change);
        assertEquals(want, walk(model.actual, change), tags + " tags");
        assertEquals(3 * FULL, want.size());
        assertNotSame(before, model.slots(), "the array was replaced");
        model.assertSame(tags + " tags, after the walk");
        // the old array, had the walk kept it, is as it was
        assertTrue(OutEdgeArrays.wellFormed(before));
    }

    /**
     * The change comes at the callback for an edge object in the first
     * entry: the walk has not read the column yet, and must find the one
     * it started with.
     */
    @Test
    void aChangeBeforeTheFirstTagIsReadLeavesTheColumnOfTheArrayBeingRead() {
        List<Change> changes = List.of(
                w -> add(w, 0, KINDS[0], FULL, 0),
                w -> add(w, 0, KINDS[5], FULL, 3),
                w -> {
                    add(w, 0, KINDS[0], FULL, 0);
                    PointerFlowEdge edge = w.source.addEdge(w.edge(0, FlowKind.OTHER, 301));
                    edge.addTransfer(w.transfers.get(1 + FILTERS));
                },
                w -> {
                    add(w, 0, KINDS[0], FULL, 0);
                    w.source.removeEdgesIf(e -> e.target().getIndex() % 3 != 1);
                },
                w -> {
                    for (int i = 0; i < 300; i++) {
                        add(w, 0, KINDS[i % KINDS.length], FULL + i, i / KINDS.length);
                    }
                });
        for (int i = 0; i < changes.size(); i++) {
            Model model = full(2, true);
            Object[] before = model.slots();
            assertTrue(before[1] instanceof PointerFlowEdge);
            Object column = before[0];
            byte[] codes = codes(before).clone();
            List<Object> want = walk(model.expected, changes.get(i));
            assertEquals(want, walk(model.actual, changes.get(i)), "change " + i);
            assertEquals(3 * FULL, want.size());
            assertNotSame(before, model.slots(), "the array was replaced");
            assertSame(column, before[0]);
            assertArrayEquals(codes, codes(before));
            model.assertSame("change " + i);
        }
    }

    /**
     * An action that makes the array grow leaves the array being walked as
     * it was, also when it then changes an earlier or a later entry.
     */
    @ParameterizedTest
    @ValueSource(ints = {1, 2})
    void growthWhileReadingLeavesTheArrayBeingRead(int tags) {
        assertSameWalk(tags, w -> add(w, 0, KINDS[0], FULL, 0));
        // a tag that is new, in the grown array only
        assertSameWalk(tags, w -> add(w, 0, KINDS[5], FULL, 3));
        // an OTHER edge equal to the first, to a later and to the last entry
        for (int target : new int[]{0, 10, 301, FULL - 1}) {
            assertSameWalk(tags, w -> {
                add(w, 0, KINDS[0], FULL, 0);
                PointerFlowEdge edge = w.source.addEdge(w.edge(0, FlowKind.OTHER, target));
                edge.addTransfer(w.transfers.get(1 + FILTERS));
            });
        }
        // so many tags that the array becomes paired again
        assertSameWalk(tags, w -> {
            for (int i = 0; i < 300; i++) {
                add(w, 0, KINDS[i % KINDS.length], FULL + i, i / KINDS.length);
            }
        });
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 2})
    void aRemovalDuringAWalkOverAGrownArrayLeavesTheArrayBeingRead(int tags) {
        for (int mod : new int[]{2, 3, 7}) {
            assertSameWalk(tags, w -> {
                add(w, 0, KINDS[0], FULL, 0);
                w.source.removeEdgesIf(e -> e.target().getIndex() % mod == 1);
            });
        }
        assertSameWalk(tags, w -> {
            add(w, 0, KINDS[0], FULL, 0);
            w.source.removeEdgesIf(e -> true);
        });
    }

    /**
     * A filter that adds an edge beyond the capacity, and removes others.
     */
    @ParameterizedTest
    @ValueSource(ints = {1, 2})
    void aFilterThatAddsPastTheCapacityBehavesAsBefore(int tags) {
        for (int removed : new int[]{0, 3, 1_000}) {
            for (int newTag : new int[]{0, 40}) {
                Model model = full(tags);
                Change change = w -> {
                    int[] calls = {0};
                    w.source.removeEdgesIf(e -> {
                        if (calls[0]++ == 100) {
                            add(w, 0, KINDS[newTag % KINDS.length], FULL, newTag / KINDS.length);
                        }
                        return removed == 1_000 || e.target().getIndex() % 10 < removed;
                    });
                };
                change.apply(model.expected);
                change.apply(model.actual);
                model.assertSame(tags + " tags, removed " + removed);
                for (int i = 0; i < 40; i++) {
                    model.add(0, KINDS[0], FULL - 20 + i, 0, "after the filter " + i);
                }
                model.assertSame(tags + " tags, removed " + removed + ", added");
            }
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 2, 300})
    void aFilterThatThrowsLeavesALargeArrayUnchanged(int tags) {
        Model model = full(tags);
        Object[] before = model.slots().clone();
        Object table = field(model.actual.source, "dedup");
        for (World w : new World[]{model.expected, model.actual}) {
            int[] calls = {0};
            assertThrows(IllegalStateException.class, () -> w.source.removeEdgesIf(e -> {
                if (++calls[0] == 500) {
                    throw new IllegalStateException();
                }
                return true;
            }));
        }
        assertArrayEquals(before, model.slots());
        assertSame(table, field(model.actual.source, "dedup"));
        model.assertSame(tags + " tags, thrown");
    }

    /**
     * A filter that adds an edge for which the array has room, and one
     * that removes edges itself, at the last edge.
     */
    @ParameterizedTest
    @ValueSource(ints = {1, 2, 300})
    void aFilterThatReentersALargeArrayBehavesAsBefore(int tags) {
        for (boolean adds : new boolean[]{true, false}) {
            Model model = new Model(700);
            for (int i = 0; i < 650; i++) {
                int tag = i % tags;
                model.add(0, KINDS[tag % KINDS.length], i, tag / KINDS.length, "entry " + i);
            }
            Object[] before = model.slots();
            assertTrue(OutEdgeArray.used(before) < OutEdgeArray.capacity(before));
            for (World w : new World[]{model.expected, model.actual}) {
                w.source.removeEdgesIf(e -> {
                    int index = e.target().getIndex();
                    if (adds && index == 5) {
                        add(w, 0, KINDS[3], 650, 0);
                        w.source.removeEdgesIf(inner -> false);
                    } else if (!adds && index == 649) {
                        w.source.removeEdgesIf(inner -> inner.target().getIndex() % 3 == 1);
                    }
                    return !adds && index % 5 == 2;
                });
            }
            assertSame(before, model.slots());
            model.assertSame(tags + " tags, adds " + adds);
            for (int i = 0; i < 700; i++) {
                model.add(0, KINDS[0], i, 0, "after the filter " + i);
            }
            model.assertSame(tags + " tags, adds " + adds + ", added");
        }
    }

    /**
     * A full dictionary whose tags are nearly all unused: the next tag
     * makes the array paired, with room for few entries; it then grows as
     * any paired array, into a split one again.
     */
    @Test
    void aNewTagAfterNearlyAllOf255TagsWereRemoved() {
        Model model = new Model(1_000);
        for (int i = 0; i < 400; i++) {
            int tag = i % 255;
            model.add(0, KINDS[tag % KINDS.length], i, tag / KINDS.length, "entry " + i);
        }
        assertTrue(OutEdgeArray.isSplit(model.slots()));
        model.removeIf(e -> e.target().getIndex() % 200 != 7);
        model.assertSame("removed");
        assertEquals(2, model.actual.source.getOutDegree());
        model.add(0, KINDS[255 % KINDS.length], 400, 255 / KINDS.length, "tag 256");
        assertFalse(OutEdgeArray.isSplit(model.slots()));
        model.assertSame("tag 256");
        for (int i = 401; i < 1_000; i++) {
            model.add(0, KINDS[i % 2], i, 0, "entry " + i);
            model.assertSame("entry " + i);
        }
        assertTrue(OutEdgeArray.isSplit(model.slots()));
        assertNotNull(codes(model.slots()));
        for (int i = 0; i < 1_000; i++) {
            model.add(0, KINDS[0], i, 0, "duplicate " + i);
        }
        model.assertSame("duplicates");
    }

    /**
     * Loads the classes of this code anew, so that no other test drew the
     * identity hash codes of their constants.
     */
    private static final class FreshLoader extends ClassLoader {

        private FreshLoader() {
            super(OutEdgeFormsTest.class.getClassLoader());
        }

        /**
         * @param name the name of a class of the package of the test
         */
        private boolean isLoaded(String name) {
            return findLoadedClass(OutEdgeFormsTest.class.getPackageName() + '.' + name) != null;
        }

        @Override
        protected Class<?> loadClass(String name, boolean resolve) throws ClassNotFoundException {
            if (!name.startsWith("pascal.taie.")) {
                return super.loadClass(name, resolve);
            }
            synchronized (getClassLoadingLock(name)) {
                Class<?> loaded = findLoadedClass(name);
                if (loaded != null) {
                    return loaded;
                }
                try (InputStream in = getParent().getResourceAsStream(
                        name.replace('.', '/') + ".class")) {
                    if (in == null) {
                        throw new ClassNotFoundException(name);
                    }
                    byte[] bytes = in.readAllBytes();
                    return defineClass(name, bytes, 0, bytes.length);
                } catch (IOException e) {
                    throw new ClassNotFoundException(name, e);
                }
            }
        }
    }

    /**
     * Adds, reads and removes edges in every form. Checks the flow kinds,
     * the source, the targets, the transfers, the identities of the types,
     * the tags of all filters and kinds and the edge objects passed in; not
     * the objects the store makes itself (arrays, tables, columns, the edge
     * objects of getOutEdges). Called in a fresh loader.
     *
     * @return "before" and the objects drawn before the operations, or the
     * objects drawn by them, as positions in the list of checked objects,
     * or an empty string.
     */
    static String drawsInAFreshWorld() {
        StringBuilder drawn = new StringBuilder();
        World world = new World(false, 2_000);
        List<Object> shared = new ArrayList<>(List.of(FlowKind.values()));
        shared.add(Identity.get());
        shared.add(world.source);
        shared.addAll(world.hashed);
        shared.addAll(List.of(world.targets));
        if (!world.draws(shared).isEmpty()) {
            return "before: " + world.draws(shared);
        }
        for (int tags : new int[]{1, 2, 255, 300}) {
            World w = new World(false, 2_000);
            List<Object> own = watched(w);
            if (!w.draws(own).isEmpty()) {
                return "before, " + tags + " tags: " + w.draws(own);
            }
            for (int i = 0; i < 1_500; i++) {
                int tag = i % tags;
                own.add(add(w, 0, KINDS[tag % KINDS.length], i, tag / KINDS.length));
                own.add(add(w, 0, KINDS[0], i / 2, 0));
            }
            own.add(add(w, 1, FlowKind.OTHER, 1_500, 0));
            PointerFlowEdge other = w.edge(0, FlowKind.OTHER, 700);
            own.add(other);
            w.source.addEdge(other);
            w.outTransfers();
            w.outEdges();
            w.source.getOutDegree();
            w.source.removeEdgesIf(e -> e.target().getIndex() % 3 == 0);
            own.add(add(w, 0, KINDS[1], 1_600, 2));
            w.source.releaseEdgeDedup();
            w.source.forEachOutTransfer((edge, target, transfer) -> { });
            w.outEdges();
            if (!w.draws(own).isEmpty()) {
                drawn.append(tags).append(" tags: ").append(w.draws(own)).append('\n');
            }
        }
        // edges of the kind OTHER, in a paired array and in split ones of
        // one tag and of two
        for (int tags : new int[]{1, 2}) {
            for (int count : new int[]{100, 1_500}) {
                World w = new World(false, 2_000);
                List<Object> own = watched(w);
                for (int i = 0; i < count; i++) {
                    own.add(add(w, 0, FlowKind.OTHER, i, i % tags));
                    own.add(add(w, 0, FlowKind.OTHER, i / 2, i / 2 % tags));
                }
                // equal filters, then a second transfer: an edge object
                own.add(add(w, 0, FlowKind.OTHER, count, 1));
                own.add(add(w, 0, FlowKind.OTHER, count, 2));
                own.add(add(w, 0, FlowKind.OTHER, 50, 3));
                own.add(add(w, 0, FlowKind.OTHER, 50, 3));
                w.outTransfers();
                w.outEdges();
                w.source.removeEdgesIf(e -> e.target().getIndex() % 3 == 0);
                own.add(add(w, 0, FlowKind.OTHER, 0, 0));
                w.source.releaseEdgeDedup();
                w.outTransfers();
                w.outEdges();
                if (!w.draws(own).isEmpty()) {
                    drawn.append(count).append(" OTHER edges, ").append(tags)
                            .append(" tags: ").append(w.draws(own)).append('\n');
                }
            }
        }
        return drawn.toString();
    }

    /**
     * @return the objects of the world whose draws are checked, without the
     * edges.
     */
    private static List<Object> watched(World w) {
        List<Object> own = new ArrayList<>(List.of(FlowKind.values()));
        own.add(Identity.get());
        own.add(w.source);
        own.addAll(w.hashed);
        own.addAll(List.of(w.targets));
        own.addAll(w.transfers);
        for (Transfer transfer : w.transfers) {
            if (transfer instanceof TypeFilter filter) {
                for (FlowKind kind : FlowKind.values()) {
                    own.add(filter.edgeTag(kind));
                }
            }
        }
        return own;
    }

    @Test
    void noFormDrawsAnIdentityHashCodeInAFreshWorld() throws ReflectiveOperationException {
        Class<?> fresh = new FreshLoader().loadClass(OutEdgeFormsTest.class.getName());
        assertNotSame(OutEdgeFormsTest.class, fresh);
        boolean packed = MapBasedCSManager.hasTagCodeBits();
        FreshLoader loader = (FreshLoader) fresh.getClassLoader();
        loader.loadClass(MapBasedCSManager.class.getName())
                .getMethod("setTagCodeBits", boolean.class).invoke(null, packed);
        Method draws = fresh.getDeclaredMethod("drawsInAFreshWorld");
        draws.setAccessible(true);
        assertEquals("", draws.invoke(null));
        // loading a class draws too: none is loaded for the option
        assertTrue(loader.isLoaded("OutEdgeArray$TagColumn"));
        assertFalse(loader.isLoaded("VerifiedTagColumn"));
    }

    /**
     * One tag, then a second one, then 255, then 256: no column, a column,
     * a full column, a paired array. A second tag gives each edge before it
     * the code of the first, and an edge object code 0.
     */
    @Test
    void theFormFollowsTheNumberOfTags() {
        Model model = new Model(600);
        int entry = 0;
        while (entry < 300) {
            if (entry % 10 == 7) {
                model.add(1, FlowKind.OTHER, entry, 0, "object");
            } else {
                model.add(0, KINDS[0], entry, 0, "first tag");
            }
            entry++;
        }
        assertSame(KINDS[0], model.slots()[0]);
        assertNull(codes(model.slots()));
        model.assertSame("one tag");
        // tag number i: the kind i % 11 with the transfer i / 11
        for (int tag = 1; tag < 255; tag++) {
            model.add(0, KINDS[tag % KINDS.length], entry, tag / KINDS.length, "tag " + tag);
            byte[] codes = codes(model.slots());
            assertNotNull(codes);
            assertEquals(model.slots().length - 1, codes.length);
            assertEquals(tag + 1, codes[entry] & 0xFF);
            if (tag == 1) {
                for (int i = 0; i < 300; i++) {
                    assertEquals(i % 10 == 7 ? 0 : 1, codes[i]);
                }
            }
            entry++;
            model.assertSame("tag " + tag);
        }
        // a known tag still fits, an edge object too
        model.add(0, KINDS[254 % KINDS.length], entry++, 254 / KINDS.length, "known tag");
        model.add(0, KINDS[0], entry++, 0, "first tag again");
        model.add(1, FlowKind.OTHER, entry++, 3, "object");
        // an OTHER edge makes an object of the edge at entry 400
        model.addPlain(0, FlowKind.OTHER, 400, 2, "materialize");
        assertEquals(0, codes(model.slots())[400]);
        model.assertSame("255 tags");
        assertTrue(OutEdgeArray.isSplit(model.slots()));
        model.add(0, KINDS[255 % KINDS.length], entry++, 255 / KINDS.length, "one tag more");
        assertFalse(OutEdgeArray.isSplit(model.slots()));
        model.assertSame("256 tags");
        while (entry < 600) {
            model.add(0, KINDS[entry % KINDS.length], entry, entry % (1 + FILTERS), "paired");
            entry++;
            model.assertSame("paired");
        }
        assertFalse(OutEdgeArray.isSplit(model.slots()));
        for (int i = 0; i < 600; i++) {
            model.add(0, FlowKind.CAST, i, 1, "duplicate " + i);
        }
        model.assertSame("duplicates");
    }

    /**
     * A removal moves the codes with the targets and clears the rest.
     */
    @Test
    void aRemovalKeepsTheCodesOfTheKeptEdges() {
        Model model = new Model(500);
        for (int i = 0; i < 400; i++) {
            model.add(0, KINDS[i % 5], i, i % 7, "entry " + i);
        }
        byte[] before = codes(model.slots()).clone();
        model.removeIf(e -> e.target().getIndex() % 3 != 1);
        byte[] after = codes(model.slots());
        int kept = 0;
        for (int i = 0; i < 400; i++) {
            if (i % 3 == 1) {
                assertEquals(before[i], after[kept++]);
            }
        }
        for (int i = kept; i < after.length; i++) {
            assertEquals(0, after[i], "code " + i);
        }
        for (int i = 400; i < 500; i++) {
            model.add(i % 4 == 0 ? 1 : 0, i % 4 == 0 ? FlowKind.OTHER : KINDS[i % 5],
                    i, i % 7, "entry " + i);
            model.assertSame("entry " + i);
        }
    }

    /**
     * Above 255 entries the array grows by an eighth (as 16-byte units
     * allow), one reference an entry; the table grows on its own by half.
     */
    @Test
    void aLargeArrayGrowsByAnEighthAndItsTableByHalf() {
        for (boolean column : new boolean[]{false, true}) {
            Model model = new Model(50_000);
            int arrays = 0;
            int tables = 0;
            for (int i = 0; i < 50_000; i++) {
                Object[] slots = model.slots();
                Object table = field(model.actual.source, "dedup");
                model.add(0, KINDS[column ? i % 2 : 0], i, 0, "entry " + i);
                Object[] now = model.slots();
                if (i >= 212) {
                    assertTrue(OutEdgeArray.isSplit(now));
                    assertTrue(now.length <= 1 + i + i / 8 + 4, "entry " + i);
                    assertEquals(0, now.length % 4);
                    assertEquals(column ? now.length - 1 : 0,
                            column ? codes(now).length : 0);
                    arrays += now == slots ? 0 : 1;
                    tables += field(model.actual.source, "dedup") == table ? 0 : 1;
                }
            }
            assertTrue(arrays > 40 && arrays < 60, arrays + " arrays");
            assertTrue(tables > 11 && tables < 16, tables + " tables");
        }
    }

    /**
     * A table holds its capacity of entries beside a free slot, its
     * entry numbers fit its element type.
     */
    @Test
    void aTableHasRoomForItsCapacity() {
        for (int capacity : new int[]{9, 10, 211, 217, 254, 255, 256, 257, 300, 65_534, 65_535,
                65_536, 65_537, 100_000}) {
            Pointer[] targets = new Pointer[capacity + 1];
            // up to 255 entries the array of a table is paired
            boolean split = capacity > 255;
            Object[] slots = new Object[split ? capacity + 1 : 2 * capacity];
            if (split) {
                slots[0] = FlowKind.CAST;
            }
            for (int i = 0; i <= capacity; i++) {
                targets[i] = TestElements.pointer(i * 7);
                if (i < capacity) {
                    slots[split ? i + 1 : 2 * i] = targets[i];
                }
            }
            Object table = OutEdgeIndex.build(slots, capacity, capacity - 1);
            assertNotNull(table);
            assertEquals(capacity <= 255 ? byte[].class
                    : capacity <= 65_535 ? char[].class : int[].class, table.getClass());
            if (split) {
                assertTrue(OutEdgeIndex.capacity(table) >= capacity);
                assertTrue(OutEdgeIndex.capacity(table)
                        <= (table instanceof char[] ? 65_535 : Integer.MAX_VALUE));
                assertTrue(OutEdgeIndex.capacity(table) <= 0.85 * Array.getLength(table));
            }
            assertFalse(OutEdgeIndex.contains(table, slots, targets[capacity - 1].getIndex()));
            OutEdgeIndex.insert(table, slots, capacity - 1);
            for (int i = 0; i < capacity; i++) {
                assertTrue(OutEdgeIndex.contains(table, slots, targets[i].getIndex()));
            }
            assertFalse(OutEdgeIndex.contains(table, slots, targets[capacity].getIndex()));
        }
    }
}
