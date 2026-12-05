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
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.callgraph.OtherEdge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.ir.exp.InvokeStatic;
import pascal.taie.ir.stmt.Invoke;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.ConcurrentModificationException;
import java.util.IdentityHashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Spliterator;
import java.util.function.Consumer;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code call-edge-chunks}: lists and methods that share chunks
 * answer every read, at every size, as those that do not; no chunk changes
 * after it was made.
 */
class EdgeChunksTest {

    private final Context context = new TrieContext.Factory<>().getEmptyContext();

    private final CSMethod caller = new CSMethod(null, context);

    /**
     * A call site whose hash code may not be read: a chunk must not draw
     * the identity hash code of one.
     */
    private static final class Unhashed extends CSCallSite {

        private Unhashed(Context context) {
            super(null, context, null);
        }

        @Override
        public int hashCode() {
            throw new AssertionError("hash code drawn");
        }

        @Override
        public boolean equals(Object o) {
            return this == o;
        }
    }

    /** The chunks seen so far with the content they had. */
    private static final class Sealed {

        private final Map<Object, Object> contents = new IdentityHashMap<>();

        private final Map<Object, Object> tails = new IdentityHashMap<>();

        /** Reads the chunks and the tail that {@code holder} holds now. */
        private void look(Object holder, String tail, String chunks) {
            Object array = field(holder, tail);
            tails.put(array, array);
            Object[] full = (Object[]) field(holder, chunks);
            if (full == null) {
                return;
            }
            for (Object chunk : full) {
                if (chunk != null) {
                    contents.computeIfAbsent(chunk, Sealed::copy);
                }
            }
        }

        private void check() {
            contents.forEach((chunk, content) -> {
                assertFalse(tails.containsKey(chunk), "a chunk is the tail of a list");
                if (chunk instanceof byte[] codes) {
                    assertTrue(Arrays.equals((byte[]) content, codes), "codes changed");
                } else {
                    Object[] now = (Object[]) chunk;
                    Object[] was = (Object[]) content;
                    assertEquals(was.length, now.length);
                    for (int i = 0; i < was.length; ++i) {
                        assertSame(was[i], now[i], "slot changed");
                    }
                }
            });
        }

        private static Object copy(Object chunk) {
            return chunk instanceof byte[] codes ? codes.clone() : ((Object[]) chunk).clone();
        }
    }

    private static Object field(Object holder, String name) {
        try {
            Field field = holder.getClass().getDeclaredField(name);
            field.setAccessible(true);
            return field.get(holder);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    /** The chunks in a table, by identity. */
    private static Map<Object, Object> held(EdgeChunks sharing, String table) {
        Map<Object, Object> held = new IdentityHashMap<>();
        for (Object chunk : (Object[]) field(sharing, table)) {
            if (chunk != null) {
                held.put(chunk, chunk);
            }
        }
        return held;
    }

    private List<Object> sites(int n) {
        List<Object> sites = new ArrayList<>();
        for (int i = 0; i < n; ++i) {
            sites.add(new Unhashed(context));
        }
        return sites;
    }

    /**
     * Random lists grow in turn, partly along common sequences, and are
     * read at random indices and as a whole after random adds.
     */
    @Test
    void listsAnswerAsAnArrayListAndNoChunkChanges() {
        for (int seed = 0; seed < 60; ++seed) {
            Random random = new Random(seed);
            EdgeChunks sharing = new EdgeChunks();
            Sealed sealed = new Sealed();
            List<List<Object>> sequences = List.of(sites(700), sites(700), sites(700));
            List<EdgeList> lists = new ArrayList<>();
            List<List<Object>> models = new ArrayList<>();
            for (int l = 0; l < 12; ++l) {
                lists.add(new EdgeList());
                models.add(new ArrayList<>());
            }
            for (int step = 0; step < 120; ++step) {
                int l = random.nextInt(lists.size());
                EdgeList list = lists.get(l);
                List<Object> model = models.get(l);
                for (int n = random.nextInt(130); n > 0 && model.size() < 700; --n) {
                    int at = model.size();
                    // a rare own element splits the list from the others
                    Object e = random.nextInt(400) == 0
                            ? random.nextBoolean() ? new Unhashed(context) : new Object()
                            : sequences.get(l % 3).get(at);
                    list.add(e, sharing);
                    model.add(e);
                    assertEquals(at + 1, list.size());
                    assertSame(e, list.get(at));
                    int i = random.nextInt(at + 1);
                    assertSame(model.get(i), list.get(i), "index " + i + " of " + (at + 1));
                }
                readAll(model, list);
                sealed.look(list, "slots", "chunks");
                sealed.check();
            }
            lists.forEach(list -> sealed.look(list, "slots", "chunks"));
            sealed.check();
        }
    }

    private static void readAll(List<Object> model, EdgeList list) {
        List<Object> read = new ArrayList<>();
        list.forEach(read::add);
        assertSameElements(model, read);
        read.clear();
        list.iterator().forEachRemaining(read::add);
        assertSameElements(model, read);
        read.clear();
        Spliterator<Object> second = list.spliterator();
        Spliterator<Object> first = second.trySplit();
        if (first != null) {
            first.forEachRemaining(read::add);
        }
        boolean more = second.tryAdvance(read::add);
        assertEquals(read.size() > 0, more);
        second.forEachRemaining(read::add);
        assertSameElements(model, read);
        assertThrown(model.size(), () -> list.get(model.size()));
        assertThrown(-1, () -> list.get(-1));
    }

    private static void assertThrown(int index, Runnable read) {
        try {
            read.run();
        } catch (IndexOutOfBoundsException e) {
            return;
        }
        throw new AssertionError("no exception at " + index);
    }

    private static void assertSameElements(List<Object> expected, List<Object> actual) {
        assertEquals(expected.size(), actual.size());
        for (int i = 0; i < expected.size(); ++i) {
            assertSame(expected.get(i), actual.get(i), "element " + i);
        }
    }

    /**
     * A bulk read whose action adds edges sees the elements of its start,
     * although the adds fill blocks and write over the tail.
     */
    @Test
    void readsWithAddsOfTheirOwnActionSeeTheSameElements() {
        for (int n = 1; n < 200; n += 7) {
            for (int adds : new int[] {1, 63, 64, 65, 150}) {
                for (int kind = 0; kind < 3; ++kind) {
                    EdgeChunks sharing = new EdgeChunks();
                    EdgeList list = new EdgeList();
                    EdgeList plain = new EdgeList();
                    List<Object> sites = sites(n + adds);
                    List<Object> later = sites.subList(n, n + adds);
                    for (int i = 0; i < n; ++i) {
                        list.add(sites.get(i), sharing);
                        plain.add(sites.get(i));
                    }
                    assertEquals(trace(plain, kind, () -> later.forEach(plain::add)),
                            trace(list, kind, () -> later.forEach(e -> list.add(e, sharing))), n + " " + adds + " " + kind);
                    List<Object> read = new ArrayList<>();
                    list.forEach(read::add);
                    assertSameElements(sites, read);
                }
            }
        }
    }

    private static List<Integer> trace(EdgeList list, int kind, Runnable adds) {
        List<Integer> trace = new ArrayList<>();
        Consumer<Object> action = e -> {
            trace.add(indexOf(list, e));
            if (trace.size() == 1) {
                adds.run();
            }
        };
        try {
            if (kind == 0) {
                list.forEach(action);
            } else if (kind == 1) {
                list.spliterator().forEachRemaining(action);
            } else {
                Iterator<Object> it = list.iterator();
                while (it.hasNext()) {
                    action.accept(it.next());
                }
            }
        } catch (ConcurrentModificationException e) {
            trace.add(-1);
        }
        return trace;
    }

    private static int indexOf(EdgeList list, Object e) {
        for (int i = 0; i < list.size(); ++i) {
            if (list.get(i) == e) {
                return i;
            }
        }
        return -2;
    }

    @Test
    void equalBlocksAreOneArrayAndDifferentOnesAreNot() {
        EdgeChunks sharing = new EdgeChunks();
        List<Object> sites = sites(192);
        EdgeList a = new EdgeList();
        EdgeList b = new EdgeList();
        EdgeList c = new EdgeList();
        for (int i = 0; i < 192; ++i) {
            a.add(sites.get(i), sharing);
            b.add(sites.get(i), sharing);
            c.add(i == 127 ? sites.get(0) : sites.get(i), sharing);
        }
        Object[] ofA = (Object[]) field(a, "chunks");
        Object[] ofB = (Object[]) field(b, "chunks");
        Object[] ofC = (Object[]) field(c, "chunks");
        for (int k = 0; k < 3; ++k) {
            assertNotNull(ofA[k]);
            assertSame(ofA[k], ofB[k]);
            assertEquals(k != 1, ofA[k] == ofC[k]);
        }
        Map<Object, Object> table = held(sharing, "slotTable");
        assertEquals(4, table.size());
        int blocks = 0;
        for (Object[] chunks : List.of(ofA, ofB, ofC)) {
            for (Object chunk : chunks) {
                if (chunk != null) {
                    ++blocks;
                    assertTrue(table.containsKey(chunk), "an unshared chunk");
                }
            }
        }
        assertEquals(9, blocks);
        assertEquals(4, field(sharing, "slotCount"));
        assertEquals(0, held(sharing, "codeTable").size());
        assertEquals(0, field(sharing, "codeCount"));
        assertEquals(192, field(sharing, "sites"));
        assertEquals(64, a.capacity());
    }

    /**
     * Two blocks with one hash code: 31 * 1 + 40 = 31 * 2 + 9 of the
     * numbers of their last two call sites.
     */
    @Test
    void blocksOfOneHashCodeStayApart() {
        EdgeChunks sharing = new EdgeChunks();
        List<Object> sites = sites(64);
        EdgeList numbering = new EdgeList();
        sites.forEach(e -> numbering.add(e, sharing));
        List<Object> first = new ArrayList<>(sites);
        first.set(62, sites.get(0));
        first.set(63, sites.get(39));
        List<Object> second = new ArrayList<>(sites);
        second.set(62, sites.get(1));
        second.set(63, sites.get(8));
        EdgeList a = new EdgeList();
        EdgeList b = new EdgeList();
        first.forEach(e -> a.add(e, sharing));
        second.forEach(e -> b.add(e, sharing));
        assertEquals(71, ((CSCallSite) first.get(62)).chunkNumber * 31
                + ((CSCallSite) first.get(63)).chunkNumber);
        assertEquals(71, ((CSCallSite) second.get(62)).chunkNumber * 31
                + ((CSCallSite) second.get(63)).chunkNumber);
        readAll(first, a);
        readAll(second, b);
    }

    @Test
    void theTablesFindEveryChunkAfterTheyGrew() {
        EdgeChunks sharing = new EdgeChunks();
        List<Object> sites = sites(64 * 100);
        List<Object[]> slots = new ArrayList<>();
        List<byte[]> codes = new ArrayList<>();
        for (int round = 0; round < 2; ++round) {
            for (int k = 0; k < 100; ++k) {
                Object[] tail = sites.subList(64 * k, 64 * k + 64).toArray();
                byte[] code = new byte[64];
                code[k % 64] = (byte) (k + 1);
                if (round == 0) {
                    slots.add(sharing.slots(tail));
                    codes.add(sharing.codes(code));
                } else {
                    assertSame(slots.get(k), sharing.slots(tail));
                    assertSame(codes.get(k), sharing.codes(code));
                }
            }
        }
    }

    /**
     * Blocks of plain edges between sourced ones: whole blocks without a
     * code, at once and more than the array of chunks has room for.
     */
    @Test
    void blocksWithoutASourceReadAsSuch() {
        EdgeChunks sharing = new EdgeChunks();
        EdgeSource source = new Source(true);
        List<CSCallSite> sites = new ArrayList<>();
        for (int i = 0; i < 4000; ++i) {
            CSCallSite site = new CSCallSite(new Invoke(null, new InvokeStatic(null, List.of())),
                    context, caller);
            if (i < 400) {
                for (int j = 0; j < 70; ++j) {
                    site.addEdge(source.edge(site, new CSMethod(null, context)));
                }
            }
            sites.add(site);
        }
        CSMethod plain = new CSMethod(null, context);
        CSMethod shared = new CSMethod(null, context);
        for (int i = 0; i < sites.size(); ++i) {
            int pick = i < 300 || i % 700 == 0 || i > 3900 ? 0 : 100;
            add(sites.get(i), source, pick, 50, plain, null);
            add(sites.get(i), source, pick, 50, shared, sharing);
        }
        Object sources = field(shared, "sources");
        assertEquals("CodedSources", sources.getClass().getSimpleName());
        assertTrue(((Object[]) field(sources, "chunks")).length >= 62);
        compareAll(plain, shared);
    }

    @Test
    void aListWithoutSharingHasNoChunksAndLaterOnesStayReadable() {
        List<Object> sites = sites(300);
        EdgeList plain = new EdgeList();
        EdgeList late = new EdgeList();
        EdgeList early = new EdgeList();
        EdgeChunks sharing = new EdgeChunks();
        for (int i = 0; i < 300; ++i) {
            plain.add(sites.get(i));
            late.add(sites.get(i), i < 65 ? null : sharing);
            early.add(sites.get(i), i < 70 ? sharing : null);
        }
        assertNull(field(plain, "chunks"));
        assertNull(field(late, "chunks"));
        Object[] chunks = (Object[]) field(early, "chunks");
        assertNotSame(chunks[0], chunks[1]);
        for (EdgeList list : List.of(plain, late, early)) {
            readAll(sites, list);
        }
    }

    /**
     * Two methods, one with shared chunks, get the same edges of every
     * form; the sources grow beyond the codes a call site gives.
     */
    @ParameterizedTest
    @ValueSource(ints = {1, 7, 40, 254, 300, 900})
    void methodsAnswerAsWithoutChunks(int distinct) {
        for (int seed = 0; seed < 12; ++seed) {
            Random random = new Random(seed * 1000L + distinct);
            EdgeChunks sharing = new EdgeChunks();
            Sealed sealed = new Sealed();
            List<EdgeSource> pool = new ArrayList<>();
            for (int i = 0; i < distinct; ++i) {
                pool.add(new Source(random.nextInt(8) != 0 || seed % 2 == 0));
            }
            int sourced = new int[] {100, 95, 60, 10}[seed % 4];
            List<CSCallSite> sites = new ArrayList<>();
            for (int i = 0; i < 200; ++i) {
                CSCallSite site = new CSCallSite(new Invoke(null, new InvokeStatic(null, List.of())),
                        context, caller);
                sites.add(site);
                // a site's sources get codes once it has many edges
                for (int j = 0; j < 80; ++j) {
                    site.addEdge(pool.get(random.nextInt(distinct))
                            .edge(site, new CSMethod(null, context)));
                }
            }
            for (int m = 0; m < 3; ++m) {
                CSMethod plain = new CSMethod(null, context);
                CSMethod shared = new CSMethod(null, context);
                int n = 100 + random.nextInt(600);
                Random order = new Random(seed * 31L + (m < 2 ? 0 : 1));
                for (int i = 0; i < n; ++i) {
                    CSCallSite site = sites.get(order.nextInt(sites.size()));
                    EdgeSource source = pool.get(order.nextInt(distinct));
                    int pick = order.nextInt(100);
                    add(site, source, pick, sourced, plain, null);
                    add(site, source, pick, sourced, shared, sharing);
                    compare(plain, shared, i);
                    compare(plain, shared, random.nextInt(i + 1));
                    if (i % 61 == 0) {
                        compareAll(plain, shared);
                        look(sealed, shared);
                        sealed.check();
                    }
                }
                compareAll(plain, shared);
                look(sealed, shared);
                sealed.check();
                EdgeSourceCensus ofPlain = new EdgeSourceCensus();
                EdgeSourceCensus ofShared = new EdgeSourceCensus();
                ofPlain.add(plain);
                ofShared.add(shared);
                assertEquals(counts(ofPlain), counts(ofShared));
            }
            if (sourced == 100 && distinct == 1) {
                assertFalse(held(sharing, "codeTable").isEmpty(), "no code chunk");
            }
        }
    }

    private static List<Object> counts(EdgeSourceCensus census) {
        return List.of(field(census, "callees"), field(census, "reverseEdges"),
                field(census, "reverseDenseBytes"), field(census, "sites"));
    }

    private static void look(Sealed sealed, CSMethod method) {
        sealed.look(field(method, "edges"), "slots", "chunks");
        Object sources = field(method, "sources");
        if (sources != null && sources.getClass().getSimpleName().equals("CodedSources")) {
            sealed.look(sources, "codes", "chunks");
        }
    }

    private static void add(CSCallSite site, EdgeSource source, int pick, int sourced,
                            CSMethod callee, EdgeChunks sharing) {
        Edge<CSCallSite, CSMethod> edge = pick < sourced ? source.edge(site, callee)
                : pick % 3 == 0 ? new Edge<>(CallKind.OTHER, site, callee)
                : new Edge<>(CallKind.STATIC, site, callee);
        site.addEdge(edge);
        if (sharing == null) {
            callee.addEdge(edge);
        } else {
            callee.addEdge(edge, sharing);
        }
    }

    private static void compare(CSMethod plain, CSMethod shared, int i) {
        compare(plain.getEdge(i), shared.getEdge(i), i);
        assertSame(plain.exceptionCallSiteAt(i), shared.exceptionCallSiteAt(i), "site at " + i);
    }

    private static void compare(Edge<CSCallSite, CSMethod> a, Edge<CSCallSite, CSMethod> b, int i) {
        assertSame(a.getClass(), b.getClass(), "class at " + i);
        assertSame(a.getKind(), b.getKind(), "kind at " + i);
        assertSame(a.getCallSite(), b.getCallSite(), "call site at " + i);
        if (a instanceof SourcedEdge x && b instanceof SourcedEdge y) {
            assertSame(x.getSource(), y.getSource(), "source at " + i);
        }
    }

    private static void compareAll(CSMethod plain, CSMethod shared) {
        assertEquals(plain.getEdgeCount(), shared.getEdgeCount());
        assertEquals(plain.hasDistinctCallSites(), shared.hasDistinctCallSites());
        List<Edge<CSCallSite, CSMethod>> a = plain.getEdges().stream().toList();
        List<Edge<CSCallSite, CSMethod>> b = shared.getEdges().stream().toList();
        assertEquals(a.size(), b.size());
        for (int i = 0; i < a.size(); ++i) {
            compare(plain, shared, i);
            compare(a.get(i), b.get(i), i);
        }
    }

    private static final class Source implements EdgeSource {

        private final boolean propagates;

        private Source(boolean propagates) {
            this.propagates = propagates;
        }

        @Override
        public Edge<CSCallSite, CSMethod> edge(CSCallSite callSite, CSMethod callee) {
            return new FromSource(callSite, callee, this);
        }

        @Override
        public int edgeHashCode(CSCallSite callSite, CSMethod callee) {
            return new Edge<>(CallKind.OTHER, callSite, callee).hashCode();
        }

        @Override
        public boolean propagatesExceptions() {
            return propagates;
        }
    }

    private static final class FromSource extends OtherEdge<CSCallSite, CSMethod>
            implements SourcedEdge {

        private final Source source;

        private FromSource(CSCallSite callSite, CSMethod callee, Source source) {
            super(callSite, callee);
            this.source = source;
        }

        @Override
        public EdgeSource getSource() {
            return source;
        }

        @Override
        public boolean propagatesExceptions() {
            return source.propagates;
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof FromSource that && super.equals(o) && source == that.source;
        }

        @Override
        public int hashCode() {
            return super.hashCode();
        }
    }
}
