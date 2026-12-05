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
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.callgraph.OtherEdge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.ir.exp.InvokeVirtual;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.util.collection.Sets;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.ConcurrentModificationException;
import java.util.IdentityHashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Random;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Call sites with edges in pages ({@link CallSitePages}) against call sites
 * with the same edges in tables.
 */
class CallSitePagesTest {

    private final Context context = new TrieContext.Factory<>().getEmptyContext();

    private final CSMethod caller = new CSMethod(null, context);

    @BeforeEach
    void verify() {
        CallSitePages.verify = true;
    }

    @AfterEach
    void reset() {
        CallSitePages.verify = false;
    }

    private CSCallSite site() {
        Var base = new Var(null, "base", null, 0);
        return new CSCallSite(new Invoke(null, new InvokeVirtual(null, base, List.of())),
                context, caller);
    }

    private List<CSMethod> methods(int n) {
        List<CSMethod> methods = new ArrayList<>();
        for (int i = 0; i < n; ++i) {
            methods.add(new CSMethod(null, context));
        }
        return methods;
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

    /**
     * The sites with pages, the shared pages in the table, or the pages that
     * the sites own, counted where they are held.
     */
    private static int value(CallSitePages pages, String name) {
        int n = 0;
        switch (name) {
            case "sites" -> n = pages.sites().size();
            case "shared_pages" -> {
                for (long[] page : (long[][]) field(pages, "table")) {
                    n += page == null ? 0 : 1;
                }
                assertEquals(field(pages, "count"), n);
            }
            case "own_pages" -> {
                for (SitePages site : pages.sites()) {
                    int own = 0;
                    int[][] keys = (int[][]) field(site, "keys");
                    int[] counts = (int[]) field(site, "pageCounts");
                    for (int s = 0; s < site.sourceCount(); ++s) {
                        for (int p = 0; p < counts[s]; ++p) {
                            own += keys[s][p] < 0 ? 1 : 0;
                        }
                    }
                    assertEquals(own, site.ownPages());
                    n += own;
                }
                assertEquals(field(pages, "ownPages"), n);
            }
            default -> throw new AssertionError(name);
        }
        return n;
    }

    @Test
    void randomEdgesOfFewSources() {
        for (int seed = 0; seed < 10; ++seed) {
            check(new Random(seed), 1 + seed, 0, 1 << 30);
        }
    }

    @Test
    void randomEdgesWithEqualSources() {
        for (int seed = 0; seed < 10; ++seed) {
            check(new Random(seed), 4, 20, 2);
        }
    }

    @Test
    void moreSourcesThanFitGoBackToTheTable() {
        for (int seed = 0; seed < 4; ++seed) {
            check(new Random(seed), 200, 0, 8);
        }
    }

    @Test
    void sealedAfterEachEdge() {
        for (int seed = 0; seed < 4; ++seed) {
            check(new Random(seed), 5, 10, 0);
        }
    }

    /**
     * New objects of equal sources use up the numbers: the 65th one takes
     * the site back to a table, which holds every edge with its very source,
     * as do the callees, before and after; and it has no pages again.
     */
    @Test
    void moreObjectsOfEqualSourcesThanFitGoBackToTheTable() {
        CallSitePages pages = new CallSitePages(1 << 20, 64);
        CSCallSite site = site();
        List<Edge<CSCallSite, CSMethod>> edges = new ArrayList<>();
        List<SourcedCallEdgesTest.TestSource> sources = new ArrayList<>();
        for (int i = 0; i < 4; ++i) {
            sources.add(new SourcedCallEdgesTest.TestSource(i, i % 2));
        }
        for (CSMethod callee : methods(50)) {
            sources.forEach(source -> addEverywhere(site, source.edge(site, callee), edges, pages));
        }
        addEverywhere(site, new Edge<>(CallKind.VIRTUAL, site, new CSMethod(null, context)), edges, pages);
        addEverywhere(site, new HeldEdge(site, new CSMethod(null, context)), edges, pages);
        assertEquals(1, value(pages, "sites"));
        int objects = 4;
        while (objects < SitePages.MAX_SOURCES) {
            addFresh(site, sources.get(objects++ % 4), edges, pages);
            assertEquals(1, value(pages, "sites"), objects + " objects");
        }
        assertTrue(field(field(site, "edges"), "sources") instanceof SitePages);
        assertAllHeld(site, edges);
        addFresh(site, sources.get(1), edges, pages);
        assertEquals(0, value(pages, "sites"), "65 objects");
        assertEquals(0, value(pages, "own_pages"));
        assertInTable(site, edges);
        for (int i = 0; i < 600; ++i) {
            addFresh(site, sources.get(i % 4), edges, pages);
            assertEquals(0, value(pages, "sites"), "pages again");
        }
        assertInTable(site, edges);
    }

    /**
     * An edge whose source is a new object is held if a held edge has an equal
     * source, also if the site never saw the object.
     */
    @Test
    void unknownObjectsOfEqualSourcesAreFound() {
        CallSitePages.verify = false;
        CallSitePages pages = new CallSitePages(1 << 20, 64);
        CSCallSite site = site();
        List<SourcedCallEdgesTest.TestSource> sources = new ArrayList<>();
        for (int i = 0; i < 4; ++i) {
            sources.add(new SourcedCallEdgesTest.TestSource(i, i % 2));
        }
        List<CSMethod> callees = methods(200);
        for (CSMethod callee : callees.subList(0, 150)) {
            sources.forEach(source -> site.addEdge(source.edge(site, callee), pages));
        }
        assertEquals(1, value(pages, "sites"));
        int size = site.getEdges().size();
        for (SourcedCallEdgesTest.TestSource source : sources) {
            for (int i = 0; i < callees.size(); ++i) {
                SourcedCallEdgesTest.TestSource equal =
                        new SourcedCallEdgesTest.TestSource(source.id(), source.hash());
                CSMethod callee = callees.get(i);
                assertEquals(i < 150, site.getEdges().contains(equal.edge(site, callee)));
                assertEquals(i < 150, site.hasSourcedEdge(equal, callee));
                if (i < 150) {
                    assertFalse(site.addEdge(equal.edge(site, callee), pages));
                }
            }
            SourcedCallEdgesTest.TestSource other =
                    new SourcedCallEdgesTest.TestSource(source.id() + 100, source.hash());
            assertFalse(site.hasSourcedEdge(other, callees.get(0)));
        }
        assertEquals(size, site.getEdges().size());
    }

    /**
     * Each source of a site with pages has its own code, whichever source the
     * last edge had.
     */
    @Test
    void codesNameTheirOwnSources() {
        CallSitePages pages = new CallSitePages(1 << 20, 64);
        CSCallSite site = site();
        List<SourcedCallEdgesTest.TestSource> sources = new ArrayList<>();
        for (int i = 0; i < 4; ++i) {
            sources.add(new SourcedCallEdgesTest.TestSource(i, i % 2));
        }
        for (CSMethod callee : methods(150)) {
            sources.forEach(source -> site.addEdge(source.edge(site, callee), pages));
        }
        assertEquals(1, value(pages, "sites"));
        for (SourcedCallEdgesTest.TestSource last : sources) {
            assertTrue(site.addEdge(last.edge(site, new CSMethod(null, context)), pages));
            for (SourcedCallEdgesTest.TestSource source : sources) {
                assertSame(source, site.sourceByCode(site.codeOf(source)));
            }
        }
    }

    private void addFresh(CSCallSite site, SourcedCallEdgesTest.TestSource source,
                          List<Edge<CSCallSite, CSMethod>> edges, CallSitePages pages) {
        SourcedCallEdgesTest.TestSource equal =
                new SourcedCallEdgesTest.TestSource(source.id(), source.hash());
        addEverywhere(site, equal.edge(site, new CSMethod(null, context)), edges, pages);
    }

    private static void addEverywhere(CSCallSite site, Edge<CSCallSite, CSMethod> edge,
                                      List<Edge<CSCallSite, CSMethod>> edges, CallSitePages pages) {
        assertFalse(site.getEdges().contains(edge));
        assertTrue(site.addEdge(edge, pages));
        assertFalse(site.addEdge(edge, pages));
        edge.getCallee().addEdge(edge);
        edges.add(edge);
    }

    /**
     * Asserts that the table itself holds the edges, one slot each.
     */
    private static void assertInTable(CSCallSite site, List<Edge<CSCallSite, CSMethod>> edges) {
        Object set = field(site, "edges");
        assertFalse(field(set, "sources") instanceof SitePages);
        int held = 0;
        for (Object e : (Object[]) field(set, "table")) {
            held += e == null ? 0 : 1;
        }
        assertEquals(edges.size(), held);
        assertAllHeld(site, edges);
    }

    /**
     * Asserts that the site holds these edges and no others, and each callee
     * its own ones in the order they came.
     */
    private static void assertAllHeld(CSCallSite site, List<Edge<CSCallSite, CSMethod>> edges) {
        assertEquals(edges.size(), site.getEdges().size());
        assertSameEdges(Sets.newSet(edges), site);
        Map<CSMethod, Integer> seen = new IdentityHashMap<>();
        for (Edge<CSCallSite, CSMethod> edge : edges) {
            assertTrue(site.getEdges().contains(edge));
            int at = seen.merge(edge.getCallee(), 1, Integer::sum) - 1;
            assertSameEdge(edge, edge.getCallee().getEdge(at));
        }
        seen.forEach((callee, n) -> assertEquals(n, callee.getEdgeCount()));
    }

    /**
     * Adds random edges to call sites with pages and, as the reference, to a
     * set and to call sites without them, and compares every reader.
     */
    private void check(Random random, int poolSize, int equalPercent, int maxOwnPages) {
        CallSitePages pages = new CallSitePages(maxOwnPages, 64);
        List<CSCallSite> sites = List.of(site(), site(), site());
        List<Set<Edge<CSCallSite, CSMethod>>> expected =
                List.of(Sets.newLinkedSet(), Sets.newLinkedSet(), Sets.newLinkedSet());
        List<CSMethod> callees = methods(1500);
        Map<CSMethod, List<Edge<CSCallSite, CSMethod>>> incoming = new IdentityHashMap<>();
        List<SourcedCallEdgesTest.TestSource> pool = new ArrayList<>();
        for (int i = 0; i < poolSize; ++i) {
            pool.add(new SourcedCallEdgesTest.TestSource(i, i % 7));
        }
        // one equal object per source, so that the sources of a site fit
        List<SourcedCallEdgesTest.TestSource> copies = new ArrayList<>();
        for (SourcedCallEdgesTest.TestSource source : pool) {
            copies.add(new SourcedCallEdgesTest.TestSource(source.id(), source.hash()));
        }
        boolean hadPages = false;
        for (int step = 0; step < 6000; ++step) {
            int s = random.nextInt(3);
            CSCallSite site = sites.get(s);
            CSMethod callee = callees.get(random.nextInt(callees.size()));
            // sources beyond the first few come late, so that pages exist
            int known = Math.min(pool.size(), 5 + step / 40);
            SourcedCallEdgesTest.TestSource source =
                    (random.nextInt(100) < equalPercent ? copies : pool).get(random.nextInt(known));
            Edge<CSCallSite, CSMethod> edge = switch (random.nextInt(12)) {
                case 0 -> new Edge<>(CallKind.VIRTUAL, site, callee);
                case 1 -> new HeldEdge(site, callee);
                default -> source.edge(site, callee);
            };
            assertEquals(expected.get(s).contains(edge), site.getEdges().contains(edge));
            boolean added = site.addEdge(edge, pages);
            assertEquals(expected.get(s).add(edge), added);
            assertTrue(site.getEdges().contains(edge));
            assertEquals(expected.get(s).size(), site.getEdges().size());
            if (added) {
                callee.addEdge(edge);
                incoming.computeIfAbsent(callee, c -> new ArrayList<>()).add(edge);
            }
            hadPages |= value(pages, "sites") > 0;
            CSMethod other = callees.get(random.nextInt(callees.size()));
            assertEquals(expected.get(s).contains(source.edge(site, other)),
                    site.hasSourcedEdge(source, other));
        }
        assertTrue(hadPages, "no site has pages");
        assertEquals(poolSize > SitePages.MAX_SOURCES ? 0 : 3, value(pages, "sites"));
        for (int s = 0; s < 3; ++s) {
            assertSameEdges(expected.get(s), sites.get(s));
        }
        for (CSMethod callee : callees) {
            List<Edge<CSCallSite, CSMethod>> edges = incoming.getOrDefault(callee, List.of());
            assertEquals(edges.size(), callee.getEdgeCount());
            for (int i = 0; i < edges.size(); ++i) {
                assertSameEdge(edges.get(i), callee.getEdge(i));
            }
        }
    }

    private static void assertSameEdges(Set<Edge<CSCallSite, CSMethod>> expected, CSCallSite site) {
        Map<Edge<CSCallSite, CSMethod>, Edge<CSCallSite, CSMethod>> byEdge = new java.util.HashMap<>();
        for (Edge<CSCallSite, CSMethod> edge : site.getEdges()) {
            assertEquals(null, byEdge.put(edge, edge), "an edge was read twice");
        }
        assertEquals(expected, byEdge.keySet());
        expected.forEach(edge -> assertSameEdge(edge, byEdge.get(edge)));
    }

    private static void assertSameEdge(Edge<CSCallSite, CSMethod> expected,
                                       Edge<CSCallSite, CSMethod> actual) {
        assertEquals(expected, actual);
        assertSame(expected.getClass(), actual.getClass());
        assertSame(expected.getCallSite(), actual.getCallSite());
        assertSame(expected.getCallee(), actual.getCallee());
        if (expected instanceof SourcedEdge sourced) {
            assertSame(sourced.getSource(), ((SourcedEdge) actual).getSource());
        }
    }

    /**
     * Every callee and every source has its hash code read for the first
     * time at the same place of the solve as with a table.
     */
    @Test
    void firstHashCodesAreReadAtTheSamePlaces() {
        CallSitePages.verify = false;
        for (int seed = 0; seed < 8; ++seed) {
            List<String> off = firstReads(seed, null);
            CallSitePages pages = new CallSitePages(4, 64);
            List<String> on = firstReads(seed, pages);
            assertEquals(2, value(pages, "sites"));
            assertEquals(off, on);
        }
    }

    private List<String> firstReads(int seed, CallSitePages pages) {
        Random random = new Random(seed);
        List<CSCallSite> sites = List.of(site(), site());
        Map<Object, String> names = new IdentityHashMap<>();
        List<CSMethod> callees = methods(1200);
        callees.forEach(callee -> names.put(callee, "callee" + names.size()));
        Set<Object> read = java.util.Collections.newSetFromMap(new IdentityHashMap<>());
        List<String> order = new ArrayList<>();
        int[] step = new int[1];
        List<EdgeSource> sources = new ArrayList<>();
        for (int i = 0; i < 6; ++i) {
            LoggedSource source = new LoggedSource(i, (s, callee) -> {
                if (read.add(s)) {
                    order.add(step[0] + " source" + ((LoggedSource) s).id);
                }
                if (read.add(callee)) {
                    order.add(step[0] + " " + names.get(callee));
                }
            });
            sources.add(source);
        }
        for (step[0] = 0; step[0] < 3000; ++step[0]) {
            CSCallSite site = sites.get(random.nextInt(2));
            EdgeSource source = sources.get(random.nextInt(Math.min(6, 2 + step[0] / 500)));
            CSMethod callee = callees.get(random.nextInt(callees.size()));
            switch (random.nextInt(3)) {
                case 0 -> site.hasSourcedEdge(source, callee);
                case 1 -> site.getEdges().contains(source.edge(site, callee));
                default -> site.addEdge(source.edge(site, callee), pages);
            }
        }
        return order;
    }

    @Test
    void equalPagesOfSitesAreOneAndAreCopiedBeforeAWrite() {
        CallSitePages pages = new CallSitePages(0, 64);
        List<CSMethod> callees = methods(600);
        List<SourcedCallEdgesTest.TestSource> sources = List.of(
                new SourcedCallEdgesTest.TestSource(1, 1), new SourcedCallEdgesTest.TestSource(2, 2));
        List<CSCallSite> sites = new ArrayList<>();
        for (int i = 0; i < 20; ++i) {
            CSCallSite site = site();
            sites.add(site);
            for (CSMethod callee : callees) {
                sources.forEach(source -> site.addEdge(source.edge(site, callee), pages));
            }
        }
        // the pages that gave way to others are dropped when the table is full
        assertEquals(20, value(pages, "sites"));
        assertEquals(0, value(pages, "own_pages"));
        assertTrue(value(pages, "shared_pages") < 1300);
        CSMethod late = new CSMethod(null, context);
        CSCallSite first = sites.get(0);
        assertTrue(first.addEdge(sources.get(0).edge(first, late), pages));
        for (CSCallSite site : sites) {
            assertEquals(site == first, site.hasSourcedEdge(sources.get(0), late));
            assertEquals(site == first ? 1201 : 1200, site.getEdges().size());
        }
    }

    @Test
    void pagesThatGaveWayAreDropped() {
        CallSitePages pages = new CallSitePages(0, 64);
        CSCallSite site = site();
        SourcedCallEdgesTest.TestSource source = new SourcedCallEdgesTest.TestSource(1, 1);
        List<CSMethod> callees = methods(8000);
        for (CSMethod callee : callees) {
            site.addEdge(source.edge(site, callee), pages);
        }
        // each add sealed a page of new content, and a page that another
        // replaced stays in the table only until it is full
        assertEquals(0, value(pages, "own_pages"));
        assertTrue(value(pages, "shared_pages") <= 512, "" + value(pages, "shared_pages"));
        assertEquals(8000, List.copyOf(site.getEdges()).size());
    }

    @Test
    void manySharedPagesGrowTheTable() {
        CallSitePages.verify = false;
        CallSitePages pages = new CallSitePages(3000, 64);
        List<CSMethod> callees = methods(40_000);
        Random random = new Random(1);
        List<CSCallSite> sites = List.of(site(), site(), site(), site());
        List<Set<Edge<CSCallSite, CSMethod>>> expected = new ArrayList<>();
        List<SourcedCallEdgesTest.TestSource> sources = new ArrayList<>();
        for (int i = 0; i < 60; ++i) {
            sources.add(new SourcedCallEdgesTest.TestSource(i, i));
        }
        sites.forEach(s -> expected.add(Sets.newLinkedSet()));
        for (int step = 0; step < 120_000; ++step) {
            int s = random.nextInt(4);
            // a new source only once the table is long enough for its column
            Edge<CSCallSite, CSMethod> edge = sources.get(random.nextInt(Math.min(60, 2 + step / 200)))
                    .edge(sites.get(s), callees.get(random.nextInt(40_000)));
            assertEquals(expected.get(s).add(edge), sites.get(s).addEdge(edge, pages));
        }
        assertEquals(4, value(pages, "sites"));
        assertTrue(value(pages, "own_pages") <= 3000);
        // one seal shares at most 3001 pages: there were more than three
        assertTrue(value(pages, "shared_pages") > 3 * 3001, "" + value(pages, "shared_pages"));
        for (int s = 0; s < 4; ++s) {
            assertSameEdges(expected.get(s), sites.get(s));
        }
    }

    @Test
    void iteratorsFailFastAndEnd() {
        CallSitePages pages = new CallSitePages(8, 64);
        CSCallSite site = site();
        SourcedCallEdgesTest.TestSource source = new SourcedCallEdgesTest.TestSource(1, 1);
        for (CSMethod callee : methods(200)) {
            site.addEdge(source.edge(site, callee), pages);
        }
        site.addEdge(new Edge<>(CallKind.VIRTUAL, site, new CSMethod(null, context)), pages);
        assertEquals(1, value(pages, "sites"));
        Iterator<Edge<CSCallSite, CSMethod>> it = site.getEdges().iterator();
        for (int i = 0; i < 201; ++i) {
            assertTrue(it.hasNext());
            it.next();
        }
        assertFalse(it.hasNext());
        assertThrows(NoSuchElementException.class, it::next);
        assertThrows(ConcurrentModificationException.class, () -> {
            for (Edge<CSCallSite, CSMethod> ignored : site.getEdges()) {
                site.addEdge(source.edge(site, new CSMethod(null, context)), pages);
            }
        });
    }

    @Test
    void aSmallTableStaysWithoutPages() {
        CallSitePages pages = new CallSitePages();
        CSCallSite site = site();
        SourcedCallEdgesTest.TestSource source = new SourcedCallEdgesTest.TestSource(1, 1);
        List<CSMethod> callees = methods(342);
        for (CSMethod callee : callees.subList(0, 341)) {
            site.addEdge(source.edge(site, callee), pages);
        }
        assertEquals(0, value(pages, "sites"));
        assertFalse(site.addEdge(source.edge(site, callees.get(0)), pages));
        assertEquals(0, value(pages, "sites"));
        site.addEdge(source.edge(site, callees.get(341)), pages);
        assertEquals(1, value(pages, "sites"));
    }

    @Test
    void theCensusCountsPagedSites() {
        CallSitePages pages = new CallSitePages(8, 64);
        CSCallSite site = site();
        CSMethod callee = new CSMethod(null, context);
        Edge<CSCallSite, CSMethod> edge = new SourcedCallEdgesTest.TestSource(1, 1).edge(site, callee);
        site.addEdge(edge, pages);
        callee.addEdge(edge);
        for (CSMethod other : methods(200)) {
            site.addEdge(new SourcedCallEdgesTest.TestSource(2, 2).edge(site, other), pages);
        }
        EdgeSourceCensus census = new EdgeSourceCensus();
        census.add(callee);
        assertTrue(census.toString().contains("201"), census.toString());
    }

    private static final class HeldEdge extends OtherEdge<CSCallSite, CSMethod> {

        private HeldEdge(CSCallSite callSite, CSMethod callee) {
            super(callSite, callee);
        }
    }

    private interface HashRead {

        void read(EdgeSource source, CSMethod callee);
    }

    private static final class LoggedSource implements EdgeSource {

        private final int id;

        private final HashRead log;

        private LoggedSource(int id, HashRead log) {
            this.id = id;
            this.log = log;
        }

        @Override
        public Edge<CSCallSite, CSMethod> edge(CSCallSite callSite, CSMethod callee) {
            return new LoggedEdge(callSite, callee, this);
        }

        @Override
        public int edgeHashCode(CSCallSite callSite, CSMethod callee) {
            log.read(this, callee);
            return callee.hashCode() * 31 + id;
        }

        @Override
        public boolean propagatesExceptions() {
            return false;
        }

        @Override
        public boolean equals(Object o) {
            return this == o;
        }

        @Override
        public int hashCode() {
            return id;
        }
    }

    private static final class LoggedEdge extends OtherEdge<CSCallSite, CSMethod>
            implements SourcedEdge {

        private final LoggedSource source;

        private LoggedEdge(CSCallSite callSite, CSMethod callee, LoggedSource source) {
            super(callSite, callee);
            this.source = source;
        }

        @Override
        public EdgeSource getSource() {
            return source;
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof LoggedEdge that && super.equals(o) && source == that.source;
        }

        @Override
        public int hashCode() {
            return source.edgeHashCode(getCallSite(), getCallee());
        }
    }
}
