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
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Queue;
import java.util.Random;
import java.util.Set;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The callers' one-byte source codes against copies of the classes before
 * them ({@link ReferenceCallSiteEdges}, {@link ReferenceCallers}): the same
 * edges in the same order with the same source objects at every reader, the
 * same answer of each add, and the same sequence of {@code hashCode},
 * {@code equals} and {@code edgeHashCode} calls on the sources, so that no
 * first hash code moves.
 */
class CallerSourceCodesTest {

    private final Context context = new TrieContext.Factory<>().getEmptyContext();

    private final CSMethod caller = new CSMethod(null, context);

    /**
     * One world: the real classes or the copies, with sources of its own
     * that log the calls they receive.
     */
    private final class World {

        private final boolean real;

        private final List<String> log = new ArrayList<>();

        private final Map<CSCallSite, ReferenceCallSiteEdges> sites = new IdentityHashMap<>();

        private final Map<CSMethod, ReferenceCallers> callees = new IdentityHashMap<>();

        private final List<LoggedSource> pool = new ArrayList<>();

        private int tags;

        private World(boolean real) {
            this.real = real;
        }

        private LoggedSource source(int id, boolean propagates) {
            return new LoggedSource(id, id % 7, tags++, propagates, log);
        }

        private boolean add(Edge<CSCallSite, CSMethod> edge) {
            CSCallSite site = edge.getCallSite();
            return real ? site.addEdge(edge)
                    : sites.computeIfAbsent(site,
                            s -> new ReferenceCallSiteEdges(s, s.plainKind())).add(edge);
        }

        private void addToCallee(Edge<CSCallSite, CSMethod> edge) {
            CSMethod callee = edge.getCallee();
            if (real) {
                callee.addEdge(edge);
            } else {
                callers(callee).addEdge(edge);
            }
        }

        private ReferenceCallers callers(CSMethod callee) {
            return callees.computeIfAbsent(callee, ReferenceCallers::new);
        }

        private List<Edge<CSCallSite, CSMethod>> out(CSCallSite site) {
            Set<Edge<CSCallSite, CSMethod>> edges = real ? site.getEdges()
                    : sites.getOrDefault(site, new ReferenceCallSiteEdges(site, null));
            return new ArrayList<>(edges);
        }

        private List<Edge<CSCallSite, CSMethod>> in(CSMethod callee) {
            return real ? callee.getEdges() : callers(callee).getEdges();
        }
    }

    private final World actual = new World(true);

    private final World expected = new World(false);

    /** The step of {@link #run}, for the message of a failure. */
    private int step;

    @Test
    void everyReaderSeesWhatItSawBefore() {
        Set<String> forms = Sets.newOrderedSet();
        int[] distincts = {1, 2, 8, 9, 254, 255, 300, 1500};
        for (int distinct : distincts) {
            for (int percentPassing : new int[] {100, 60}) {
                long seed = 31L * distinct + percentPassing;
                CallerSourceCodesTest test = new CallerSourceCodesTest();
                try {
                    forms.addAll(test.run(distinct, percentPassing, new Random(seed)));
                } catch (AssertionError | RuntimeException e) {
                    // the identity hashes of call sites and callees place
                    // the edges, so a repeated run may need other steps
                    throw new AssertionError("distinct " + distinct + ", passing "
                            + percentPassing + ", seed " + seed + ", step " + test.step, e);
                }
            }
        }
        assertEquals(Set.of("CodedSources", "CodedSources to EdgeSource[]",
                "EdgeSource[]", "SparseSources"), forms, "forms seen");
    }

    /**
     * @return the forms of the source stores seen
     */
    private Set<String> run(int distinct, int percentPassing, Random random) {
        int siteCount = distinct < 8 ? 70 : distinct < 200 ? 24 : 6;
        int calleeCount = distinct < 8 ? 90 : 40;
        int steps = distinct < 8 ? 14_000 : 24_000;
        for (int i = 0; i < distinct; ++i) {
            boolean passing = random.nextInt(100) < percentPassing;
            actual.pool.add(actual.source(i, passing));
            expected.pool.add(expected.source(i, passing));
        }
        List<CSCallSite> sites = IntStream.range(0, siteCount).mapToObj(i -> site()).toList();
        List<CSMethod> callees = IntStream.range(0, calleeCount)
                .mapToObj(i -> new CSMethod(null, context)).toList();
        Set<String> forms = Sets.newOrderedSet();
        Set<CSMethod> wasCoded = Collections.newSetFromMap(new IdentityHashMap<>());
        Queue<Runnable> late = new ArrayDeque<>();
        for (step = 0; step < steps; ++step) {
            CSMethod callee = callees.get(random.nextInt(calleeCount));
            CSCallSite site = sites.get(random.nextInt(siteCount));
            int pick = random.nextInt(100);
            // the callees' first edges are partly plain, so that some start
            // sparse; a late phase adds many edges without codes
            boolean detached = step > steps * 3 / 4 && callees.indexOf(callee) % 3 == 0;
            if (detached || pick < 4) {
                // at the callee alone: the source has no code
                CSCallSite fresh = site();
                addToCalleeOnly(fresh, callee, random.nextInt(distinct));
            } else if (pick < 8 || (callees.indexOf(callee) % 5 == 0 && step < steps / 3)) {
                add(new Edge<>(CallKind.VIRTUAL, pick < 4 ? site : site(), callee), late, 0);
            } else if (pick < 10) {
                add(new TestOtherEdge(site, callee), late, 0);
            } else if (pick < 13) {
                // an equal source as another object
                int id = random.nextInt(distinct);
                boolean passing = actual.pool.get(id).propagates;
                addSourced(actual.source(id, passing), expected.source(id, passing),
                        site, callee, late, 0);
            } else {
                int id = random.nextInt(distinct);
                addSourced(actual.pool.get(id), expected.pool.get(id), site, callee, late,
                        random.nextInt(4) == 0 ? 1 + random.nextInt(5) : 0);
            }
            compareAndClearLogs();
            if (step % (steps / 8) == 0 || step == steps - 1) {
                for (CSMethod m : callees) {
                    checkCallee(m);
                    String form = form(m);
                    if (form.equals("CodedSources")) {
                        wasCoded.add(m);
                    } else if (form.equals("EdgeSource[]") && wasCoded.contains(m)) {
                        form = "CodedSources to EdgeSource[]";
                    }
                    if (!form.equals("none")) {
                        forms.add(form);
                    }
                }
                sites.forEach(this::checkSite);
                assertLogsEmpty();
            }
        }
        return forms;
    }

    private void addSourced(LoggedSource real, LoggedSource reference, CSCallSite site,
                            CSMethod callee, Queue<Runnable> late, int delay) {
        Edge<CSCallSite, CSMethod> edge = real.edge(site, callee);
        boolean added = actual.add(edge);
        Edge<CSCallSite, CSMethod> referenceEdge = reference.edge(site, callee);
        assertEquals(expected.add(referenceEdge), added);
        Runnable toCallee = () -> {
            actual.addToCallee(edge);
            expected.addToCallee(referenceEdge);
        };
        finish(toCallee, added, late, delay);
    }

    private void add(Edge<CSCallSite, CSMethod> edge, Queue<Runnable> late, int delay) {
        boolean added = actual.add(edge);
        assertEquals(expected.add(edge), added);
        finish(() -> {
            actual.addToCallee(edge);
            expected.addToCallee(edge);
        }, added, late, delay);
    }

    /**
     * Gives an added edge to its callee: at once, or after later edges were
     * added to the call sites (the code taken is then not the last one).
     */
    private static void finish(Runnable toCallee, boolean added, Queue<Runnable> late, int delay) {
        if (added) {
            late.add(toCallee);
        }
        while (late.size() > delay) {
            late.remove().run();
        }
    }

    private void addToCalleeOnly(CSCallSite site, CSMethod callee, int id) {
        actual.addToCallee(actual.pool.get(id).edge(site, callee));
        expected.addToCallee(expected.pool.get(id).edge(site, callee));
    }

    private void compareAndClearLogs() {
        assertEquals(expected.log, actual.log, "calls on the sources");
        expected.log.clear();
        actual.log.clear();
    }

    /**
     * Asserts that the readers called no method of a source that is logged:
     * no read draws a hash code, before this change and now.
     */
    private void assertLogsEmpty() {
        assertEquals(List.of(), expected.log, "calls of the old readers");
        assertEquals(List.of(), actual.log, "calls of the readers");
    }

    private void checkSite(CSCallSite site) {
        assertSameEdges(expected.out(site), actual.out(site));
    }

    private void checkCallee(CSMethod callee) {
        ReferenceCallers reference = expected.callers(callee);
        List<Edge<CSCallSite, CSMethod>> edges = new ArrayList<>();
        reference.getEdges().forEach(edges::add);
        int n = edges.size();
        assertEquals(n, callee.getEdgeCount());
        assertEquals(reference.hasDistinctCallSites(), callee.hasDistinctCallSites());
        List<Edge<CSCallSite, CSMethod>> byIndex = new ArrayList<>();
        for (int i = 0; i < n; ++i) {
            byIndex.add(callee.getEdge(i));
            assertSame(reference.exceptionCallSiteAt(i), callee.exceptionCallSiteAt(i),
                    "exceptions of edge " + i);
        }
        assertSameEdges(edges, byIndex);
        assertSameEdges(edges, new ArrayList<>(actual.in(callee)));
        assertSameEdges(edges, callee.getEdges().stream().toList());
        assertSameEdges(edges, callee.getEdges().parallelStream().toList());
        List<Edge<CSCallSite, CSMethod>> each = new ArrayList<>();
        callee.getEdges().forEach(each::add);
        assertSameEdges(edges, each);
    }

    /**
     * Asserts that the lists hold the same edges in the same order: the
     * tags of the sources tell the objects apart, equal ones too.
     */
    private static void assertSameEdges(List<Edge<CSCallSite, CSMethod>> expected,
                                        List<Edge<CSCallSite, CSMethod>> actual) {
        assertEquals(expected.size(), actual.size());
        for (int i = 0; i < expected.size(); ++i) {
            Edge<CSCallSite, CSMethod> e = expected.get(i);
            Edge<CSCallSite, CSMethod> a = actual.get(i);
            assertSame(e.getClass(), a.getClass());
            assertSame(e.getKind(), a.getKind());
            assertSame(e.getCallSite(), a.getCallSite());
            assertSame(e.getCallee(), a.getCallee());
            if (e instanceof LoggedEdge logged) {
                LoggedSource source = ((LoggedEdge) a).source;
                assertEquals(logged.source.tag, source.tag);
                assertNotSame(logged.source, source, "each world has its own sources");
            }
        }
    }

    /**
     * The codes of one call site, recorded as they are given, find the same
     * source objects after every later add, across growth of the table and
     * columns that refuse a source (9 sources in 64 slots, 300 in 1024);
     * and they are 1 to 254 for the first 254 sources that get one, then
     * the escape code.
     */
    @Test
    void codesStayForLife() {
        for (int distinct : new int[] {1, 2, 8, 9, 20, 254, 255, 300, 1500}) {
            CSCallSite site = site();
            List<String> log = new ArrayList<>();
            List<LoggedSource> pool = new ArrayList<>();
            for (int i = 0; i < distinct; ++i) {
                pool.add(new LoggedSource(i, i % 7, i, true, log));
            }
            Map<EdgeSource, Integer> given = new IdentityHashMap<>();
            Set<Integer> forms = Sets.newOrderedSet();
            for (int step = 0; step < 6 * distinct + 400; ++step) {
                LoggedSource source = pool.get(step * 7 % distinct);
                assertTrue(site.addEdge(source.edge(site, new CSMethod(null, context))));
                log.clear();
                int code = site.codeOf(source);
                Integer before = given.get(source);
                if (before != null) {
                    assertEquals(before, code, "the code of " + source.tag + " changed");
                } else if (code != SourceCodes.ESCAPE) {
                    assertTrue(code >= 1 && code <= 254 && forms.add(code), "code " + code);
                    given.put(source, code);
                }
                if (step % 50 == 0 || step < 200) {
                    for (LoggedSource s : pool) {
                        Integer c = given.get(s);
                        if (c != null) {
                            assertSame(s, site.sourceByCode(c));
                            assertEquals(c, site.codeOf(s));
                        }
                    }
                }
                assertEquals(List.of(), log, "codes call no method of a source");
            }
            assertEquals(Math.min(distinct, 254), given.size());
        }
    }

    /**
     * A column of 64 slots with 8 sources refuses the ninth: the codes it
     * gave are found beside the array that replaces it, the ninth source
     * has none until the next column, and that one keeps the codes.
     */
    @Test
    void codesOutliveTheColumnThatRefusesASource() {
        CSCallSite site = site();
        List<LoggedSource> pool = new ArrayList<>();
        for (int i = 0; i < 9; ++i) {
            pool.add(new LoggedSource(i, i, i, true, new ArrayList<>()));
        }
        // the 22nd edge makes the table of 64 slots
        for (int i = 0; i < 40; ++i) {
            site.addEdge(pool.get(i % 8).edge(site, new CSMethod(null, context)));
        }
        int[] codes = pool.stream().limit(8).mapToInt(site::codeOf).toArray();
        assertEquals(8, Arrays.stream(codes).distinct().count());
        assertTrue(Arrays.stream(codes).allMatch(code -> code >= 1 && code <= 8));
        LoggedSource ninth = pool.get(8);
        assertTrue(site.addEdge(ninth.edge(site, new CSMethod(null, context))));
        assertEquals(SourceCodes.ESCAPE, site.codeOf(ninth));
        for (int round = 0; round < 60; ++round) {
            for (int i = 0; i < 8; ++i) {
                assertEquals(codes[i], site.codeOf(pool.get(i)));
                assertSame(pool.get(i), site.sourceByCode(codes[i]));
            }
            site.addEdge(ninth.edge(site, new CSMethod(null, context)));
        }
        assertEquals(9, site.codeOf(ninth));
        assertSame(ninth, site.sourceByCode(9));
    }

    /**
     * A callee with a few sources without codes among many with codes is
     * coded, up to an eighth of them.
     */
    @Test
    void aFewSourcesWithoutCodesDoNotPreventCodes() {
        LoggedSource source = actual.source(0, true);
        for (int uncoded : new int[] {4, 40}) {
            CSMethod callee = new CSMethod(null, context);
            for (int i = 0; i < 70; ++i) {
                CSCallSite site = site();
                if (i >= uncoded) {
                    for (int k = 0; k < 50; ++k) {
                        site.addEdge(source.edge(site, new CSMethod(null, context)));
                    }
                }
                site.addEdge(source.edge(site, callee));
                callee.addEdge(source.edge(site, callee));
            }
            assertEquals(uncoded == 4 ? "CodedSources" : "EdgeSource[]", form(callee));
        }
    }

    /**
     * Two equal sources are two codes: the callee must give back the very
     * object that was added.
     */
    @Test
    void equalSourcesHaveTheirOwnCodes() {
        CSCallSite site = site();
        List<String> log = new ArrayList<>();
        LoggedSource first = new LoggedSource(1, 1, 1, true, log);
        LoggedSource second = new LoggedSource(1, 1, 2, true, log);
        for (int i = 0; i < 100; ++i) {
            site.addEdge((i % 2 == 0 ? first : second).edge(site, new CSMethod(null, context)));
        }
        assertEquals(Set.of(1, 2), Set.of(site.codeOf(first), site.codeOf(second)));
        assertSame(first, site.sourceByCode(site.codeOf(first)));
        assertSame(second, site.sourceByCode(site.codeOf(second)));
    }

    /**
     * Coded callers of a method with call hubs: the indices of the stored
     * edges come first, the hub members after them.
     */
    @Test
    void hubMembersFollowTheCodedEdges() {
        CSMethod callee = codedCallee(60, true);
        ReferenceCallers reference = expected.callers(callee);
        assertEquals("CodedSources", form(callee));
        Invoke invoke = new Invoke(null, new InvokeVirtual(null,
                new Var(null, "base", null, 0), List.of()));
        CSMethod[] targets = {callee, new CSMethod(null, context)};
        CallHub hub = CallHub.create(invoke, targets, 0);
        reference.addHub(hub);
        for (int i = 0; i < 5; ++i) {
            hub.beginJoin(site());
            hub.announce();
            hub.announce();
            hub.endJoin();
        }
        assertEquals(reference.getEdgeCount(), callee.getEdgeCount());
        compareAndClearLogs();
        checkCallee(callee);
        assertLogsEmpty();
        assertSame(hub.member(0), callee.exceptionCallSiteAt(60));
        assertSame(hub.member(4), callee.exceptionCallSiteAt(64));
    }

    /**
     * A source that propagates nothing is answered as such among coded
     * ones, whether it was there before the store was coded or came after.
     */
    @Test
    void aSourceThatPropagatesNothingIsSeen() {
        for (int silentAt : new int[] {0, 5, 31, 32, 47, 48, 58, 59}) {
            CallerSourceCodesTest fresh = new CallerSourceCodesTest();
            CSMethod callee = fresh.codedCallee(60, silentAt);
            assertEquals("CodedSources", form(callee), "silent at " + silentAt);
            fresh.compareAndClearLogs();
            fresh.checkCallee(callee);
            fresh.assertLogsEmpty();
            for (int i = 0; i < 60; ++i) {
                assertEquals(i != silentAt, callee.exceptionCallSiteAt(i) != null, "edge " + i);
            }
        }
    }

    /**
     * A wave over coded callers reads no source while all propagate.
     */
    @Test
    void exceptionsReadNoSourceOfCodedCallers() {
        CSMethod callee = codedCallee(60, true);
        for (LoggedSource source : actual.pool) {
            source.propagatesCalls = 0;
        }
        for (int i = 0; i < 60; ++i) {
            assertSame(callee.getEdge(i).getCallSite(), callee.exceptionCallSiteAt(i));
        }
        assertEquals(0, actual.pool.stream().mapToInt(s -> s.propagatesCalls).sum());
    }

    /**
     * The bytes of the source store: coded callers take about a byte each;
     * callers without codes no more than a dense store with its growth, also
     * when they come after many coded ones; a callee of a few keeps the dense
     * store.
     */
    @Test
    void storesTakeTheBytesOfTheBestForm() {
        CSMethod coded = codedCallee(1200, true);
        assertEquals("CodedSources", form(coded));
        long bytes = reverseBytes(coded);
        assertTrue(bytes >= 1200 && bytes < 1200 * 9 / 8 + 150, bytes + " bytes");

        CSMethod few = codedCallee(20, true);
        assertEquals("EdgeSource[]", form(few));

        // codes for the first edges only, then none: 8 bytes and the growth
        // of the side store would exceed the dense store
        LoggedSource source = actual.pool.get(0);
        for (int i = 0; i < 4000; ++i) {
            coded.addEdge(source.edge(site(), coded));
        }
        assertEquals("EdgeSource[]", form(coded));
        bytes = reverseBytes(coded);
        assertTrue(bytes <= 5200 * 6 + 100, bytes + " bytes");

        CSMethod uncoded = new CSMethod(null, context);
        for (int i = 0; i < 5200; ++i) {
            uncoded.addEdge(source.edge(site(), uncoded));
            if (i == 59 || i == 5199) {
                assertEquals("EdgeSource[]", form(uncoded));
            }
        }
    }

    /**
     * A callee whose sourced edges are few keeps the sparse store.
     */
    @Test
    void fewSourcesAmongManyPlainEdgesStaySparse() {
        CSMethod callee = new CSMethod(null, context);
        LoggedSource source = actual.source(0, true);
        for (int i = 0; i < 2000; ++i) {
            CSCallSite site = site();
            callee.addEdge(i % 40 == 39
                    ? source.edge(site, callee)
                    : new Edge<>(CallKind.VIRTUAL, site, callee));
        }
        assertEquals("SparseSources", form(callee));
        for (int i = 0; i < 2000; ++i) {
            assertEquals(i % 40 == 39, callee.getEdge(i) instanceof LoggedEdge);
        }
    }

    private CSMethod codedCallee(int edges, boolean allPass) {
        return codedCallee(edges, allPass ? -1 : 0);
    }

    /**
     * @return a callee, in both worlds, of {@code edges} edges whose sources
     * all have codes: each of three sources from call sites that had 99
     * sourced edges before; the edge {@code silentAt} has a source that
     * propagates nothing.
     */
    private CSMethod codedCallee(int edges, int silentAt) {
        CSMethod callee = new CSMethod(null, context);
        actual.pool.clear();
        expected.pool.clear();
        for (int i = 0; i < 4; ++i) {
            actual.pool.add(actual.source(i, i != 3));
            expected.pool.add(expected.source(i, i != 3));
        }
        CSCallSite site = site();
        for (int i = 0; i < edges; ++i) {
            if (i % 3 == 0) {
                site = site();
                for (int k = 0; k < 100; ++k) {
                    CSMethod other = new CSMethod(null, context);
                    actual.add(actual.pool.get(k % 4).edge(site, other));
                    expected.add(expected.pool.get(k % 4).edge(site, other));
                }
            }
            int id = i == silentAt ? 3 : i % 3;
            addSourced(actual.pool.get(id), expected.pool.get(id), site, callee,
                    new ArrayDeque<>(), 0);
        }
        return callee;
    }

    private static long reverseBytes(CSMethod callee) {
        EdgeSourceCensus census = new EdgeSourceCensus();
        census.add(callee);
        assertTrue(census.toString().contains(" reverse_edges=" + callee.getEdgeCount() + " "),
                census.toString());
        return census.reverseBytes();
    }

    /**
     * @return the simple name of the class of the source store of
     * {@code callee}, "none" without one
     */
    private static String form(CSMethod callee) {
        try {
            Field sources = CSMethod.class.getDeclaredField("sources");
            sources.setAccessible(true);
            Object store = sources.get(callee);
            return store == null ? "none" : store.getClass().getSimpleName();
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    private CSCallSite site() {
        Var base = new Var(null, "base", null, 0);
        return new CSCallSite(new Invoke(null, new InvokeVirtual(null, base, List.of())),
                context, caller);
    }

    private static final class TestOtherEdge extends OtherEdge<CSCallSite, CSMethod> {

        private TestOtherEdge(CSCallSite callSite, CSMethod callee) {
            super(callSite, callee);
        }
    }

    /**
     * A source whose equality is its id and whose hash may collide; its tag
     * tells the objects of one world apart and is the same for its twin in
     * the other one.
     */
    private static final class LoggedSource implements EdgeSource {

        private final int id;

        private final int hash;

        private final int tag;

        private final boolean propagates;

        private final List<String> log;

        private int propagatesCalls;

        private LoggedSource(int id, int hash, int tag, boolean propagates, List<String> log) {
            this.id = id;
            this.hash = hash;
            this.tag = tag;
            this.propagates = propagates;
            this.log = log;
        }

        @Override
        public Edge<CSCallSite, CSMethod> edge(CSCallSite callSite, CSMethod callee) {
            return new LoggedEdge(callSite, callee, this);
        }

        @Override
        public int edgeHashCode(CSCallSite callSite, CSMethod callee) {
            log.add("edge hash " + tag);
            return Arrays.hashCode(new Object[] {callSite, callee}) * 31 + hash;
        }

        @Override
        public boolean propagatesExceptions() {
            ++propagatesCalls;
            return propagates;
        }

        @Override
        public boolean equals(Object o) {
            log.add("equals " + tag + " " + ((LoggedSource) o).tag);
            return id == ((LoggedSource) o).id;
        }

        @Override
        public int hashCode() {
            log.add("hash " + tag);
            return hash;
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
        public boolean propagatesExceptions() {
            return source.propagates;
        }
    }
}
