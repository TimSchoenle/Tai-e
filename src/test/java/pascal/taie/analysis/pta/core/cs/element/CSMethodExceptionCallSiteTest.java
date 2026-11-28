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

import java.lang.management.ManagementFactory;
import java.util.HashSet;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link CSMethod#exceptionCallSiteAt} answers what the edge that
 * {@link CSMethod#getEdge} builds answers, without building it.
 */
class CSMethodExceptionCallSiteTest {

    private final Context context = new TrieContext.Factory<>().getEmptyContext();

    private final CSMethod callee = new CSMethod(null, context);

    /**
     * One edge of each stored form: edge objects of a regular kind, of an
     * other kind that keeps the default and one that propagates, and
     * sourced edges whose source says false and true.
     */
    private void addEveryForm() {
        callee.addEdge(new Edge<>(CallKind.STATIC, site(), callee));
        callee.addEdge(new Edge<>(CallKind.OTHER, site(), callee));
        callee.addEdge(new Silent(site(), callee));
        callee.addEdge(new Passing(site(), callee));
        callee.addEdge(new SourcedCallEdgesTest.TestSource(1, 7).edge(site(), callee));
        callee.addEdge(new PassingSource().edge(site(), callee));
    }

    @Test
    void answersWhatTheBuiltEdgeAnswers() {
        addEveryForm();
        int propagating = 0;
        for (int i = 0; i < callee.getEdgeCount(); ++i) {
            Edge<CSCallSite, CSMethod> edge = callee.getEdge(i);
            CSCallSite expected = CSMethod.propagatesExceptions(edge)
                    ? edge.getCallSite() : null;
            assertSame(expected, callee.exceptionCallSiteAt(i), "edge " + i + " " + edge);
            if (expected != null) {
                ++propagating;
            }
        }
        // STATIC, Passing, PassingSource
        assertEquals(3, propagating);
        assertThrows(IndexOutOfBoundsException.class,
                () -> callee.exceptionCallSiteAt(callee.getEdgeCount()));
    }

    @Test
    void readsNoEdgeObject() {
        for (int i = 0; i < 4; ++i) {
            callee.addEdge(new PassingSource().edge(site(), callee));
            callee.addEdge(new SourcedCallEdgesTest.TestSource(i, i).edge(site(), callee));
        }
        com.sun.management.ThreadMXBean threads =
                (com.sun.management.ThreadMXBean) ManagementFactory.getThreadMXBean();
        long thread = Thread.currentThread().getId();
        int n = callee.getEdgeCount();
        int found = 0;
        long before = threads.getThreadAllocatedBytes(thread);
        for (int round = 0; round < 1000; ++round) {
            for (int i = 0; i < n; ++i) {
                if (callee.exceptionCallSiteAt(i) != null) {
                    ++found;
                }
            }
        }
        long allocated = threads.getThreadAllocatedBytes(thread) - before;
        assertEquals(4000, found);
        // 8000 reads; one edge object each would take at least 24 bytes
        assertTrue(allocated < 8192, "allocated " + allocated + " bytes");
    }

    @Test
    void distinctCallSitesOnlyWithoutSourcedEdgesOrEdgeObjects() {
        assertTrue(callee.hasDistinctCallSites());
        CSMethod withObject = new CSMethod(null, context);
        withObject.addEdge(new Edge<>(CallKind.STATIC, site(), withObject));
        assertFalse(withObject.hasDistinctCallSites());
        CSMethod withSource = new CSMethod(null, context);
        withSource.addEdge(new PassingSource().edge(site(), withSource));
        assertFalse(withSource.hasDistinctCallSites());
    }

    @Test
    void lazyHashEqualsForEqualEdges() {
        CSCallSite site = site();
        Edge<CSCallSite, CSMethod> a = new Edge<>(CallKind.STATIC, site, callee);
        Edge<CSCallSite, CSMethod> b = new Edge<>(CallKind.STATIC, site, callee);
        assertEquals(a, b);
        assertEquals(a.hashCode(), b.hashCode());
        assertEquals(a.hashCode(), a.hashCode());
        Set<Edge<CSCallSite, CSMethod>> set = new HashSet<>();
        assertTrue(set.add(a));
        assertFalse(set.add(b));
        assertTrue(set.contains(new Edge<>(CallKind.STATIC, site, callee)));
        assertFalse(set.contains(new Edge<>(CallKind.VIRTUAL, site, callee)));
    }

    private CSCallSite site() {
        return new CSCallSite(null, context, new CSMethod(null, context));
    }

    /**
     * An other edge that keeps the default: propagates no exception.
     */
    private static final class Silent extends OtherEdge<CSCallSite, CSMethod> {
        private Silent(CSCallSite callSite, CSMethod callee) {
            super(callSite, callee);
        }
    }

    private static final class Passing extends OtherEdge<CSCallSite, CSMethod> {

        private Passing(CSCallSite callSite, CSMethod callee) {
            super(callSite, callee);
        }

        @Override
        public boolean propagatesExceptions() {
            return true;
        }
    }

    /**
     * A source of edges that propagate exceptions; all instances equal.
     */
    private static final class PassingSource implements EdgeSource {

        @Override
        public Edge<CSCallSite, CSMethod> edge(CSCallSite callSite, CSMethod callee) {
            return new PassingSourcedEdge(callSite, callee, this);
        }

        @Override
        public int edgeHashCode(CSCallSite callSite, CSMethod callee) {
            return new PassingSourcedEdge(callSite, callee, this).hashCode();
        }

        @Override
        public boolean propagatesExceptions() {
            return true;
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof PassingSource;
        }

        @Override
        public int hashCode() {
            return 1;
        }
    }

    private static final class PassingSourcedEdge extends OtherEdge<CSCallSite, CSMethod>
            implements SourcedEdge {

        private final PassingSource source;

        private PassingSourcedEdge(CSCallSite callSite, CSMethod callee, PassingSource source) {
            super(callSite, callee);
            this.source = source;
        }

        @Override
        public EdgeSource getSource() {
            return source;
        }

        @Override
        public boolean propagatesExceptions() {
            return true;
        }
    }
}
