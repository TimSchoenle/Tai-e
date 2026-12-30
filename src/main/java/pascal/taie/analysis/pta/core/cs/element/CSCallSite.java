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

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.CallGraphs;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.util.collection.SetEx;

import java.util.AbstractSet;
import java.util.Arrays;
import java.util.Collections;
import java.util.ConcurrentModificationException;
import java.util.Iterator;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;

/**
 * Represents context-sensitive call sites.
 */
public class CSCallSite extends AbstractCSElement {

    private final Invoke callSite;

    /**
     * Context-sensitive method which contains this CS call site.
     */
    private final CSMethod container;

    /**
     * The stored call edges from this call site (those not in its hubs):
     * null if there is none, the callee ({@link CSMethod}) while the only
     * one is a plain edge, otherwise a {@link CallSiteEdges} (few of the
     * millions of call sites have more than one edge). Add-only, so it
     * never goes back to an earlier form.
     */
    private @Nullable Object edges;

    /**
     * The call hubs this call site is a member of (option
     * {@code call-hubs}), in join order; null if none.
     */
    private CallHub @Nullable [] hubs;

    /**
     * Exceptions that the exception analysis found this call site may
     * throw; null until it finds the first.
     */
    private SetEx<CSObj> thrownExceptions;

    /**
     * The number {@link EdgeChunks} gave this call site; 0 until it does.
     */
    int chunkNumber;

    CSCallSite(Invoke callSite, Context context, CSMethod container) {
        super(context);
        this.callSite = callSite;
        this.container = container;
    }

    /**
     * @return this call site under another context, to ask a context selector
     * with: it belongs to no {@link CSManager} and must not be kept.
     */
    public CSCallSite under(Context context) {
        return new CSCallSite(callSite, context, container);
    }

    /**
     * @return the call site (without context).
     */
    public Invoke getCallSite() {
        return callSite;
    }

    public CSMethod getContainer() {
        return container;
    }

    /**
     * Adds a stored edge; refuses a plain edge that one of the call
     * site's hubs already holds.
     */
    public boolean addEdge(Edge<CSCallSite, CSMethod> edge) {
        return addEdge(edge, null);
    }

    /**
     * {@link #addEdge(Edge)}, which may put sourced edges in the pages of
     * {@code pages} (option {@code call-site-pages}) if it is not null.
     */
    public boolean addEdge(Edge<CSCallSite, CSMethod> edge, @Nullable CallSitePages pages) {
        if (hubs != null && isPlainEdge(edge) && hubsContain(edge.getCallee())) {
            return false;
        }
        Object stored = edges;
        if (stored instanceof CallSiteEdges set) {
            return set.add(edge, pages);
        }
        if (isPlainEdge(edge)) {
            if (stored == null) {
                edges = edge.getCallee();
                return true;
            }
            if (stored == edge.getCallee()) {
                return false;
            }
        }
        CallSiteEdges set = stored == null
                ? new CallSiteEdges(this, plainKind())
                : new CallSiteEdges(this, plainKind(), (CSMethod) stored);
        boolean added = set.add(edge, pages);
        edges = set;
        return added;
    }

    /**
     * @return whether this call site already has the edge
     * {@code new Edge<>(kind, this, callee)}, stored or in one of its hubs
     * (announced or not), checked without allocating it. Answers false
     * (unknown) unless {@code kind} is this call site's own kind,
     * {@link CallGraphs#findCallKind(Invoke)}.
     */
    public boolean hasPlainEdge(CallKind kind, CSMethod callee) {
        Object stored = edges;
        if (stored instanceof CallSiteEdges set
                ? set.containsPlain(kind, callee)
                : stored != null && stored == callee && kind == plainKind()) {
            return true;
        }
        return hubs != null && kind == CallGraphs.findCallKind(callSite) && hubsContain(callee);
    }

    /**
     * @return whether one of the hubs of this call site has {@code callee}
     * as a target
     */
    private boolean hubsContain(CSMethod callee) {
        for (CallHub hub : hubs) {
            if (hub.contains(callee)) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return whether a plain edge to {@code callee} of kind {@code kind}
     * could be held by a hub of this call site: {@code kind} is the call
     * site's own kind
     */
    public boolean isOwnPlainKind(CallKind kind) {
        return callSite != null && kind == CallGraphs.findCallKind(callSite);
    }

    /**
     * @return the number of hubs this call site is a member of
     */
    public int getHubCount() {
        return hubs == null ? 0 : hubs.length;
    }

    /**
     * Appends {@code hub}; for {@link CallHub#beginJoin} only.
     */
    void addHub(CallHub hub) {
        CallHub[] old = hubs;
        if (old == null) {
            hubs = new CallHub[] {hub};
        } else {
            CallHub[] grown = Arrays.copyOf(old, old.length + 1);
            grown[old.length] = hub;
            hubs = grown;
        }
    }

    /**
     * @return whether this call site already has the sourced edge
     * {@code source.edge(this, callee)}, checked without allocating it.
     * @throws NullPointerException if {@code source} is null: a null source
     * would ask for a plain edge ({@link #hasPlainEdge})
     */
    public boolean hasSourcedEdge(EdgeSource source, CSMethod callee) {
        Objects.requireNonNull(source, "source");
        return edges instanceof CallSiteEdges set && set.containsSourced(source, callee);
    }

    /**
     * @return a live, unmodifiable view of the call edges from this call
     * site. A plain edge (of class {@link Edge}, of this call site's own
     * kind) and a {@link SourcedEdge} are held without their objects and
     * rebuilt on each read, so the view returns equal, but not the same,
     * edge objects across reads.
     */
    public Set<Edge<CSCallSite, CSMethod>> getEdges() {
        return new HubbedEdges();
    }

    private static final CallHub[] NO_HUBS = {};

    /**
     * @return the current hubs of this call site, never null
     */
    private CallHub[] hubsNow() {
        CallHub[] refs = hubs;
        return refs == null ? NO_HUBS : refs;
    }

    /**
     * The live edge view of a call site: the stored edges, then per hub its
     * targets announced to this call site, in hub order; every read sees the
     * hubs of that moment, so a view taken before the first hub shows the
     * hub edges added later. Hub targets are disjoint from the stored plain
     * edges and from each other.
     */
    private final class HubbedEdges extends AbstractSet<Edge<CSCallSite, CSMethod>> {

        @Override
        public int size() {
            Object stored = edges;
            int size = stored instanceof CallSiteEdges set
                    ? set.size()
                    : stored == null ? 0 : 1;
            for (CallHub hub : hubsNow()) {
                size += hub.visibleTargets(CSCallSite.this);
            }
            return size;
        }

        @Override
        public boolean contains(Object o) {
            Object stored = edges;
            if (stored instanceof CallSiteEdges set && set.contains(o)) {
                return true;
            }
            if (!(o instanceof Edge<?, ?> edge) || !isPlainEdge(edge)
                    || !(edge.getCallee() instanceof CSMethod callee)) {
                return false;
            }
            if (stored == callee) {
                return true;
            }
            for (CallHub hub : hubsNow()) {
                int i = hub.indexOf(callee);
                if (i >= 0) {
                    return i < hub.visibleTargets(CSCallSite.this);
                }
            }
            return false;
        }

        @Override
        public Iterator<Edge<CSCallSite, CSMethod>> iterator() {
            Iterator<Edge<CSCallSite, CSMethod>> stored = storedIterator();
            CallHub[] refs = hubsNow();
            return new Iterator<>() {
                private int hubIndex;
                private int target;

                @Override
                public boolean hasNext() {
                    if (stored.hasNext()) {
                        return true;
                    }
                    while (hubIndex < refs.length) {
                        if (target < refs[hubIndex].visibleTargets(CSCallSite.this)) {
                            return true;
                        }
                        ++hubIndex;
                        target = 0;
                    }
                    return false;
                }

                @Override
                public Edge<CSCallSite, CSMethod> next() {
                    if (stored.hasNext()) {
                        return stored.next();
                    }
                    if (!hasNext()) {
                        throw new NoSuchElementException();
                    }
                    return refs[hubIndex].edge(CSCallSite.this, target++);
                }
            };
        }
    }

    /**
     * @return an iterator over the stored edges of this moment, fail-fast
     * against the ones added later.
     */
    private Iterator<Edge<CSCallSite, CSMethod>> storedIterator() {
        Object stored = edges;
        if (stored instanceof CallSiteEdges set) {
            return set.iterator();
        }
        return stored == null
                ? Collections.emptyIterator()
                : new SingleIterator((CSMethod) stored);
    }

    /**
     * Iterator over the only stored edge, the plain one to {@link #callee}.
     */
    private final class SingleIterator implements Iterator<Edge<CSCallSite, CSMethod>> {

        private final CSMethod callee;

        private boolean read;

        private SingleIterator(CSMethod callee) {
            this.callee = callee;
        }

        @Override
        public boolean hasNext() {
            return !read;
        }

        @Override
        public Edge<CSCallSite, CSMethod> next() {
            if (edges != callee) {
                // an edge was added
                throw new ConcurrentModificationException();
            }
            if (read) {
                throw new NoSuchElementException();
            }
            read = true;
            return plainEdgeTo(callee);
        }
    }

    /**
     * @return whether {@code edge} is a plain edge of this call site, which
     * {@link CSMethod} holds as the call site alone.
     */
    boolean isPlainEdge(Edge<?, ?> edge) {
        // the class first: other edges then need no read of the invocation
        return edge.getClass() == Edge.class
                && CallSiteEdges.isPlain(this, plainKind(), edge);
    }

    /**
     * @return the source of {@code edge} if it is a sourced edge of this
     * call site, which {@link CSMethod} holds as the call site and the
     * source; otherwise null.
     */
    @Nullable
    EdgeSource sourceOf(Edge<CSCallSite, CSMethod> edge) {
        return CallSiteEdges.sourceOf(this, edge);
    }

    /**
     * @return the one-byte code by which {@link #sourceByCode} finds
     * {@code source}, a source of an edge from this call site, for life;
     * {@link SourceCodes#ESCAPE} if it has none (yet).
     */
    int codeOf(EdgeSource source) {
        return edges instanceof CallSiteEdges set ? set.codeOf(source) : SourceCodes.ESCAPE;
    }

    /**
     * @return the source for which {@link #codeOf} gave {@code code}.
     */
    EdgeSource sourceByCode(int code) {
        if (!(edges instanceof CallSiteEdges set)) {
            throw new IllegalStateException("no code was given at " + this);
        }
        return set.sourceByCode(code);
    }

    /**
     * @return the kind of {@link #plainEdgeTo plainEdgeTo(callee)}, without
     * building the edge; null if no edge of this call site is plain.
     */
    @Nullable
    CallKind plainKind() {
        return callSite == null ? null : CallGraphs.findCallKind(callSite);
    }

    /**
     * @return a new plain edge from this call site to {@code callee}.
     */
    Edge<CSCallSite, CSMethod> plainEdgeTo(CSMethod callee) {
        return new Edge<>(plainKind(), this, callee);
    }

    /**
     * Adds the sources of the edges from this call site to {@code census}.
     */
    void census(EdgeSourceCensus census) {
        if (edges instanceof CallSiteEdges set) {
            set.census(census);
        }
    }

    /**
     * @return the live set of exceptions that the exception analysis found
     * this call site may throw, or null if it found none yet; only that
     * analysis changes it.
     */
    public SetEx<CSObj> getThrownExceptions() {
        return thrownExceptions;
    }

    /**
     * Sets the set of exceptions this call site may throw; for the
     * exception analysis, once per call site.
     */
    public void setThrownExceptions(SetEx<CSObj> thrownExceptions) {
        this.thrownExceptions = thrownExceptions;
    }

    @Override
    public String toString() {
        return context + ":" + callSite;
    }
}
