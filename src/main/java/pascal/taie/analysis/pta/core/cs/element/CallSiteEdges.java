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
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.util.Hashes;
import pascal.taie.util.collection.OpenHashSet;

import java.util.AbstractSet;
import java.util.Arrays;
import java.util.Collections;
import java.util.ConcurrentModificationException;
import java.util.IdentityHashMap;
import java.util.Iterator;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;

/**
 * Add-only set of the call edges out of one call site, laid out exactly as
 * an {@link OpenHashSet} of the same edges: up to
 * {@link OpenHashSet#SMALL_LIMIT} edges a dense insertion-ordered array,
 * then an open-addressing table with linear probing on the edges' hash
 * codes. So the slots, and the iteration order, equal those of an
 * {@link OpenHashSet} that receives the same {@link #add} calls.
 * <p>
 * A plain edge (see {@link #isPlain}) is held as its callee alone, a
 * sourced edge (see {@link #sourceOf}) as its callee and, at the same index
 * of a parallel source store, its {@link EdgeSource}; both are rebuilt on
 * read as an equal edge of the same class, with the same hash code. Every
 * other edge is held as the object that was added. Membership follows
 * {@link Edge#equals}: a plain edge never equals another edge, two plain
 * edges are equal exactly when their callees are the same, and two sourced
 * edges exactly when their callees are the same and their sources equal.
 */
final class CallSiteEdges extends AbstractSet<Edge<CSCallSite, CSMethod>> {

    private static final Object[] EMPTY = {};

    private final CSCallSite site;

    /**
     * Kind of the plain edges of {@link #site}; null if its invoke has no
     * known kind, then no edge is plain.
     */
    private final @Nullable CallKind plainKind;

    /**
     * Each element is a {@link CSMethod} (the callee of a plain edge, or of
     * a sourced edge if {@link #sources} holds a source at its index) or an
     * {@link Edge}.
     */
    private Object[] table = EMPTY;

    /**
     * The sources of the sourced edges. While {@link #table} is empty: the
     * {@link EdgeSource} of {@link #single}, or null if it is not a sourced
     * edge. Otherwise null while no sourced edge is in {@link #table}, else
     * a store as long as {@link #table} with the sources at the indices of
     * their callees: a {@link SourceColumn} for a hashed table of at least
     * {@value #COLUMN_MIN_CAPACITY} slots while its codes fit, else an
     * {@code EdgeSource[]}, in a {@link RefusedSources} if a column gave
     * way to it (see {@link #storeSource}). Or, with the option
     * {@code call-site-pages}, the {@link SitePages} that hold all sourced
     * edges, which are then not in {@link #table}. One field for all, so that
     * the set takes no more space than without sourced edges.
     */
    private @Nullable Object sources;

    /**
     * Tables of at least this many slots keep their sources in a
     * {@link SourceColumn}; smaller ones (dense tables of at most
     * {@link OpenHashSet#SMALL_LIMIT} slots among them) in an
     * {@code EdgeSource[]}. A column without the call site's stable codes
     * never takes more bytes than the array (it refuses a source that would
     * make it so; with those codes it may), but it saves little in a small
     * table: at 16 slots the array takes 80 bytes and a column at
     * least 112, at 32 slots 144 against at least 128, at 64 slots 272
     * against 160 for up to three distinct sources (see
     * {@link SourceColumn#bytes}).
     */
    private static final int COLUMN_MIN_CAPACITY = 64;

    /**
     * In verify mode, the adds after which all edges are compared.
     */
    private static final int VERIFY_ALL = 1 << 10;

    /**
     * The only element while {@link #table} is empty and one edge is held.
     */
    private Object single;

    /**
     * Number of edges held; as the set is add-only, it also counts the
     * modifications, for the iterators' fail-fast check.
     */
    private int size;

    CallSiteEdges(CSCallSite site, @Nullable CallKind plainKind) {
        this.site = site;
        this.plainKind = plainKind;
    }

    /**
     * A set that holds the plain edge to {@code callee}.
     */
    CallSiteEdges(CSCallSite site, CallKind plainKind, CSMethod callee) {
        this(site, plainKind);
        single = callee;
        size = 1;
    }

    /**
     * @return whether {@code edge} is a plain edge of this call site: of
     * class {@link Edge} itself, of the call site's own kind, from this call
     * site to a {@link CSMethod}. Such an edge equals
     * {@link #plainEdge plainEdge(edge.getCallee())}.
     */
    private boolean isPlain(Edge<?, ?> edge) {
        return isPlain(site, plainKind, edge);
    }

    /**
     * {@link #isPlain(Edge)} of the call site {@code site} with the plain
     * kind {@code plainKind}.
     */
    static boolean isPlain(CSCallSite site, @Nullable CallKind plainKind, Edge<?, ?> edge) {
        return plainKind != null
                && edge.getClass() == Edge.class
                && edge.getKind() == plainKind
                && edge.getCallSite() == site
                && edge.getCallee() instanceof CSMethod;
    }

    /**
     * @return a new plain edge from this call site to {@code callee}.
     */
    private Edge<CSCallSite, CSMethod> plainEdge(CSMethod callee) {
        return new Edge<>(plainKind, site, callee);
    }

    /**
     * @return {@link #sourceOf(CSCallSite, Edge)} of this call site.
     */
    @Nullable
    private EdgeSource sourceOf(Edge<?, ?> edge) {
        return sourceOf(site, edge);
    }

    /**
     * @return the source of {@code edge} if it is a sourced edge of
     * {@code site}: a {@link SourcedEdge} with a source, from that call site
     * to a {@link CSMethod}; otherwise null. Such an edge equals
     * {@code sourceOf(site, edge).edge(site, edge.getCallee())}.
     */
    static @Nullable EdgeSource sourceOf(CSCallSite site, Edge<?, ?> edge) {
        return edge instanceof SourcedEdge sourced
                && edge.getCallSite() == site
                && edge.getCallee() instanceof CSMethod
                ? sourced.getSource()
                : null;
    }

    @Override
    public boolean add(Edge<CSCallSite, CSMethod> edge) {
        return add(edge, null);
    }

    /**
     * @param shared what the pages of many sourced edges are shared in, or
     *               null for edges that keep to the table
     */
    boolean add(Edge<CSCallSite, CSMethod> edge, @Nullable CallSitePages shared) {
        Objects.requireNonNull(edge, "CallSiteEdges does not permit null");
        EdgeSource source = sourceOf(edge);
        Object e = source != null ? edge.getCallee() : compact(edge);
        if (sources instanceof SitePages pages) {
            return addToPages(pages, edge, e, source);
        }
        if (shared != null && (size + 1) * 3L > table.length * 2L
                && table.length >= shared.minCapacity
                && sources instanceof SourceColumn column
                && column.sourceCount() <= SitePages.MAX_SOURCES) {
            if (table[findSlot(table, sources, e, source)] != null) {
                return false;
            }
            return addToPages(toPages(shared, column), edge, e, source);
        }
        return addToTable(e, source);
    }

    /**
     * The edges in {@link #table}: all but those in pages.
     */
    private int tableSize() {
        return sources instanceof SitePages pages ? size - pages.size() : size;
    }

    private boolean addToPages(SitePages pages, Edge<CSCallSite, CSMethod> edge,
                               Object e, @Nullable EdgeSource source) {
        boolean added;
        if (source == null) {
            added = addToTable(e, null);
        } else {
            CSMethod callee = (CSMethod) e;
            if (containsInPages(pages, source, callee)) {
                added = false;
            } else if (pages.fits(source)) {
                pages.add(source, callee);
                ++size;
                pages.shared().sealIfMany();
                added = true;
            } else {
                toTable(pages);
                added = addToTable(e, source);
            }
        }
        CallSiteEdges shadow = pages.shadow;
        if (shadow != null) {
            verify(added == shadow.add(edge), "another answer to add");
            verify(size == shadow.size, "another size");
            if (added && size % VERIFY_ALL == 0) {
                verify(equals(shadow), "other edges");
            }
        }
        return added;
    }

    private static void verify(boolean holds, String what) {
        if (!holds) {
            throw new IllegalStateException("call site pages: " + what);
        }
    }

    /**
     * Whether the pages hold the edge. Reads the hash codes of the edge that
     * a table would read here for the first time, so that each object draws
     * its identity hash code at the same place.
     */
    private boolean containsInPages(SitePages pages, EdgeSource source, CSMethod callee) {
        if (!pages.hashesRead(source, callee)) {
            hash(callee, source);
        }
        boolean held = pages.contains(source, callee);
        CallSiteEdges shadow = pages.shadow;
        if (shadow != null) {
            verify(held == shadow.containsSourced(source, callee), "another answer");
        }
        return held;
    }

    /**
     * Moves the sourced edges of {@link #table} into pages.
     */
    private SitePages toPages(CallSitePages shared, SourceColumn column) {
        CallSiteEdges shadow = null;
        if (CallSitePages.verify) {
            shadow = new CallSiteEdges(site, plainKind);
            shadow.addAll(this);
        }
        SitePages pages = new SitePages(shared, column.siteCodes(), shadow);
        Object[] old = table;
        int all = size;
        table = new Object[1];
        sources = pages;
        size = 0;
        for (int i = 0; i < old.length; ++i) {
            Object e = old[i];
            if (e != null) {
                EdgeSource source = column.get(i);
                if (source == null) {
                    addToTable(e, null);
                } else {
                    pages.add(source, (CSMethod) e);
                    ++size;
                }
            }
        }
        size = all;
        return pages;
    }

    /**
     * Moves the edges in pages into a table, for a site with too many sources.
     */
    private void toTable(SitePages pages) {
        Object[] old = table;
        int capacity = COLUMN_MIN_CAPACITY;
        while ((size + 1) * 3L > capacity * 2L) {
            capacity *= 2;
        }
        Object[] fresh = new Object[capacity];
        Object freshSources = null;
        SourceCodes siteCodes = pages.siteCodes();
        for (Object e : old) {
            if (e != null) {
                fresh[findSlot(fresh, freshSources, e, null)] = e;
            }
        }
        for (SitePages.Cursor cursor = pages.new Cursor(); cursor.hasNext(); ) {
            EdgeSource source = cursor.source();
            CSMethod callee = cursor.next();
            int slot = findSlot(fresh, freshSources, callee, source);
            fresh[slot] = callee;
            freshSources = storeSource(freshSources, siteCodes, capacity, slot, source);
        }
        pages.shared().removeSite(pages);
        table = fresh;
        sources = freshSources;
    }

    private boolean addToTable(Object e, @Nullable EdgeSource source) {
        if (table == EMPTY) {
            return addToSingle(e, source);
        }
        int slot;
        if (isDense()) {
            if (containsDense(e, source)) {
                return false;
            }
            int held = tableSize();
            if (held < OpenHashSet.SMALL_LIMIT) {
                if (held == table.length) {
                    int capacity = Math.max(1,
                            Math.min(OpenHashSet.SMALL_LIMIT, held * 2));
                    table = Arrays.copyOf(table, capacity);
                    if (sources instanceof EdgeSource[] srcs) {
                        sources = Arrays.copyOf(srcs, capacity);
                    }
                }
                slot = held;
            } else {
                rehash(OpenHashSet.SMALL_LIMIT * 2);
                slot = findSlot(table, sources, e, source);
            }
        } else {
            slot = findSlot(table, sources, e, source);
            if (table[slot] != null) {
                return false;
            }
            if ((tableSize() + 1) * 3L > table.length * 2L) {
                rehash(table.length * 2);
                slot = findSlot(table, sources, e, source);
            }
        }
        table[slot] = e;
        if (source != null) {
            setSource(slot, source);
        }
        ++size;
        return true;
    }

    /**
     * Sets the source of {@code slot} of {@link #table}, creating the
     * source store of the table if it has none.
     */
    private void setSource(int slot, EdgeSource source) {
        sources = storeSource(sources, null, table.length, slot, source);
    }

    /**
     * Puts {@code source} at {@code slot} of {@code srcs}, the source store
     * of a table of {@code capacity} slots, or of a new store if
     * {@code srcs} is null: an {@link SourceColumn} for a table of at least
     * {@value #COLUMN_MIN_CAPACITY} slots, else an {@code EdgeSource[]}. A
     * column that refuses the source is replaced by an equal
     * {@code EdgeSource[]} (in a {@link RefusedSources}), as a column of
     * codes it cannot use takes more bytes than the array. A new column goes
     * on with {@code siteCodes}, or starts its own if that is null.
     *
     * @return the store that holds the source
     */
    private static Object storeSource(@Nullable Object srcs, @Nullable SourceCodes siteCodes,
                                      int capacity, int slot, EdgeSource source) {
        Object store = srcs;
        if (store == null) {
            store = capacity < COLUMN_MIN_CAPACITY
                    ? new EdgeSource[capacity]
                    : new SourceColumn(capacity,
                            siteCodes != null ? siteCodes : new SourceCodes());
        }
        if (store instanceof SourceColumn column) {
            if (column.set(slot, source)) {
                return column;
            }
            store = new RefusedSources(column.toArray(), column.siteCodes());
        }
        EdgeSource[] slots = store instanceof RefusedSources refused
                ? refused.slots()
                : (EdgeSource[]) store;
        slots[slot] = source;
        return store;
    }

    /**
     * The sources of the slots after a {@link SourceColumn} refused one, and
     * the call site's codes, as callees hold codes that the column gave.
     */
    private record RefusedSources(EdgeSource[] slots, SourceCodes siteCodes) {
    }

    /**
     * @return the call site's codes of the source store {@code srcs}, null
     * if it has none.
     */
    private static @Nullable SourceCodes siteCodes(@Nullable Object srcs) {
        if (srcs instanceof SourceColumn column) {
            return column.siteCodes();
        }
        if (srcs instanceof SitePages pages) {
            return pages.siteCodes();
        }
        return srcs instanceof RefusedSources refused ? refused.siteCodes() : null;
    }

    /**
     * @return the code by which {@link #sourceByCode} finds {@code source}
     * from now on, or {@link SourceCodes#ESCAPE} if it has none; calls no
     * method of {@code source}.
     */
    int codeOf(EdgeSource source) {
        if (sources instanceof SourceColumn column) {
            return column.siteCodeOf(source);
        }
        if (sources instanceof SitePages pages) {
            return pages.siteCodeOf(source);
        }
        SourceCodes codes = siteCodes(sources);
        return codes == null ? SourceCodes.ESCAPE : codes.find(source);
    }

    /**
     * @return the very source for which {@link #codeOf} gave {@code code}.
     */
    EdgeSource sourceByCode(int code) {
        SourceCodes codes = siteCodes(sources);
        if (codes == null) {
            throw new IllegalStateException("no code was given at " + site);
        }
        return codes.get(code);
    }

    /**
     * {@link #add} while {@link #table} is empty, so at most one edge is
     * held, in {@link #single} with its source in {@link #sources}.
     */
    private boolean addToSingle(Object e, @Nullable EdgeSource source) {
        if (size == 0) {
            single = e;
            sources = source;
            size = 1;
            return true;
        }
        EdgeSource singleSource = (EdgeSource) sources;
        if (matches(single, singleSource, e, source)) {
            return false;
        }
        table = new Object[] {single, e};
        single = null;
        sources = singleSource == null && source == null
                ? null
                : new EdgeSource[] {singleSource, source};
        size = 2;
        return true;
    }

    @Override
    public boolean contains(Object o) {
        if (!(o instanceof Edge<?, ?> edge) || size == 0) {
            return false;
        }
        EdgeSource source = sourceOf(edge);
        Object e = source != null ? edge.getCallee() : compact(edge);
        if (source != null && sources instanceof SitePages pages) {
            return containsInPages(pages, source, (CSMethod) e);
        }
        if (table == EMPTY) {
            return matches(single, (EdgeSource) sources, e, source);
        }
        if (isDense()) {
            return containsDense(e, source);
        }
        return table[findSlot(table, sources, e, source)] != null;
    }

    /**
     * @return whether this set holds the plain edge of {@code kind} to
     * {@code callee}, found without an edge object; false if {@code kind}
     * is not the kind of the plain edges of this call site
     */
    boolean containsPlain(CallKind kind, CSMethod callee) {
        if (kind != plainKind || size == 0) {
            return false;
        }
        // a plain edge is stored as its callee, without an edge source
        if (table == EMPTY) {
            return matches(single, (EdgeSource) sources, callee, null);
        }
        if (isDense()) {
            return containsDense(callee, null);
        }
        return table[findSlot(table, sources, callee, null)] != null;
    }

    /**
     * @return whether this set holds the sourced edge
     * {@code source.edge(site, callee)}, found without an edge object: the
     * same answer as {@link #contains} of that edge
     * @throws NullPointerException if {@code source} is null: a null source
     * would ask for a plain edge ({@link #containsPlain})
     */
    boolean containsSourced(EdgeSource source, CSMethod callee) {
        Objects.requireNonNull(source, "source");
        if (size == 0) {
            return false;
        }
        if (sources instanceof SitePages pages) {
            return containsInPages(pages, source, callee);
        }
        // a sourced edge is stored as its callee with its source
        if (table == EMPTY) {
            return matches(single, (EdgeSource) sources, callee, source);
        }
        if (isDense()) {
            return containsDense(callee, source);
        }
        return table[findSlot(table, sources, callee, source)] != null;
    }

    @Override
    public int size() {
        return size;
    }

    @Override
    public Iterator<Edge<CSCallSite, CSMethod>> iterator() {
        return new Iterator<>() {

            private final int expectedSize = size;

            private final Object[] tab = table;

            private final @Nullable Object srcs = tab == EMPTY ? null : sources;

            private Object pendingSingle = tab == EMPTY ? single : null;

            private final SitePages.@Nullable Cursor cursor =
                    tab != EMPTY && sources instanceof SitePages pages
                            ? pages.new Cursor() : null;

            private final @Nullable EdgeSource singleSource =
                    tab == EMPTY ? (EdgeSource) sources : null;

            private int index = advance(0);

            private int advance(int from) {
                int i = from;
                while (i < tab.length && tab[i] == null) {
                    ++i;
                }
                return i;
            }

            @Override
            public boolean hasNext() {
                return pendingSingle != null || index < tab.length
                        || (cursor != null && cursor.hasNext());
            }

            @Override
            public Edge<CSCallSite, CSMethod> next() {
                if (size != expectedSize) {
                    throw new ConcurrentModificationException();
                }
                if (pendingSingle != null) {
                    Object e = pendingSingle;
                    pendingSingle = null;
                    return expand(e, singleSource);
                }
                if (index >= tab.length) {
                    if (cursor != null && cursor.hasNext()) {
                        EdgeSource source = cursor.source();
                        return source.edge(site, cursor.next());
                    }
                    throw new NoSuchElementException();
                }
                int i = index;
                index = advance(i + 1);
                return expand(tab[i], sourceIn(srcs, i));
            }
        };
    }

    /**
     * Adds the sources of this call site to {@code census}: the number of
     * sourced edges, of their distinct sources (by identity), the bytes of
     * the source store and the bytes an {@code EdgeSource[]} as long as
     * {@link #table} would take. A call site without sourced edges is not
     * added.
     */
    void census(EdgeSourceCensus census) {
        Object srcs = sources;
        if (srcs == null) {
            return;
        }
        if (table == EMPTY) {
            // the source of the single edge, held in the field itself
            census.site(1, 1, 0, 0);
            return;
        }
        if (srcs instanceof SitePages pages) {
            census.site(pages.size(), pages.sourceCount(), pages.bytes(),
                    EdgeSourceCensus.arrayBytes(pages.size(), 4));
            return;
        }
        Set<EdgeSource> distinct = Collections.newSetFromMap(new IdentityHashMap<>());
        int sourced = 0;
        for (int i = 0; i < table.length; ++i) {
            EdgeSource source = sourceIn(srcs, i);
            if (source != null) {
                ++sourced;
                distinct.add(source);
            }
        }
        long bytes = srcs instanceof SourceColumn column
                ? column.bytes()
                : EdgeSourceCensus.arrayBytes(table.length, 4);
        census.site(sourced, distinct.size(), bytes,
                EdgeSourceCensus.arrayBytes(table.length, 4));
    }

    /**
     * @return the source at index {@code i} of the source store
     * {@code srcs} of a table (see {@link #sources}), or null if {@code srcs}
     * is null or holds no source there.
     */
    @Nullable
    private static EdgeSource sourceIn(@Nullable Object srcs, int i) {
        if (srcs == null || srcs instanceof SitePages) {
            return null;
        }
        if (srcs instanceof SourceColumn column) {
            return column.get(i);
        }
        return srcs instanceof EdgeSource[] slots
                ? slots[i]
                : ((RefusedSources) srcs).slots()[i];
    }

    /**
     * @return the element that holds {@code edge}, not a sourced one: its
     * callee if it is plain, otherwise the edge itself.
     */
    private Object compact(Edge<?, ?> edge) {
        return isPlain(edge) ? edge.getCallee() : edge;
    }

    /**
     * @return the edge that the element {@code e} with the source
     * {@code source} (null if none) holds.
     */
    @SuppressWarnings("unchecked")
    private Edge<CSCallSite, CSMethod> expand(Object e, @Nullable EdgeSource source) {
        if (source != null) {
            return source.edge(site, (CSMethod) e);
        }
        return e instanceof CSMethod callee
                ? plainEdge(callee)
                : (Edge<CSCallSite, CSMethod>) e;
    }

    /**
     * @return the hash code of the edge that the element {@code e} with the
     * source {@code source} (null if none) holds.
     */
    private int hash(Object e, @Nullable EdgeSource source) {
        if (source != null) {
            return source.edgeHashCode(site, (CSMethod) e);
        }
        return e instanceof CSMethod callee
                ? Hashes.hash(plainKind, site, callee)
                : e.hashCode();
    }

    /**
     * @return whether the edge held by {@code stored} with the source
     * {@code storedSource} equals the one held by {@code e} with the source
     * {@code source}, as {@code stored.equals(e)} of the edges themselves.
     */
    private static boolean matches(Object stored, @Nullable EdgeSource storedSource,
                                   Object e, @Nullable EdgeSource source) {
        if (source != null) {
            return storedSource != null && stored == e
                    && (storedSource == source || storedSource.equals(source));
        }
        if (storedSource != null) {
            return false;
        }
        if (e instanceof CSMethod) {
            return stored == e;
        }
        return !(stored instanceof CSMethod) && stored.equals(e);
    }

    private boolean isDense() {
        return table.length <= OpenHashSet.SMALL_LIMIT;
    }

    private boolean containsDense(Object e, @Nullable EdgeSource source) {
        Object srcs = sources;
        for (int i = 0, n = tableSize(); i < n; ++i) {
            if (matches(table[i], sourceIn(srcs, i), e, source)) {
                return true;
            }
        }
        return false;
    }

    /**
     * Moves the edges into a hashed table of {@code capacity} slots, with a
     * new source store (see {@link #storeSource}) if any edge is sourced.
     */
    private void rehash(int capacity) {
        Object[] old = table;
        Object oldSources = sources;
        Object[] fresh = new Object[capacity];
        Object freshSources = null;
        SourceCodes siteCodes = siteCodes(oldSources);
        for (int i = 0; i < old.length; ++i) {
            Object e = old[i];
            if (e != null) {
                EdgeSource source = sourceIn(oldSources, i);
                int slot = findSlot(fresh, freshSources, e, source);
                fresh[slot] = e;
                if (source != null) {
                    freshSources = storeSource(
                            freshSources, siteCodes, capacity, slot, source);
                }
            }
        }
        table = fresh;
        if (!(oldSources instanceof SitePages)) {
            sources = freshSources;
        }
    }

    private int findSlot(Object[] tab, @Nullable Object srcs,
                         Object e, @Nullable EdgeSource source) {
        int h = hash(e, source);
        int mask = tab.length - 1;
        int i = (h ^ (h >>> 16)) & mask;
        Object cur;
        while ((cur = tab[i]) != null
                && !matches(cur, sourceIn(srcs, i), e, source)) {
            i = (i + 1) & mask;
        }
        return i;
    }
}
