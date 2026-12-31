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
import pascal.taie.analysis.graph.callgraph.OtherEdge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.plugin.exception.CSMethodThrowResult;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.AbstractResultHolder;
import pascal.taie.util.ResultHolder;

import java.util.AbstractList;
import java.util.Arrays;
import java.util.Iterator;
import java.util.List;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Optional;
import java.util.RandomAccess;
import java.util.Spliterator;
import java.util.Spliterators;
import java.util.function.Consumer;
import java.util.function.Supplier;

/**
 * Represents context-sensitive methods.
 */
public class CSMethod extends AbstractCSElement {

    /**
     * Below this index, the first sourced edge starts a dense store, as it
     * takes no more bytes than a sparse one there: a dense store up to
     * index 13 takes at most 16 + 14 * 4 = 72 bytes, a sparse store with one
     * source 72 bytes too (the object 24, a one-element {@code int[]} and
     * {@code EdgeSource[]} 24 each; see {@link SparseSources#bytes}).
     */
    private static final int SPARSE_MIN_INDEX = 14;

    /**
     * Dense stores shorter than this are not turned into coded ones, whose
     * object and possible side store would take what the codes save.
     */
    private static final int CODED_MIN_LENGTH = 32;

    private final JMethod method;

    /**
     * Call edges to this CS method, in the order they were added: a plain
     * edge (see {@link CSCallSite#isPlainEdge}) as its {@link CSCallSite},
     * a sourced edge (see {@link CSCallSite#sourceOf}) as its
     * {@link CSCallSite} with its source at the same index of
     * {@link #sources}, any other edge as the {@link Edge} object.
     */
    private final EdgeList edges = new EdgeList();

    private static final CallHub[] NO_HUBS = {};

    /**
     * The call hubs (option {@code call-hubs}) this method is a target of,
     * in creation order, the first {@link #hubCount} of them; each holds one
     * call edge per member.
     */
    private CallHub[] hubs = NO_HUBS;

    private int hubCount;

    /** {@link #hubPrefix()}'s last result, null until first needed. */
    private volatile @Nullable HubPrefix prefixCache;

    /**
     * The sources of the sourced edges by their indices in {@link #edges};
     * null while no sourced edge was added. Either an {@code EdgeSource[]}
     * with the sources at their indices, null at the other indices, which
     * may be shorter than {@link #edges} (dense), or a
     * {@link SparseSources} with the sourced indices only (sparse), or a
     * {@link CodedSources} with a byte per index (coded). The store is
     * sparse while fewer than half of the indices up to the last sourced
     * one are sourced; once dense, it never is sparse again. A dense store
     * becomes a coded one when it has to grow and nearly all its sources
     * have codes at their call sites ({@link #coded}), and a coded one a
     * dense one again when too many have none.
     */
    private @Nullable Object sources;

    /**
     * Whether {@link #edges} holds an {@link Edge} object (an edge that is
     * neither plain nor sourced).
     */
    private boolean holdsEdgeObjects;

    /**
     * The ordinal {@link CallSitePages} gave this method; 0 until it does.
     */
    int pageOrdinal;

    /**
     * Stands for the results of every method that has none; never written.
     */
    private static final ResultHolder NO_RESULTS = newResults();

    private ResultHolder resultHolder = NO_RESULTS;

    /**
     * The exception analysis's result on this CS method; null until that
     * analysis first propagates an exception here.
     */
    private CSMethodThrowResult throwResult;

    CSMethod(JMethod method, Context context) {
        super(context);
        this.method = method;
    }

    /**
     * @return the method (without context).
     */
    public JMethod getMethod() {
        return method;
    }

    public void addEdge(Edge<CSCallSite, CSMethod> edge) {
        addEdge(edge, null);
    }

    /**
     * Adds {@code edge}, with the full blocks of the edges and of their
     * source codes shared through {@code sharing} if it is not null. The
     * indices and the order of the edges are those of {@link #addEdge(Edge)}.
     */
    public void addEdge(Edge<CSCallSite, CSMethod> edge, @Nullable EdgeChunks sharing) {
        // The caller has ensured that each edge added to CSMethod is unique
        CSCallSite callSite = edge.getCallSite();
        EdgeSource source = edge.getCallee() == this ? callSite.sourceOf(edge) : null;
        if (source != null) {
            edges.add(callSite, sharing);
            setSource(edges.size() - 1, source, sharing);
        } else if (edge.getCallee() == this && callSite.isPlainEdge(edge)) {
            edges.add(callSite, sharing);
        } else {
            edges.add(edge, sharing);
            holdsEdgeObjects = true;
        }
    }

    /**
     * Records {@code source} as the source of the edge at {@code index} of
     * {@link #edges}, the last one so far, in the form of {@link #sources}
     * that takes fewer bytes; a dense store grows by a half.
     */
    private void setSource(int index, EdgeSource source, @Nullable EdgeChunks sharing) {
        Object s = sources;
        if (s == null) {
            sources = index < SPARSE_MIN_INDEX
                    ? dense(index + 1, index, source)
                    : new SparseSources(index, source);
            return;
        }
        if (s instanceof SparseSources sparse) {
            // dense takes 4 bytes per index up to this one, sparse 8 per
            // sourced index
            if (2L * (sparse.count + 1) >= index + 1L) {
                EdgeSource[] dense = dense(index + 1, index, source);
                sparse.copyTo(dense);
                sources = dense;
            } else {
                sparse.add(index, source);
            }
            return;
        }
        if (s instanceof CodedSources coded) {
            coded.add(index, source, codeAt(index, source), sharing);
            if (coded.isLargerThanDense(index + 1)) {
                sources = decoded(index + 1);
            }
            return;
        }
        EdgeSource[] dense = (EdgeSource[]) s;
        if (index >= dense.length) {
            CodedSources coded = coded(dense, sharing);
            if (coded != null) {
                coded.add(index, source, codeAt(index, source), sharing);
                sources = coded;
                return;
            }
            int length = dense.length;
            dense = Arrays.copyOf(dense, Math.max(index + 1, length + (length >> 1)));
            sources = dense;
        }
        dense[index] = source;
    }

    /**
     * @return a dense store of {@code length} with {@code source} at
     * {@code index}.
     */
    private static EdgeSource[] dense(int length, int index, EdgeSource source) {
        EdgeSource[] dense = new EdgeSource[length];
        dense[index] = source;
        return dense;
    }

    /**
     * @return the code of {@code source}, the source of the sourced edge at
     * {@code index}, at the call site of that edge. {@code CSCallGraph} adds
     * an edge to its call site first, so a source that gets a code there
     * has it here already.
     */
    private int codeAt(int index, EdgeSource source) {
        return ((CSCallSite) edges.get(index)).codeOf(source);
    }

    /**
     * @return the sources of {@code dense} as a coded store, or null if
     * that does not pay: {@code dense} is short, or the number of its
     * sources without a code is above an eighth of its length.
     */
    private @Nullable CodedSources coded(EdgeSource[] dense, @Nullable EdgeChunks sharing) {
        int length = dense.length;
        if (length < CODED_MIN_LENGTH) {
            return null;
        }
        CodedSources coded = new CodedSources(length, sharing != null);
        int escapesLeft = length >> 3;
        for (int i = 0; i < length; ++i) {
            EdgeSource source = dense[i];
            if (source != null) {
                int code = codeAt(i, source);
                if (code == SourceCodes.ESCAPE && --escapesLeft < 0) {
                    return null;
                }
                coded.add(i, source, code, sharing);
            }
        }
        return coded;
    }

    /**
     * @return the sources as a dense store of {@code length}.
     */
    private EdgeSource[] decoded(int length) {
        EdgeSource[] dense = new EdgeSource[length];
        for (int i = 0; i < length; ++i) {
            EdgeSource source = sourceAt(i);
            if (source != null) {
                dense[i] = source;
            }
        }
        return dense;
    }

    /**
     * @return the source of the edge at {@code index} of {@link #edges}, or
     * null if it is not a sourced edge.
     */
    @Nullable
    private EdgeSource sourceAt(int index) {
        Object s = sources;
        if (s instanceof CodedSources coded) {
            int code = coded.code(index);
            if (code == 0) {
                return null;
            }
            return code == SourceCodes.ESCAPE
                    ? coded.escaped(index)
                    : ((CSCallSite) edges.get(index)).sourceByCode(code);
        }
        if (s instanceof EdgeSource[] dense) {
            return index < dense.length ? dense[index] : null;
        }
        return s == null ? null : ((SparseSources) s).get(index);
    }

    /**
     * Adds the call sites of the edges to this CS method, and its sources,
     * to {@code census}: the number of sourced edges, the bytes of
     * {@link #sources} and the bytes of the shortest dense store.
     */
    @SuppressWarnings("unchecked")
    void census(EdgeSourceCensus census) {
        for (int i = 0; i < edges.size(); ++i) {
            Object e = edges.get(i);
            census.callSite(e instanceof CSCallSite callSite
                    ? callSite
                    : ((Edge<CSCallSite, CSMethod>) e).getCallSite());
        }
        Object s = sources;
        if (s == null) {
            return;
        }
        int sourced = 0;
        int last = -1;
        long bytes;
        if (s instanceof EdgeSource[] dense) {
            for (int i = 0; i < dense.length; ++i) {
                if (dense[i] != null) {
                    ++sourced;
                    last = i;
                }
            }
            bytes = EdgeSourceCensus.arrayBytes(dense.length, 4);
        } else if (s instanceof CodedSources coded) {
            for (int i = 0; i < coded.length(); ++i) {
                if (coded.code(i) != 0) {
                    ++sourced;
                    last = i;
                }
            }
            bytes = coded.bytes();
        } else {
            SparseSources sparse = (SparseSources) s;
            sourced = sparse.count;
            last = sparse.indices[sparse.count - 1];
            bytes = sparse.bytes();
        }
        census.callee(sourced, bytes, EdgeSourceCensus.arrayBytes(last + 1, 4));
    }

    /**
     * The sources of the sourced edges of a CS method with their indices
     * in {@link #edges}, by ascending index.
     */
    private static final class SparseSources {

        /**
         * Estimated bytes of the object itself: header and fields.
         */
        private static final int OBJECT_BYTES = 24;

        private int[] indices;

        private EdgeSource[] values;

        private int count;

        private SparseSources(int index, EdgeSource source) {
            indices = new int[] {index};
            values = new EdgeSource[] {source};
            count = 1;
        }

        /**
         * Adds {@code source} at {@code index}, above every index held.
         */
        private void add(int index, EdgeSource source) {
            if (count == indices.length) {
                int length = count + Math.max(1, count >> 1);
                indices = Arrays.copyOf(indices, length);
                values = Arrays.copyOf(values, length);
            }
            indices[count] = index;
            values[count] = source;
            ++count;
        }

        @Nullable
        private EdgeSource get(int index) {
            if (index > indices[count - 1]) {
                // the edges after the last sourced one, without a search
                return null;
            }
            int i = Arrays.binarySearch(indices, 0, count, index);
            return i >= 0 ? values[i] : null;
        }

        /**
         * Puts the sources at their indices of {@code dense}.
         */
        private void copyTo(EdgeSource[] dense) {
            for (int i = 0; i < count; ++i) {
                dense[indices[i]] = values[i];
            }
        }

        private long bytes() {
            return OBJECT_BYTES + EdgeSourceCensus.arrayBytes(indices.length, 4)
                    + EdgeSourceCensus.arrayBytes(values.length, 4);
        }
    }

    /**
     * The sources of the sourced edges of a CS method by a byte per index
     * of {@link #edges}: 0 for an edge without a source, else the code of
     * the source at the edge's call site ({@link CSCallSite#codeOf}), or
     * {@link SourceCodes#ESCAPE} for a source kept in the side store. With
     * the option {@code call-edge-chunks} the codes of a block of
     * {@value EdgeChunks#CHUNK} indices become a chunk shared with other
     * methods, which is never written again, when a later block gets a code.
     */
    private static final class CodedSources {

        /**
         * Estimated bytes of the object itself: header and fields.
         */
        private static final int OBJECT_BYTES = 24;

        /**
         * What the object takes more for {@link #chunks}.
         */
        private static final int CHUNKS_OBJECT_BYTES = 8;

        /**
         * The codes, unsigned, those after the chunks; the edges beyond its
         * end have no source. Never an array that a chunk is.
         */
        private byte[] codes;

        /**
         * The shared chunks by number, the first {@link #chunkCount}; null
         * without the option.
         */
        private byte @Nullable [][] chunks;

        private int chunkCount;

        private @Nullable SparseSources escapes;

        /**
         * Whether every source added propagates exceptions: their readers
         * then need no source.
         */
        private boolean allPropagate = true;

        private CodedSources(int length, boolean chunked) {
            codes = new byte[chunked ? EdgeChunks.CHUNK : length];
            chunks = chunked ? new byte[2][] : null;
        }

        /**
         * @return the number of indices {@link #code} can have a code for.
         */
        private int length() {
            return chunks == null ? codes.length : (chunkCount + 1) << EdgeChunks.SHIFT;
        }

        /**
         * @return the place of {@code index} in {@link #codes}, after the
         * blocks before it became chunks.
         */
        private int placeInTail(int index, byte[][] full, @Nullable EdgeChunks sharing) {
            int k = index >>> EdgeChunks.SHIFT;
            if (k > full.length) {
                full = Arrays.copyOf(full, Math.max(k, full.length + (full.length >> 3) + 2));
                chunks = full;
            }
            while (chunkCount < k) {
                full[chunkCount] = sharing != null ? sharing.codes(codes) : codes.clone();
                ++chunkCount;
                Arrays.fill(codes, (byte) 0);
            }
            return index & EdgeChunks.MASK;
        }

        /**
         * Adds {@code source} with {@code code} at {@code index}, above
         * every index held.
         */
        private void add(int index, EdgeSource source, int code,
                         @Nullable EdgeChunks sharing) {
            int length = codes.length;
            byte[][] full = chunks;
            int place = full == null ? index : placeInTail(index, full, sharing);
            if (place >= length) {
                // an eighth more, rounded up to 16 bytes, up to the length
                // that every VM allocates
                long grown = (Math.max(index + 1L, length + (long) (length >> 3)) + 15) & ~15L;
                codes = Arrays.copyOf(codes,
                        Math.max(index + 1, (int) Math.min(grown, Integer.MAX_VALUE - 8)));
            }
            codes[place] = (byte) code;
            allPropagate &= source.propagatesExceptions();
            if (code == SourceCodes.ESCAPE) {
                SparseSources sparse = escapes;
                if (sparse == null) {
                    escapes = new SparseSources(index, source);
                } else {
                    sparse.add(index, source);
                }
            }
        }

        /**
         * @return the code at {@code index}, 0 if it has no source.
         */
        private int code(int index) {
            byte[] array = codes;
            byte[][] full = chunks;
            if (full != null) {
                int k = index >>> EdgeChunks.SHIFT;
                if (k > chunkCount) {
                    return 0;
                }
                return (k < chunkCount ? full[k] : array)[index & EdgeChunks.MASK] & 0xFF;
            }
            return index < array.length ? array[index] & 0xFF : 0;
        }

        @Nullable
        private EdgeSource escaped(int index) {
            SparseSources sparse = escapes;
            return sparse == null ? null : sparse.get(index);
        }

        /**
         * @return whether the codes of {@code length} indices with 8 bytes
         * per escaped one take more bytes than a dense store.
         */
        private boolean isLargerThanDense(int length) {
            SparseSources sparse = escapes;
            return sparse != null && length + 8L * sparse.count > 4L * length;
        }

        private long bytes() {
            SparseSources sparse = escapes;
            byte[][] full = chunks;
            return OBJECT_BYTES + EdgeSourceCensus.arrayBytes(codes.length, 1)
                    // the chunks themselves are shared (EdgeChunks#line)
                    + (full == null ? 0 : CHUNKS_OBJECT_BYTES
                            + EdgeSourceCensus.arrayBytes(full.length, 4))
                    + (sparse == null ? 0 : sparse.bytes());
        }
    }

    /**
     * @return an unmodifiable view of the call edges to this CS method, in
     * the order they were added; the view holds no duplicate edges and
     * shows the edges added later. A plain or sourced edge is rebuilt on
     * each read, so
     * the view returns equal, but not the same, edge objects across reads.
     */
    public List<Edge<CSCallSite, CSMethod>> getEdges() {
        return new EdgeView();
    }

    /**
     * @return the number of call edges to this CS method.
     */
    public int getEdgeCount() {
        // the hub part through the prefix cache: one rebuild per stamp
        return hubCount == 0 ? edges.size() : edges.size() + hubPrefix()[hubCount];
    }

    /**
     * @return the {@code i}-th call edge to this CS method: the stored edges
     * in the order they were added, then per call hub of this method
     * (option {@code call-hubs}, in creation order) its members in join
     * order. While no edge is added, the indices are stable.
     * @throws IndexOutOfBoundsException if {@code i} is not below
     *                                   {@link #getEdgeCount()}
     */
    public Edge<CSCallSite, CSMethod> getEdge(int i) {
        int stored = edges.size();
        if (i < stored || hubCount == 0) {
            return expand(edges.get(i), i);
        }
        int[] prefix = hubPrefix();
        int k = i - stored;
        if (k >= prefix[hubCount]) {
            throw new IndexOutOfBoundsException(i);
        }
        int pos = Arrays.binarySearch(prefix, 0, hubCount + 1, k);
        // the last hub whose prefix is at most k (prefixes repeat for hubs
        // that show no member)
        int h = pos >= 0 ? pos : -pos - 2;
        while (h + 1 < hubCount && prefix[h + 1] <= k) {
            ++h;
        }
        return hubs[h].member(k - prefix[h]).plainEdgeTo(this);
    }

    /**
     * @return the call site of the {@code i}-th call edge to this CS method
     * ({@link #getEdge}) if that edge propagates exceptions
     * ({@link #propagatesExceptions(Edge)}), else null; builds no edge for a
     * plain, sourced or hub edge, and allocates nothing while the hub
     * prefix is cached.
     * @throws IndexOutOfBoundsException if {@code i} is not below
     *                                   {@link #getEdgeCount()}
     */
    @SuppressWarnings("unchecked")
    public @Nullable CSCallSite exceptionCallSiteAt(int i) {
        int stored = edges.size();
        if (i < stored || hubCount == 0) {
            Object e = edges.get(i);
            if (e instanceof CSCallSite callSite) {
                return storedPropagates(i) ? callSite : null;
            }
            Edge<CSCallSite, CSMethod> edge = (Edge<CSCallSite, CSMethod>) e;
            return propagatesExceptions(edge) ? edge.getCallSite() : null;
        }
        int[] prefix = hubPrefix();
        int k = i - stored;
        if (k >= prefix[hubCount]) {
            throw new IndexOutOfBoundsException(i);
        }
        int pos = Arrays.binarySearch(prefix, 0, hubCount + 1, k);
        int h = pos >= 0 ? pos : -pos - 2;
        while (h + 1 < hubCount && prefix[h + 1] <= k) {
            ++h;
        }
        // a plain edge, which propagates exceptions (see storedPropagates)
        return hubs[h].member(k - prefix[h]);
    }

    /**
     * @return what {@link #propagatesExceptions(Edge)} answers for the edge
     * that the call site at {@code index} of {@link #edges} holds; reads no
     * source where the codes suffice. True for a plain edge: its kind is
     * that of an invocation ({@link CSCallSite#plainKind}), a regular kind
     * or null, never {@link CallKind#OTHER}.
     */
    private boolean storedPropagates(int index) {
        if (sources instanceof CodedSources coded && coded.allPropagate) {
            return true;
        }
        EdgeSource source = sourceAt(index);
        return source == null || source.propagatesExceptions();
    }

    /**
     * @return whether the exceptions that the callee of {@code edge} does not
     * catch leave its call site: true for regular calls and for the
     * {@link CallKind#OTHER} edges whose call site calls the callee
     * ({@link OtherEdge#propagatesExceptions()}).
     */
    public static boolean propagatesExceptions(Edge<?, ?> edge) {
        return edge.getKind() != CallKind.OTHER
                || (edge instanceof OtherEdge<?, ?> otherEdge
                && otherEdge.propagatesExceptions());
    }

    /**
     * @return whether no two call edges to this CS method come from one
     * call site: true when every edge is plain (no sourced edge and no
     * edge object), as the plain edges from one call site to this method
     * are one edge and the edges hold no duplicate.
     */
    public boolean hasDistinctCallSites() {
        return sources == null && !holdsEdgeObjects;
    }

    /**
     * @return per hub index h the number of hub edges before hub h, and at
     * index {@link #hubCount} their total; cached for one
     * {@link CallHub#stamp()} and hub count
     */
    private int[] hubPrefix() {
        HubPrefix cached = prefixCache;
        long stamp = CallHub.stamp();
        if (cached != null && cached.stamp == stamp && cached.prefix.length == hubCount + 1) {
            return cached.prefix;
        }
        int[] prefix = new int[hubCount + 1];
        for (int h = 0; h < hubCount; ++h) {
            prefix[h + 1] = prefix[h] + hubs[h].visibleMembers(this);
        }
        prefixCache = new HubPrefix(stamp, prefix);
        return prefix;
    }

    private record HubPrefix(long stamp, int[] prefix) {
    }

    /**
     * Registers {@code hub}, of which this method is a target; for
     * {@link CallHub#create} only.
     */
    void addHub(CallHub hub) {
        if (hubCount == hubs.length) {
            hubs = Arrays.copyOf(hubs, Math.max(2, hubCount + (hubCount >> 1)));
        }
        hubs[hubCount++] = hub;
    }

    /**
     * @return the number of call edges that this method holds itself, the first
     * ones of {@link #getEdge}; the others are those of its hubs
     */
    public int getDirectEdgeCount() {
        return edges.size();
    }

    /**
     * @return the {@code i}-th call hub this method is a target of
     */
    public CallHub getHub(int i) {
        return hubs[Objects.checkIndex(i, hubCount)];
    }

    /**
     * @return the number of call hubs this method is a target of
     */
    public int getHubCount() {
        return hubCount;
    }

    /**
     * @return the edge that the element {@code e} at {@code index} of
     * {@link #edges} holds.
     */
    @SuppressWarnings("unchecked")
    private Edge<CSCallSite, CSMethod> expand(Object e, int index) {
        EdgeSource source = sourceAt(index);
        if (source != null) {
            return source.edge((CSCallSite) e, this);
        }
        return e instanceof CSCallSite callSite
                ? callSite.plainEdgeTo(this)
                : (Edge<CSCallSite, CSMethod>) e;
    }

    /**
     * Unmodifiable live view of {@link #edges} as edges. Iteration, forEach
     * and spliterator go through the list's own, so they are fail-fast
     * against edges added meanwhile, as a view of the list itself is.
     */
    private final class EdgeView extends AbstractList<Edge<CSCallSite, CSMethod>>
            implements RandomAccess {

        @Override
        public Edge<CSCallSite, CSMethod> get(int index) {
            return getEdge(index);
        }

        @Override
        public int size() {
            return getEdgeCount();
        }

        @Override
        public Iterator<Edge<CSCallSite, CSMethod>> iterator() {
            if (hubCount != 0) {
                return new HubbedIterator();
            }
            Iterator<Object> it = edges.iterator();
            return new Iterator<>() {

                private int index;

                @Override
                public boolean hasNext() {
                    return it.hasNext();
                }

                @Override
                public Edge<CSCallSite, CSMethod> next() {
                    Object e = it.next();
                    return expand(e, index++);
                }
            };
        }

        @Override
        public void forEach(Consumer<? super Edge<CSCallSite, CSMethod>> action) {
            if (hubCount != 0) {
                iterator().forEachRemaining(action);
                return;
            }
            int[] index = {0};
            edges.forEach(e -> action.accept(expand(e, index[0]++)));
        }

        @Override
        public Spliterator<Edge<CSCallSite, CSMethod>> spliterator() {
            if (hubCount != 0) {
                return Spliterators.spliterator(new HubbedIterator(), getEdgeCount(),
                        Spliterator.ORDERED | Spliterator.NONNULL | Spliterator.DISTINCT);
            }
            return new ExpandingSpliterator(edges.spliterator(), 0);
        }
    }

    /**
     * Iterator over the edges of a method with call hubs: the stored edges,
     * then per hub its members visible to this method.
     */
    private final class HubbedIterator implements Iterator<Edge<CSCallSite, CSMethod>> {

        private final int stored = edges.size();

        private int index;

        private int hub;

        private int member;

        @Override
        public boolean hasNext() {
            if (index < stored) {
                return true;
            }
            while (hub < hubCount) {
                if (member < hubs[hub].visibleMembers(CSMethod.this)) {
                    return true;
                }
                ++hub;
                member = 0;
            }
            return false;
        }

        @Override
        public Edge<CSCallSite, CSMethod> next() {
            if (index < stored) {
                Edge<CSCallSite, CSMethod> edge = expand(edges.get(index), index);
                ++index;
                return edge;
            }
            if (!hasNext()) {
                throw new NoSuchElementException();
            }
            return hubs[hub].member(member++).plainEdgeTo(CSMethod.this);
        }
    }

    /**
     * Spliterator over {@link #edges} as edges; late-binding and fail-fast
     * as the list's own. It tracks the index of its next element, which
     * locates the element's source: the list's spliterator is sized and
     * splits off a prefix of exactly its estimated size.
     */
    private final class ExpandingSpliterator
            implements Spliterator<Edge<CSCallSite, CSMethod>> {

        private final Spliterator<Object> source;

        private int index;

        private ExpandingSpliterator(Spliterator<Object> source, int index) {
            this.source = source;
            this.index = index;
        }

        @Override
        public boolean tryAdvance(Consumer<? super Edge<CSCallSite, CSMethod>> action) {
            return source.tryAdvance(e -> action.accept(expand(e, index++)));
        }

        @Override
        public void forEachRemaining(Consumer<? super Edge<CSCallSite, CSMethod>> action) {
            source.forEachRemaining(e -> action.accept(expand(e, index++)));
        }

        @Override
        public Spliterator<Edge<CSCallSite, CSMethod>> trySplit() {
            Spliterator<Object> prefix = source.trySplit();
            if (prefix == null) {
                return null;
            }
            ExpandingSpliterator split = new ExpandingSpliterator(prefix, index);
            index += (int) prefix.estimateSize();
            return split;
        }

        @Override
        public long estimateSize() {
            return source.estimateSize();
        }

        @Override
        public int characteristics() {
            return source.characteristics();
        }
    }

    public <R> R getResult(String id, Supplier<R> supplier) {
        if (resultHolder == NO_RESULTS) {
            resultHolder = newResults();
        }
        return resultHolder.getResult(id, supplier);
    }

    private static ResultHolder newResults() {
        return new AbstractResultHolder() {};
    }

    public <R> Optional<R> getResult(String id) {
        return Optional.ofNullable(resultHolder.getResult(id));
    }

    /**
     * @return the exception analysis's result on this CS method, or null
     * if that analysis propagated no exception here yet.
     */
    public CSMethodThrowResult getThrowResult() {
        return throwResult;
    }

    /**
     * Sets the exception analysis's result on this CS method; for that
     * analysis, once per CS method.
     */
    public void setThrowResult(CSMethodThrowResult throwResult) {
        this.throwResult = throwResult;
    }

    @Override
    public String toString() {
        return context + ":" + method;
    }
}
