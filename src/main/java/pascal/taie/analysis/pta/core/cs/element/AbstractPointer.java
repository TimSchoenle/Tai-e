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
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.OutEdgeArray.TagColumn;
import pascal.taie.analysis.pta.core.solver.Identity;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.core.solver.TypeFilter;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.util.collection.ArraySet;
import pascal.taie.util.collection.IntArraySets;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Collections;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Stream;

abstract class AbstractPointer implements Pointer {

    private PointsToSet pointsToSet;

    /**
     * The index, with the sign bit set if this pointer has filters. The bit
     * and {@link #dedup} change together, unsynchronized: filters and the
     * dedup state are written on the solver thread only, and read there only
     * while it solves; other threads may read {@link #getIndex()}, which the
     * bit does not change.
     */
    private int index;

    /**
     * The out-edge dedup state, or a {@link Filtered} that holds it if this
     * pointer has filters (few have); read and written through
     * {@link #dedup()} and {@link #setDedup}. (No field for the filters: it
     * would enlarge variables and instance fields by 16 bytes.)
     * <p>
     * The state only dedupes
     * {@link #addEdge(PointerFlowEdge)} and
     * {@link #addEdge(PointerFlowEdge, Transfer)} by target: null or an
     * {@link OutEdgeIndex} table of {@link #edges} (null while {@link #edges}
     * has at most {@link OutEdgeIndex#LINEAR_ENTRIES} entries), until
     * {@link #removeEdgesIf} first removes an edge; from then on an
     * {@link EverAdded}, as a removed target still counts as present;
     * {@link #RELEASED} after {@link #releaseEdgeDedup()}.
     */
    private @Nullable Object dedup;

    /**
     * Marks {@link #dedup} as released by {@link #releaseEdgeDedup()}.
     */
    private static final Object RELEASED = new Object();

    /**
     * Indexes of the targets of every out edge ever added, an
     * {@link IntArraySets} set: the dedup state after a removal.
     */
    private static final class EverAdded {
        private int[] targets;

        private EverAdded(int[] targets) {
            this.targets = targets;
        }
    }

    /**
     * The filters of a pointer and its out-edge dedup state.
     */
    private static final class Filtered {

        private final Set<Predicate<CSObj>> filters = Sets.newHybridSet();

        private @Nullable Object dedup;

        private Filtered(@Nullable Object dedup) {
            this.dedup = dedup;
        }
    }

    /**
     * Out edges in insertion order in an {@link OutEdgeArray}, or null
     * before the first edge. An edge stored as an object is the
     * {@link PointerFlowEdge}. An edge stored without an object (see
     * {@link #addEdge(PointerFlowEdge, Transfer)}) is its target and a tag
     * for its {@link FlowKind} and its only transfer: the kind itself for
     * {@link Identity}, {@link TypeFilter#edgeTag(FlowKind)} for a
     * {@link TypeFilter}. (No count field: it would enlarge every pointer
     * object.)
     */
    private Object @Nullable [] edges;

    /**
     * Marks {@link #edges} as released by {@link #releaseOutEdges()}; its
     * length 0 is never that of a live array.
     */
    private static final Object[] RELEASED_EDGES = new Object[0];

    /**
     * @throws IllegalArgumentException if {@code index} is negative
     */
    protected AbstractPointer(int index) {
        if (index < 0) {
            throw new IllegalArgumentException("negative index: " + index);
        }
        this.index = index;
    }

    @Override
    public int getIndex() {
        return index & Integer.MAX_VALUE;
    }

    private boolean isFiltered() {
        return index < 0;
    }

    /**
     * @return the out-edge dedup state, see {@link #dedup}
     */
    private @Nullable Object dedup() {
        return isFiltered() ? ((Filtered) dedup).dedup : dedup;
    }

    private void setDedup(@Nullable Object state) {
        if (isFiltered()) {
            ((Filtered) dedup).dedup = state;
        } else {
            dedup = state;
        }
    }

    @Override
    public PointsToSet getPointsToSet() {
        return pointsToSet;
    }

    @Override
    public void setPointsToSet(PointsToSet pointsToSet) {
        this.pointsToSet = pointsToSet;
    }

    @Override
    public void addFilter(Predicate<CSObj> filter) {
        if (!isFiltered()) {
            dedup = new Filtered(dedup);
            index |= Integer.MIN_VALUE;
        }
        ((Filtered) dedup).filters.add(filter);
    }

    @Override
    public Set<Predicate<CSObj>> getFilters() {
        return isFiltered() ? ((Filtered) dedup).filters : Set.of();
    }

    @Override
    public Set<CSObj> getObjects() {
        PointsToSet pts = getPointsToSet();
        return pts == null ? Set.of() : pts.getObjects();
    }

    @Override
    public Stream<CSObj> objects() {
        return getObjects().stream();
    }

    @Override
    public PointerFlowEdge addEdge(PointerFlowEdge edge) {
        assert edge.source() == this;
        if (addTarget(edge.target().getIndex())) {
            append(edge, null, true);
            return edge;
        } else if (edge.kind() == FlowKind.OTHER) {
            return addOtherEdge(edge, entryOf(edge));
        }
        return null;
    }

    /**
     * @return the first entry of {@link #edges} that holds an edge equal to
     * {@code edge}, or -1 if there is none.
     */
    private int entryOf(PointerFlowEdge edge) {
        Object[] slots = edges;
        int end = used();
        boolean split = OutEdgeArray.isSplit(slots);
        for (int entry = 0; entry < end; entry++) {
            Object first = slots[OutEdgeArray.slot(split, entry)];
            if (first instanceof PointerFlowEdge outEdge
                    ? outEdge.equals(edge)
                    : edge.getClass() == PointerFlowEdge.class && first.equals(edge.target())) {
                return entry;
            }
        }
        return -1;
    }

    /**
     * Adds an edge of the kind {@link FlowKind#OTHER} whose target was added
     * before, as an edge object.
     *
     * @param entry what {@link #entryOf} gives for the edge
     * @return the edge object that holds the edge
     */
    private PointerFlowEdge addOtherEdge(PointerFlowEdge edge, int entry) {
        if (entry < 0) {
            append(edge, null, false);
            return edge;
        }
        Object[] slots = edges;
        if (OutEdgeArray.get(slots, entry) instanceof PointerFlowEdge outEdge) {
            return outEdge;
        }
        // equal to an edge stored without an object: the caller may add
        // transfers to the returned edge, so it is stored as an object from
        // now on
        PointerFlowEdge outEdge = materialize(slots, entry);
        OutEdgeArray.setEdge(slots, entry, outEdge);
        return outEdge;
    }

    /**
     * {@inheritDoc}
     * <p>
     * An edge of the class {@link PointerFlowEdge} itself, without
     * transfers and with the transfer
     * {@link Identity} or a {@link TypeFilter} (neither reads the edge) is
     * stored as its target and one tag for its transfer and kind, without
     * the edge object:
     * {@link #getOutEdges()} returns a new edge object for it each time.
     * One of the kind {@link FlowKind#OTHER} gets an object when it gets a
     * second transfer.
     */
    @Override
    public @Nullable PointerFlowEdge addEdge(PointerFlowEdge edge, Transfer transfer) {
        if (edge.getClass() != PointerFlowEdge.class
                || edge.hasTransfers()
                || !(transfer == Identity.INSTANCE || transfer.getClass() == TypeFilter.class)) {
            return Pointer.super.addEdge(edge, transfer);
        }
        assert edge.source() == this;
        FlowKind kind = edge.kind();
        if (!addTarget(edge.target().getIndex())) {
            return kind == FlowKind.OTHER ? addToOtherEdge(edge, transfer) : null;
        }
        append(edge.target(), transfer == Identity.INSTANCE
                ? kind : ((TypeFilter) transfer).edgeTag(kind), true);
        edge.addTransfer(transfer);
        return edge;
    }

    /**
     * {@link #addEdge(PointerFlowEdge, Transfer)} of an edge of the kind
     * {@link FlowKind#OTHER} whose target was added before.
     */
    private @Nullable PointerFlowEdge addToOtherEdge(PointerFlowEdge edge, Transfer transfer) {
        int entry = entryOf(edge);
        if (entry >= 0) {
            Object[] slots = edges;
            boolean split = OutEdgeArray.isSplit(slots);
            if (!(slots[OutEdgeArray.slot(split, entry)] instanceof PointerFlowEdge)
                    && transferOf(OutEdgeArray.tag(slots, split, entry)).equals(transfer)) {
                return null;
            }
        }
        PointerFlowEdge holder = addOtherEdge(edge, entry);
        return holder.addTransfer(transfer) ? holder : null;
    }

    /**
     * {@inheritDoc}
     * <p>
     * The pair's entry is the one that holds an edge equal to the given one
     * (of the same class). A new transfer makes an edge object of an entry
     * stored without one, except that {@link Identity} takes the place of a
     * {@link TypeFilter} in the tag if the edge keeps its kind and the array
     * is paired. A pair whose entries all hold edges of other classes gets
     * an entry of its own; a plain one changes places with the first entry
     * of the target, so that the next offer finds it first.
     */
    @Override
    public @Nullable PointerFlowEdge uniteEdge(PointerFlowEdge edge, Transfer transfer) {
        assert edge.source() == this;
        refuseIfReleased();
        Object[] slots = liveEdges();
        int entry = slots == null ? -1 : firstEntryOf(slots, edge.target());
        int first = entry;
        while (entry >= 0 && !holds(slots, entry, edge)) {
            entry = nextEntryOf(slots, entry + 1, edge.target());
        }
        if (entry >= 0) {
            return uniteWith(slots, entry, edge, transfer);
        }
        edge.addTransfer(transfer);
        append(edge, null, first < 0 && addTarget(edge.target().getIndex()));
        if (first >= 0 && edge.getClass() == PointerFlowEdge.class) {
            // the first entry is an edge object too: a target without one
            // holds every plain edge
            OutEdgeArray.swapEdges(edges, first, used() - 1);
        }
        return edge;
    }

    /**
     * Linear in the number of entries once edges were removed (interactive
     * taint analysis): an {@link EverAdded} knows no entries.
     *
     * @return the first entry with the target, or -1 if there is none.
     */
    private int firstEntryOf(Object[] slots, Pointer target) {
        Object set = dedup();
        return set instanceof EverAdded ? nextEntryOf(slots, 0, target)
                : OutEdgeIndex.find(set, slots, target.getIndex());
    }

    /**
     * @return the first entry from {@code entry} on with the target, or -1
     * if there is none.
     */
    private static int nextEntryOf(Object[] slots, int entry, Pointer target) {
        boolean split = OutEdgeArray.isSplit(slots);
        int capacity = OutEdgeArray.capacity(slots);
        for (int i = entry; i < capacity; i++) {
            Object first = slots[OutEdgeArray.slot(split, i)];
            if (first == null) {
                return -1;
            }
            if (OutEdgeIndex.targetIndex(first) == target.getIndex()) {
                return i;
            }
        }
        return -1;
    }

    /**
     * @return whether the entry, which has the target of the edge, holds an
     * edge equal to it.
     */
    private static boolean holds(Object[] slots, int entry, PointerFlowEdge edge) {
        return OutEdgeArray.get(slots, entry) instanceof PointerFlowEdge held
                ? held.equals(edge) : edge.getClass() == PointerFlowEdge.class;
    }

    /**
     * {@link #uniteEdge} with the entry, which holds an edge equal to the
     * given one.
     */
    private @Nullable PointerFlowEdge uniteWith(Object[] slots, int entry,
                                                PointerFlowEdge edge, Transfer transfer) {
        if (OutEdgeArray.get(slots, entry) instanceof PointerFlowEdge held) {
            held.addKind(edge.kind());
            if (isCoveredBy(held, transfer)) {
                return null;
            }
            held.addTransfer(transfer);
            return held;
        }
        Object tag = OutEdgeArray.tag(slots, OutEdgeArray.isSplit(slots), entry);
        Transfer only = transferOf(tag);
        boolean covered = covers(only, transfer);
        if (kindOf(tag) == edge.kind()) {
            if (covered) {
                return null;
            }
            // not covered, so that the only transfer is a filter
            if (transfer == Identity.INSTANCE
                    && OutEdgeArray.setPairedTag(slots, entry, edge.kind())) {
                edge.addTransfer(transfer);
                return edge;
            }
        }
        PointerFlowEdge held = materialize(slots, entry, covered || !covers(transfer, only));
        held.addKind(edge.kind());
        if (!covered) {
            held.addTransfer(transfer);
        }
        OutEdgeArray.setEdge(slots, entry, held);
        return covered ? null : held;
    }

    private static boolean isCoveredBy(PointerFlowEdge held, Transfer transfer) {
        boolean[] covered = new boolean[1];
        held.forEachTransfer(t -> covered[0] |= covers(t, transfer));
        return covered[0];
    }

    /**
     * @return whether {@code held} passes whatever {@code transfer} passes,
     * as far as that is known without asking about types: equal transfers,
     * and {@link Identity} covers a {@link TypeFilter}. (Another transfer
     * may pass objects that are not in its input.)
     */
    private static boolean covers(Transfer held, Transfer transfer) {
        return held.equals(transfer)
                || held == Identity.INSTANCE && transfer.getClass() == TypeFilter.class;
    }

    /**
     * Records the target of an out edge being added, unless an out edge
     * with that target was added before (and possibly removed).
     *
     * @return whether the target is new; if so the caller appends an
     * entry for it with {@code newTarget} set.
     * @throws IllegalStateException if {@link #releaseEdgeDedup()} released
     *                               the dedup state
     * @throws IllegalArgumentException if the index is negative or
     *                                  {@link Integer#MAX_VALUE}, which
     *                                  {@link IntArraySets} cannot hold
     */
    private boolean addTarget(int target) {
        if (target < 0 || target == Integer.MAX_VALUE) {
            throw new IllegalArgumentException("target index out of range: " + target);
        }
        refuseIfReleased();
        Object set = dedup();
        if (set instanceof EverAdded everAdded) {
            int[] added = IntArraySets.add(everAdded.targets, target);
            if (added == null) {
                return false;
            }
            everAdded.targets = added;
            return true;
        }
        return !OutEdgeIndex.contains(set, liveEdges(), target);
    }

    /**
     * @throws IllegalStateException if {@link #releaseEdgeDedup()} released
     *                               the dedup state
     */
    private void refuseIfReleased() {
        if (dedup() == RELEASED) {
            throw new IllegalStateException("the out-edge dedup state of "
                    + this + " was released after the fixed point");
        }
    }

    /**
     * Drops {@link #dedup}; the out edges in {@link #edges} stay.
     */
    @Override
    public void releaseEdgeDedup() {
        setDedup(RELEASED);
    }

    /**
     * Drops {@link #edges} and {@link #dedup}; later reads and adds of
     * out edges throw.
     */
    @Override
    public void releaseOutEdges() {
        setDedup(RELEASED);
        edges = RELEASED_EDGES;
    }

    /**
     * @return {@link #edges}
     * @throws IllegalStateException if {@link #releaseOutEdges()} released it
     */
    private Object @Nullable [] liveEdges() {
        Object[] slots = edges;
        if (slots == RELEASED_EDGES) {
            throw new IllegalStateException("the out edges of " + this
                    + " were released after the fixed point");
        }
        return slots;
    }

    /**
     * @return the number of entries of {@link #edges} in use.
     * @throws IllegalStateException if {@link #releaseOutEdges()} released
     *                               {@link #edges}
     */
    private int used() {
        Object[] slots = liveEdges();
        return slots == null ? 0 : OutEdgeArray.used(slots);
    }

    /**
     * Appends an entry to {@link #edges} and keeps an {@link OutEdgeIndex}
     * table in {@link #dedup} up to date.
     *
     * @param newTarget whether no other entry has the target of this one
     */
    private void append(Object first, @Nullable Object tag, boolean newTarget) {
        Object[] old = edges;
        int used = used();
        Object[] slots = OutEdgeArray.append(old, used, first, tag);
        edges = slots;
        Object set = dedup();
        if (set instanceof EverAdded) {
            return;
        }
        int count = used + 1;
        boolean replaced;
        int capacity;
        if (set == null || set instanceof byte[]) {
            // a paired array of at most MAX_PAIRED entries before this one
            replaced = slots != old;
            capacity = replaced && !OutEdgeArray.isSplit(slots)
                    ? OutEdgeArray.capacity(slots) : used + (used >> 1);
        } else {
            // the table grows apart from the array
            replaced = OutEdgeIndex.capacity(set) < count;
            capacity = used + (used >> 1);
        }
        if (replaced) {
            // option array-index-edge-fingerprints, read only when a table
            // is built
            setDedup(OutEdgeIndex.build(slots, capacity, count,
                    this instanceof ArrayIndex && MapBasedCSManager.hasArrayIndexEdgeFingerprints()));
        } else if (newTarget && set != null) {
            OutEdgeIndex.insert(set, slots, used);
        }
    }

    /**
     * @return the only transfer of an edge stored without an object, from
     * its tag.
     */
    private static Transfer transferOf(Object tag) {
        return tag instanceof FlowKind ? Identity.INSTANCE : ((TypeFilter.EdgeTag) tag).filter();
    }

    /**
     * @return a new edge object for the edge stored without an object as
     * the entry.
     */
    private PointerFlowEdge materialize(Object[] slots, int entry) {
        return materialize(slots, entry, true);
    }

    /**
     * @param withTransfer whether the edge object gets the transfer
     */
    private PointerFlowEdge materialize(Object[] slots, int entry, boolean withTransfer) {
        boolean split = OutEdgeArray.isSplit(slots);
        Object tag = OutEdgeArray.tag(slots, split, entry);
        PointerFlowEdge edge = new PointerFlowEdge(kindOf(tag), this,
                (Pointer) slots[OutEdgeArray.slot(split, entry)]);
        if (withTransfer) {
            edge.addTransfer(transferOf(tag));
        }
        return edge;
    }

    /**
     * @return the kind of an edge stored without an object, from its tag.
     */
    private static FlowKind kindOf(Object tag) {
        return tag instanceof FlowKind kind ? kind : ((TypeFilter.EdgeTag) tag).kind();
    }

    private PointerFlowEdge edgeAt(Object[] slots, int entry) {
        return OutEdgeArray.get(slots, entry) instanceof PointerFlowEdge edge
                ? edge : materialize(slots, entry);
    }

    @Override
    public void forEachOutTransfer(TransferAction action) {
        Object[] slots = liveEdges();
        if (slots == null) {
            return;
        }
        boolean split = OutEdgeArray.isSplit(slots);
        int stride = split ? 1 : OutEdgeArray.PAIR;
        TagColumn column = null;
        for (int i = split ? 1 : 0; i < slots.length; i += stride) {
            Object first = slots[i];
            if (first instanceof PointerFlowEdge edge) {
                Pointer target = edge.target();
                edge.forEachTransfer(transfer -> action.accept(edge, target, transfer));
            } else if (first != null) {
                Object tag;
                if (!split) {
                    tag = slots[i + 1];
                } else if (column != null) {
                    tag = column.tag(i - 1);
                } else {
                    // a column stays in its array, the one tag may give way
                    // to a column when the action adds an edge
                    tag = slots[0];
                    if (tag instanceof TagColumn found) {
                        column = found;
                        tag = found.tag(i - 1);
                    }
                }
                action.accept(null, (Pointer) first, transferOf(tag));
            } else {
                return;
            }
        }
    }

    @Override
    public void removeEdgesIf(Predicate<PointerFlowEdge> filter) {
        Object[] slots = edges;
        int used = used();
        // test every edge before moving any, so that a filter that throws
        // leaves the edges unchanged
        boolean[] removed = new boolean[used];
        boolean any = false;
        for (int entry = 0; entry < used; entry++) {
            removed[entry] = filter.test(edgeAt(slots, entry));
            any |= removed[entry];
        }
        if (!any) {
            return;
        }
        Object set = dedup();
        if (set != RELEASED && !(set instanceof EverAdded)) {
            // the entries in use hold every target ever added, as none
            // was removed before
            int[] targets = null;
            for (int entry = 0; entry < used; entry++) {
                int[] added = IntArraySets.add(targets,
                        OutEdgeIndex.targetIndex(OutEdgeArray.get(slots, entry)));
                if (added != null) {
                    targets = added;
                }
            }
            setDedup(new EverAdded(targets));
        }
        OutEdgeArray.remove(slots, removed);
    }

    @Override
    public Set<PointerFlowEdge> getOutEdges() {
        Object[] slots = edges;
        int used = used();
        ArrayList<PointerFlowEdge> outEdges = new ArrayList<>(used);
        for (int entry = 0; entry < used; entry++) {
            outEdges.add(edgeAt(slots, entry));
        }
        return Collections.unmodifiableSet(new ArraySet<>(outEdges, true));
    }

    @Override
    public int getOutDegree() {
        return used();
    }

    @Override
    public @Nullable PointerFlowEdge outEdgeObjectAt(int entry) {
        return OutEdgeArray.get(slotsOf(entry), entry) instanceof PointerFlowEdge edge ? edge : null;
    }

    @Override
    public Pointer outTargetAt(int entry) {
        Object first = OutEdgeArray.get(slotsOf(entry), entry);
        return first instanceof PointerFlowEdge edge ? edge.target() : (Pointer) first;
    }

    @Override
    public Transfer outTransferAt(int entry) {
        Object[] slots = slotsOf(entry);
        boolean split = OutEdgeArray.isSplit(slots);
        if (slots[OutEdgeArray.slot(split, entry)] instanceof PointerFlowEdge) {
            throw new IllegalArgumentException("entry " + entry + " of " + this
                    + " is stored as an edge object");
        }
        return transferOf(OutEdgeArray.tag(slots, split, entry));
    }

    /**
     * @return {@link #edges}, which holds the entry in use
     * @throws IllegalArgumentException if the entry is not in use
     */
    private Object[] slotsOf(int entry) {
        Object[] slots = liveEdges();
        if (slots == null || entry < 0 || entry >= OutEdgeArray.capacity(slots)
                || OutEdgeArray.get(slots, entry) == null) {
            throw new IllegalArgumentException("no out edge at " + entry + " of " + this);
        }
        return slots;
    }
}
