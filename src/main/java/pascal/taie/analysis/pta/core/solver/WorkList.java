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

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.pts.HeapOwnerCensus;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.SparseBitSet;

import java.util.ArrayDeque;
import java.util.Arrays;
import java.util.NoSuchElementException;
import java.util.Queue;
import java.util.function.Consumer;

/**
 * Represents work list in pointer analysis.
 * <p>
 * Call edges are polled before pointers. Pointers are polled in the order
 * of their first pending insertion: a pointer that receives a delta while
 * it is pending keeps its place, and the delta is merged into the pending
 * one. The pending pointers are held in a ring (insertion number
 * {@code seq} at slot {@code seq & (capacity - 1)}); a side array by
 * pointer index keeps each pointer's last insertion number. A pointer is
 * pending exactly when the ring slot of its recorded number holds it,
 * since a polled slot is cleared. This needs pointer indexes that are
 * unique among the pointers added to one work list.
 * <p>
 * A pending delta is held either as a {@link PointsToSet} or, when packing
 * is on and it was a large set on arrival, as the packed words of
 * {@link PointsToSetFactory#toPackedLarge}: a large delta usually holds few
 * bits per bit set block, and many deltas can wait at the same time. A
 * merge into a packed delta that already holds every object added is
 * answered on the packed words, which stay packed and are only read. A
 * packed delta that receives more objects stays packed too: packed words
 * that only this slot holds take the objects in place when each falls into
 * one of their non-zero words; otherwise the slot gets new packed words of
 * the union, which only it holds. A delta that is not a set of the factory
 * that the packed words read is merged into a restored set as before. A
 * large set that is stored packed already (as a
 * set shared through a points-to set interner is) is not packed again: the
 * delta holds a {@link SparseBitSet.PackedSnapshot} of its packed words by
 * reference, which a merge or poll restores to the same set the copied words
 * would give; a merge never writes a snapshot's words.
 * <p>
 * The entries of one propagation's fan-out ({@link #addFanOutEntry}, up
 * to {@link #endFanOut()}) share the stored delta of a set they receive by
 * identity: the set is copied, or packed, once for the new entries of the
 * fan-out instead of once per entry. A shared set or shared packed words
 * are flagged in every slot that holds them: a merge there copies the set
 * first, and never writes the shared packed words. A delta handed out by
 * {@link #takePolledDelta()} may thus be the pending delta of other
 * pointers: the caller only reads it.
 * <p>
 * The delta handed out last is never changed either, so, when packing is
 * off, a fan-out entry that receives that very set stores it by reference,
 * flagged shared, instead of a copy, when it is a large set: a delta that
 * passes a pointer unchanged travels on as one object. With packing on
 * the entry packs it as before, since the set in its blocks would wait
 * in place of the smaller packed words. A large set
 * iterates in index order like its copy; a small set iterates in an order
 * its copy need not keep, so it is still copied. A merge of a large set
 * into the slot that already holds that same set changes nothing and is
 * skipped.
 * <p>
 * A fan-out entry whose pointer is pending with a small set and that
 * receives a large set does not copy the large set into the small one: the
 * slot holds an {@link Overlay}, the stored delta of that fan-out source as
 * a base it shares and only reads, plus the small set as a private extra.
 * The poll restores the base and adds the extra: the same objects as the
 * merged set, which is large and so iterates in index order either way.
 * Later small sets that the base does not hold go into the extra; a large
 * one, or an extra grown large, flattens the slot into one delta of its
 * own (packed words of the union where the packed form reads it). The
 * delta handed out last keeps the overlay it was restored from: a fan-out
 * of that very set stores the overlay itself, flagged shared, in its new
 * entries, and builds the overlays of its merges on the same base, so a
 * large set that travels on keeps one base across fan-outs. A merge into a
 * shared overlay copies its extra first.
 * <p>
 * With a cold window (option {@code pack-cold-deltas}), a pending delta that
 * a merge restored or changed and that then waits for as many later merges
 * that restore or change a delta as the window holds without one of its
 * own is packed again by
 * {@link #packColdDeltas()}: it is held as the packed words of
 * {@link PointsToSetFactory#toPackedLarge}, the form a large delta takes
 * on arrival, which the next merge or the poll restores.
 * <p>
 * Equal packed words share one array (with packing on). Edges added one by
 * one, outside a fan-out, can give very many pointers the same large delta,
 * and so can the fan-outs of many pointers with equal sets.
 * Words that a slot gets by a new entry, a union, a flattened overlay or
 * {@link #packColdDeltas()} are compared with the words stored last under
 * their hash ({@link #storePacked}); equal ones are held by reference,
 * flagged shared in both slots. The words of a new overlay base are compared
 * too ({@link #fanOutBase}): an overlay's base is only read, so only the slot
 * the equal words were stored in is flagged. A small set that a merge
 * turns large is packed only where equal words are found, and otherwise
 * stays a set. The objects and their order are the same.
 */
final class WorkList {

    private static final int INITIAL_CAPACITY = 16;

    /**
     * The most distinct sets of one fan-out whose stored deltas are kept
     * for reuse; the entries for further sets are stored as before.
     */
    private static final int FAN_OUT_SOURCES = 8;

    /**
     * The number of packed deltas kept for reuse by equal ones, a power of
     * two: it bounds what the table keeps alive.
     */
    private static final int EQUAL_DELTAS = 1 << 8;

    /**
     * The fewest packed words looked up for reuse: a shared delta gives up
     * merges in place, so smaller ones, whose copies cost little, stay
     * their slot's own. A reuse flags at most two slots (the one it is for,
     * none for an overlay base, and the one the words were stored in), and
     * each gives up its next merge in place. A fan-out source that reused
     * words is not forgotten by such a merge, so each later target of it
     * takes them too ({@link #insertShared}) and gives up its first one.
     */
    private static final int MIN_EQUAL_WORDS = 512;

    /**
     * In place of an insertion number, for words that no slot holds as its
     * own delta. It may also be the number of some entry: where it is taken
     * for one, the entry's slot is only flagged shared, and only if it holds
     * those words, which are flagged in each slot that holds them anyway.
     */
    private static final int NO_SLOT = -1;

    /**
     * The largest ring capacity, a power of two.
     */
    private static final int MAX_CAPACITY = 1 << 30;

    /**
     * Call edges ({@link Edge}) and call hub links ({@link HubLink}) to be
     * processed, in one FIFO.
     */
    private final Queue<Object> callEdges = new ArrayDeque<>();

    private final PointsToSetFactory ptsFactory;

    private final boolean packLarge;

    /**
     * Pending pointers by ring slot; null in a free slot.
     */
    private @Nullable Pointer[] ringPointers = new Pointer[INITIAL_CAPACITY];

    /**
     * Pending deltas by ring slot: a {@link PointsToSet}, packed words or a
     * {@link SparseBitSet.PackedSnapshot}.
     */
    private @Nullable Object[] ringDeltas = new Object[INITIAL_CAPACITY];

    /**
     * By ring slot: whether the slot's delta is a set or packed words that
     * other slots may hold too, so that a merge copies the set first and
     * never writes the packed words.
     */
    private boolean[] ringShared = new boolean[INITIAL_CAPACITY];

    /**
     * Whether {@link #addEntryAgain} checks that the pending delta holds the
     * set (the verify mode of the lambda analysis).
     */
    private final boolean verifyAgain = Boolean.getBoolean("spd.lambda.verify");

    /**
     * The sets received by the current fan-out, in {@code [0, fanSize)}; a
     * forgotten source is null.
     */
    private final @Nullable PointsToSet[] fanSources = new PointsToSet[FAN_OUT_SOURCES];

    /**
     * The stored delta of each fan-out source: a set or packed words.
     */
    private final @Nullable Object[] fanStored = new Object[FAN_OUT_SOURCES];

    /**
     * The insertion number of the first entry of the fan-out that holds each
     * stored delta as its own, or {@link #NO_SLOT}. For reused equal words
     * an earlier entry may hold them too; they are flagged in both.
     */
    private final int[] fanFirstSeq = new int[FAN_OUT_SOURCES];

    /**
     * Whether each stored delta, a set or packed words, is already flagged
     * shared in every slot holding it.
     */
    private final boolean[] fanFlagged = new boolean[FAN_OUT_SOURCES];

    private int fanSize;

    /**
     * By hash, the packed words looked up last and the insertion number of
     * the slot they were looked up for. Every other slot holding them is
     * flagged shared; that slot may own them and change them in place, so
     * they are compared before each reuse. No slot may hold them (the slot
     * kept its set, or was polled). Words first stored as an overlay base
     * were looked up for no slot ({@link #NO_SLOT}): every slot that holds
     * them is flagged. Dropped when no pointer is pending.
     */
    private final long @Nullable [][] equalWords = new long[EQUAL_DELTAS][];

    private final int[] equalSeq = new int[EQUAL_DELTAS];

    /**
     * The packed deltas, and the overlay bases, held by reference as equal
     * words were stored. The later holders that a fan-out source gives its
     * stored words are not counted here.
     */
    private long equalShares;

    /**
     * The new fan-out entries among {@link #equalShares} for which the slot
     * that the equal words were stored in did not hold them any more (it was
     * polled, or holds other words now), or that were stored for no slot.
     * Other slots and overlays may hold them.
     */
    private long unheldFanShares;

    /**
     * Words of the deltas of {@link #unheldFanShares}.
     */
    private long unheldFanShareWords;

    /**
     * Whether the slot that the equal words found last were stored in held
     * them then.
     */
    private boolean equalHeld;

    /**
     * Words of the deltas that gave way to equal words.
     */
    private long equalShareWords;

    /**
     * Whether {@link #equalWords} holds words.
     */
    private boolean equalKept;

    /**
     * The small set of the current fan-out whose sorted indexes were
     * computed last, and those indexes; null when none was.
     */
    private @Nullable PointsToSet fanIndexSource;

    private int @Nullable [] fanIndexes;

    /**
     * Insertion number of the oldest pending pointer.
     */
    private int headSeq;

    /**
     * Number of pending pointers.
     */
    private int size;

    /**
     * Insertion number of the last insertion of each pointer, by pointer
     * index; meaningful only while the pointer is pending.
     */
    private int[] seqByIndex = new int[INITIAL_CAPACITY];

    /**
     * The delta of the pointer returned by the last {@link #pollPointer()},
     * until {@link #takePolledDelta()} hands it over.
     */
    private @Nullable PointsToSet polledDelta;

    /**
     * The delta handed out by the last {@link #takePolledDelta()}, until the
     * next {@link #pollPointer()}.
     */
    private @Nullable PointsToSet takenDelta;

    /**
     * The overlay that the delta of the last {@link #pollPointer()} was
     * restored from, if it was one; it moves on with the delta to
     * {@link #takenOverlay}.
     */
    private @Nullable Overlay polledOverlay;

    /**
     * The overlay that {@link #takenDelta} was restored from, if it was
     * one: it holds the same objects, and no slot writes it.
     */
    private @Nullable Overlay takenOverlay;

    private int pendingPeak;

    private long newEntries;

    private long mergedEntries;

    private long packs;

    private long unpacks;

    /**
     * The packs that took a snapshot of a set's packed words by reference.
     */
    private long packedByReference;

    /**
     * Words of the packs that copied a set's words, and of those that took
     * them by reference.
     */
    private long packedCopyWords;

    private long packedReferenceWords;

    private long sharedEntries;

    private long sharedCopies;

    /**
     * The new entries that stored the delta handed out last by reference.
     */
    private long referencedEntries;

    /**
     * The merges skipped as the slot already held the merged set.
     */
    private long skippedMerges;

    /**
     * The merges into a packed delta that held every object added, answered
     * on its packed words without a restore.
     */
    private long packedUnchangedMerges;

    /**
     * The merges into packed words held by one slot alone that took the
     * objects added in place.
     */
    private long packedInPlaceMerges;

    /**
     * The merges into a packed delta that gave the slot new packed words of
     * the union.
     */
    private long packedUnionMerges;

    /**
     * The overlays made by a merge, the merges into an overlay that kept
     * it (unchanged or into its extra), the overlays flattened, and the new
     * entries that stored the overlay of the delta handed out last.
     */
    private long overlays;

    private long overlayMerges;

    private long overlayFlattenings;

    private long overlayEntries;

    /**
     * The merges into an overlay of the extra of a set restored from an
     * overlay on the same base.
     */
    private long overlayBaseMerges;

    /**
     * The copies of a shared overlay's extra before a merge writes it.
     */
    private long overlayExtraCopies;

    /**
     * The fan-out sources whose stored delta was first kept as a base that
     * no entry of the fan-out was made with: a new stored delta (packed or
     * copied), the equal words stored before that it gave way to (which
     * entries may hold), the overlay of the delta handed out last, or that
     * delta.
     */
    private long overlayBaseStores;

    /**
     * The computations of a small set's sorted indexes for a merge into a
     * packed base or delta.
     */
    private long indexComputations;

    /**
     * Whether the measurement counters below are kept; they change no
     * result and no order.
     */
    private final boolean counting;

    /**
     * Objects in the polled deltas and in the differences their
     * propagations made, and the polls whose difference was empty
     * (see {@link #recordPropagation}).
     */
    private long polledBits;

    private long diffBits;

    private long emptyDiffPolls;

    /**
     * Estimated bytes of the packed words of the deltas made by packing
     * a large set.
     */
    private long packedBytes;

    /**
     * Merges into a pending delta that already held every object added.
     */
    private long mergesUnchanged;

    /**
     * The window over the pointers whose pending deltas were merged last,
     * or null without a cold window.
     */
    private final @Nullable ColdSetQueue coldDeltas;

    private final @Nullable Consumer<Pointer> packColdDelta;

    /**
     * By ring slot, with a cold window: whether the slot's packed words
     * were packed by {@link #packColdDeltas()}.
     */
    private boolean @Nullable [] ringCold;

    /**
     * Pending deltas packed by {@link #packColdDeltas()}, the words they
     * were packed into, and the restores of such deltas by a merge or poll.
     */
    private long coldPacks;

    private long coldPackedWords;

    private long coldUnpacks;

    /**
     * @param ptsFactory the factory of the pending sets
     * @param packLarge  whether a pending delta that is a large set on
     *                   arrival is held as packed words
     */
    WorkList(PointsToSetFactory ptsFactory, boolean packLarge) {
        this(ptsFactory, packLarge, false, 0);
    }

    /**
     * @param ptsFactory the factory of the pending sets
     * @param packLarge  whether a pending delta that is a large set on
     *                   arrival is held as packed words
     * @param counting   whether the measurement counters are kept
     */
    WorkList(PointsToSetFactory ptsFactory, boolean packLarge, boolean counting) {
        this(ptsFactory, packLarge, counting, 0);
    }

    /**
     * @param ptsFactory the factory of the pending sets
     * @param packLarge  whether a pending delta that is a large set on
     *                   arrival is held as packed words
     * @param coldWindow the merges a merged pending delta waits for without
     *                   one of its own before {@link #packColdDeltas()}
     *                   packs it; 0 packs no merged delta
     */
    WorkList(PointsToSetFactory ptsFactory, boolean packLarge, int coldWindow) {
        this(ptsFactory, packLarge, false, coldWindow);
    }

    /**
     * @param ptsFactory the factory of the pending sets
     * @param packLarge  whether a pending delta that is a large set on
     *                   arrival is held as packed words
     * @param counting   whether the measurement counters are kept
     * @param coldWindow the merges a merged pending delta waits for without
     *                   one of its own before {@link #packColdDeltas()}
     *                   packs it; 0 packs no merged delta
     */
    WorkList(PointsToSetFactory ptsFactory, boolean packLarge, boolean counting, int coldWindow) {
        if (coldWindow < 0) {
            throw new IllegalArgumentException("negative cold window: " + coldWindow);
        }
        this.ptsFactory = ptsFactory;
        this.packLarge = packLarge;
        this.counting = counting;
        if (coldWindow > 0) {
            coldDeltas = new ColdSetQueue(coldWindow);
            packColdDelta = this::packColdDelta;
            ringCold = new boolean[INITIAL_CAPACITY];
        } else {
            coldDeltas = null;
            packColdDelta = null;
        }
    }

    /**
     * Adds the set to the pending delta of the pointer, or adds the
     * pointer with a copy of the set.
     */
    void addEntry(Pointer pointer, PointsToSet pointsToSet) {
        int slot = pendingSlot(pointer);
        if (slot >= 0) {
            merge(slot, pointsToSet, false);
        } else {
            Object delta = newDelta(pointsToSet);
            int seq = insert(pointer, delta);
            if (delta instanceof long[] words) {
                storePacked(seq & (ringPointers.length - 1), words);
            }
        }
    }

    /**
     * {@link #addEntry} of a set that was added to the pointer before by
     * {@link #addEntry}, with no poll since and the set unchanged: the
     * pending delta holds it. The set is not compared with a delta that keeps
     * its form under any such merge, a packed or a large one; a small one may
     * turn large, and an overlay may be flattened, so they take the set as
     * ever. Leaves the same state as {@link #addEntry} and the same counters
     * but {@link #indexComputations()}.
     *
     * @return whether the set was not compared
     */
    boolean addEntryAgain(Pointer pointer, PointsToSet pointsToSet) {
        int slot = pendingSlot(pointer);
        if (verifyAgain) {
            verifyHeld(slot, pointer, pointsToSet);
        }
        if (slot >= 0) {
            Object pending = ringDeltas[slot];
            if (pending instanceof PointsToSet held) {
                if (held != pointsToSet && !ringShared[slot] && fanSize == 0
                        && ptsFactory.isLarge(held)) {
                    countUnchangedMerge();
                    touchCold(slot);
                    return true;
                }
            } else if (!(pending instanceof Overlay)) {
                countUnchangedMerge();
                ++packedUnchangedMerges;
                return true;
            }
        }
        addEntry(pointer, pointsToSet);
        return false;
    }

    /**
     * Checks in the verify mode what {@link #addEntryAgain} relies on.
     *
     * @throws AnalysisException if the pointer is not pending, or its pending
     *                           delta lacks an object of {@code pointsToSet}
     */
    private void verifyHeld(int slot, Pointer pointer, PointsToSet pointsToSet) {
        Object pending = slot >= 0 ? ringDeltas[slot] : null;
        boolean holds;
        if (pending instanceof PointsToSet held) {
            holds = true;
            for (CSObj obj : pointsToSet) {
                holds &= held.contains(obj);
            }
        } else if (pending instanceof Overlay) {
            // merged as ever
            return;
        } else {
            holds = pending != null && packedContainsAll(pending, pointsToSet,
                    ptsFactory.sortedSmallIndexes(pointsToSet));
        }
        if (!holds) {
            throw new AnalysisException("[spd] lambda verify: the pending delta of " + pointer
                    + " does not hold the set added before");
        }
    }

    private void countUnchangedMerge() {
        ++mergedEntries;
        if (counting) {
            ++mergesUnchanged;
        }
    }

    /**
     * {@link #addEntry} for one target of the current fan-out: a new entry
     * reuses the stored delta of an earlier new entry of this fan-out that
     * received the same set. The caller does not change the set before
     * {@link #endFanOut()}.
     */
    void addFanOutEntry(Pointer pointer, PointsToSet pointsToSet) {
        int slot = pendingSlot(pointer);
        if (slot >= 0) {
            merge(slot, pointsToSet, true);
            return;
        }
        int source = fanSourceIndex(pointsToSet);
        if (source >= 0) {
            insertShared(pointer, source);
            return;
        }
        Overlay overlay = takenOverlayOf(pointsToSet);
        if (overlay != null) {
            // the overlay the set was restored from: no slot writes it
            int seq = insert(pointer, overlay);
            ringShared[seq & (ringPointers.length - 1)] = true;
            ++overlayEntries;
            addFanSource(pointsToSet, overlay, seq, true);
            return;
        }
        boolean referenced = !packLarge && pointsToSet == takenDelta
                && ptsFactory.isLarge(pointsToSet);
        Object stored = referenced ? pointsToSet : newDelta(pointsToSet);
        int seq = insert(pointer, stored);
        int slotOfNew = seq & (ringPointers.length - 1);
        if (referenced) {
            ringShared[slotOfNew] = true;
            ++referencedEntries;
        }
        if (stored instanceof long[] words) {
            storePacked(slotOfNew, words);
            if (ringDeltas[slotOfNew] != words && !equalHeld) {
                ++unheldFanShares;
                unheldFanShareWords += words.length;
            }
        }
        // the delta the slot holds now: equal words are flagged in every
        // slot that holds them, the slot's own words are not yet
        addFanSource(pointsToSet, ringDeltas[slotOfNew], seq, ringShared[slotOfNew]);
    }

    /**
     * @return the index of {@code pointsToSet} among the sources of the
     * current fan-out, or -1
     */
    private int fanSourceIndex(PointsToSet pointsToSet) {
        for (int i = 0; i < fanSize; ++i) {
            if (fanSources[i] == pointsToSet) {
                return i;
            }
        }
        return -1;
    }

    /**
     * Keeps the stored delta of a fan-out source for reuse while fewer than
     * {@link #FAN_OUT_SOURCES} are kept.
     *
     * @param firstSeq the insertion number of the first entry holding it,
     *                 or {@link #NO_SLOT} if none holds it as its own delta
     *                 that a merge may write
     * @param flagged  whether every slot holding it is flagged shared
     */
    private void addFanSource(PointsToSet pointsToSet, Object stored, int firstSeq,
                              boolean flagged) {
        if (fanSize < FAN_OUT_SOURCES) {
            fanSources[fanSize] = pointsToSet;
            fanStored[fanSize] = stored;
            fanFirstSeq[fanSize] = firstSeq;
            fanFlagged[fanSize] = flagged;
            ++fanSize;
        }
    }

    /**
     * @return the overlay that {@code pointsToSet} was restored from, if it
     * is the delta handed out last and that was restored from one
     */
    private @Nullable Overlay takenOverlayOf(PointsToSet pointsToSet) {
        return pointsToSet == takenDelta ? takenOverlay : null;
    }

    /**
     * Ends the current fan-out: later entries store their own deltas.
     */
    void endFanOut() {
        Arrays.fill(fanSources, 0, fanSize, null);
        Arrays.fill(fanStored, 0, fanSize, null);
        fanSize = 0;
        fanIndexSource = null;
        fanIndexes = null;
    }

    /**
     * @return the ring slot of the pointer if it is pending, else -1
     */
    private int pendingSlot(Pointer pointer) {
        int index = pointer.getIndex();
        if (index < seqByIndex.length) {
            int slot = seqByIndex[index] & (ringPointers.length - 1);
            if (ringPointers[slot] == pointer) {
                return slot;
            }
        }
        return -1;
    }

    /**
     * Adds a pointer that is not pending, with its delta.
     *
     * @return the insertion number of the new entry
     */
    private int insert(Pointer pointer, Object delta) {
        if (size == ringPointers.length) {
            growRing();
        }
        int index = pointer.getIndex();
        if (index >= seqByIndex.length) {
            growIndex(index);
        }
        int seq = headSeq + size;
        int slot = seq & (ringPointers.length - 1);
        ringPointers[slot] = pointer;
        ringDeltas[slot] = delta;
        ringShared[slot] = false;
        if (ringCold != null) {
            ringCold[slot] = false;
        }
        seqByIndex[index] = seq;
        ++size;
        ++newEntries;
        if (size > pendingPeak) {
            pendingPeak = size;
        }
        return seq;
    }

    /**
     * Adds a pointer that is not pending with the stored delta of fan-out
     * source {@code i}. A stored set or stored packed words are flagged in
     * their first slot when they get a second holder and that slot still
     * holds them: no merge has changed them there, as an in-place merge
     * forgets the source (a union merge gives the slot other words, flagged
     * only if they are equal ones stored before). Equal words that the source
     * took are flagged in every slot already, so no merge changes them in
     * place and the source is kept to the end of the fan-out. A snapshot is
     * flagged too; no merge writes its words in any case.
     */
    private void insertShared(Pointer pointer, int i) {
        Object stored = fanStored[i];
        flagStored(i);
        int seq = insert(pointer, stored);
        ringShared[seq & (ringPointers.length - 1)] = true;
        ++sharedEntries;
    }

    /**
     * Flags the stored delta of fan-out source {@code i} shared in its first
     * slot if that slot still holds it, before a second holder (an entry or
     * an overlay's base) takes it.
     */
    private void flagStored(int i) {
        if (!fanFlagged[i]) {
            int first = fanFirstSeq[i] & (ringPointers.length - 1);
            if (ringDeltas[first] == fanStored[i]) {
                ringShared[first] = true;
            }
            fanFlagged[i] = true;
        }
    }

    /**
     * @param fanOut whether {@code pointsToSet} is a set of the current
     *               fan-out, which the caller does not change before
     *               {@link #endFanOut()}
     */
    private void merge(int slot, PointsToSet pointsToSet, boolean fanOut) {
        Object pending = ringDeltas[slot];
        if (pending == pointsToSet && ptsFactory.isLarge(pointsToSet)) {
            ++mergedEntries;
            ++skippedMerges;
            // the slot holds every object added: an unchanged merge
            if (counting) {
                ++mergesUnchanged;
            }
            return;
        }
        if (pending instanceof Overlay overlay) {
            mergeIntoOverlay(slot, overlay, pointsToSet, fanOut);
            ++mergedEntries;
            return;
        }
        if (fanOut && pending instanceof PointsToSet held
                && overlayOnto(slot, held, pointsToSet)) {
            ++mergedEntries;
            return;
        }
        if (!(pending instanceof PointsToSet)) {
            int[] indexes = sortedIndexes(pointsToSet, fanOut);
            if (packedContainsAll(pending, pointsToSet, indexes)) {
                // the packed delta holds every object added: an unchanged
                // merge, answered on its words, which stay packed and are
                // only read
                // addEntryAgain relies on this branch having no side effect
                ++mergedEntries;
                ++packedUnchangedMerges;
                if (counting) {
                    ++mergesUnchanged;
                }
                return;
            }
            if (mergePacked(slot, pending, pointsToSet, indexes)) {
                // a changing merge that keeps the delta packed
                ++mergedEntries;
                return;
            }
        }
        PointsToSet set;
        boolean wasSmall = pending instanceof PointsToSet before
                && !ptsFactory.isLarge(before);
        if (pending instanceof PointsToSet held) {
            if (ringShared[slot]) {
                set = held.copy();
                ringDeltas[slot] = set;
                ringShared[slot] = false;
                ++sharedCopies;
            } else {
                if (fanSize != 0) {
                    forgetFanOutSource(held);
                }
                set = held;
            }
        } else {
            countColdRestore(slot);
            set = restore(pending);
            ringDeltas[slot] = set;
            ringShared[slot] = false;
        }
        boolean changed = set.addAll(pointsToSet);
        ++mergedEntries;
        if (counting && !changed) {
            ++mergesUnchanged;
        }
        if (packLarge && wasSmall
                && ptsFactory.packedLargeLength(set) >= MIN_EQUAL_WORDS) {
            long[] words = ptsFactory.toPackedLarge(set);
            if (words != null && shareEqual(slot, words)) {
                return;
            }
        }
        if (coldDeltas != null) {
            coldDeltas.touch(ringPointers[slot]);
        }
    }

    /**
     * Holds {@code words} in {@code slot}, or, with packing on, the equal
     * words stored last under their hash, then flagged shared in this slot
     * and in the slot they were stored in if it still holds them. The caller
     * holds the only reference to {@code words}.
     */
    private void storePacked(int slot, long[] words) {
        ringDeltas[slot] = words;
        ringShared[slot] = false;
        shareEqual(slot, words);
    }

    /**
     * Makes {@code slot} hold the equal words stored last under the hash of
     * {@code words}, flagged shared here and in the slot they were stored in
     * if it still holds them. If there are none the slot is unchanged and
     * {@code words} are kept for later equal ones.
     *
     * @return whether the slot holds the equal words now
     */
    private boolean shareEqual(int slot, long[] words) {
        long[] stored = equalWordsOrKeep(words, seqByIndex[ringPointers[slot].getIndex()]);
        if (stored == null) {
            return false;
        }
        ringDeltas[slot] = stored;
        ringShared[slot] = true;
        return true;
    }

    /**
     * Looks up the equal words stored last under the hash of {@code words},
     * and flags them shared in the slot they were stored in if it still
     * holds them: the caller takes them as a further holder, which never
     * writes them. If there are none, {@code words} are kept for later equal
     * ones.
     *
     * @param seq the insertion number of the slot that may own {@code words},
     *            or {@link #NO_SLOT} if none may write them
     * @return the equal words, or null if there are none or {@code words}
     * are not looked up
     */
    private long @Nullable [] equalWordsOrKeep(long[] words, int seq) {
        if (!packLarge || words.length < MIN_EQUAL_WORDS) {
            return null;
        }
        int hash = SparseBitSet.toPackedHash(words) * 0x9E3779B9;
        int i = hash >>> (Integer.SIZE - Integer.numberOfTrailingZeros(EQUAL_DELTAS));
        long[] stored = equalWords[i];
        if (stored != null && Arrays.equals(stored, words)) {
            int first = equalSeq[i] & (ringPointers.length - 1);
            equalHeld = ringDeltas[first] == stored;
            if (equalHeld) {
                ringShared[first] = true;
            }
            ++equalShares;
            equalShareWords += words.length;
            return stored;
        }
        equalKept = true;
        equalWords[i] = words;
        equalSeq[i] = seq;
        return null;
    }

    /**
     * Counts the restore of the packed delta of {@code slot} if
     * {@link #packColdDeltas()} packed it.
     */
    private void countColdRestore(int slot) {
        if (ringCold != null && ringCold[slot]) {
            ringCold[slot] = false;
            ++coldUnpacks;
        }
    }

    /**
     * Packs the merged pending deltas that left the cold window without a
     * later merge of their own (see the class comment). Called only where
     * no caller reads a pending delta and no fan-out is open: between the
     * solver's polls.
     */
    void packColdDeltas() {
        if (coldDeltas != null && packColdDelta != null && coldDeltas.size() != 0) {
            if (fanSize != 0) {
                throw new IllegalStateException("cold deltas packed during a fan-out");
            }
            coldDeltas.drain(packColdDelta);
        }
    }

    /**
     * Holds the pending delta of {@code pointer} as packed words, if the
     * pointer is pending with a large set that no other slot holds.
     */
    private void packColdDelta(Pointer pointer) {
        int slot = pendingSlot(pointer);
        if (slot < 0 || ringShared[slot]
                || !(ringDeltas[slot] instanceof PointsToSet set)) {
            return;
        }
        long[] words = ptsFactory.toPackedLarge(set);
        if (words != null && ringCold != null) {
            storePacked(slot, words);
            ringCold[slot] = true;
            ++coldPacks;
            coldPackedWords += words.length;
        }
    }

    /**
     * Merges {@code pointsToSet} into the packed delta of {@code slot}
     * without restoring it: in place into packed words that only this slot
     * holds when each object falls into a non-zero word of them, else into
     * new packed words of the union, which only this slot holds. Shared
     * packed words and the words of a snapshot are never written.
     *
     * @return {@code false} if the delta is unchanged because the packed
     * words do not read {@code pointsToSet}, which the caller then merges
     * into a restored set
     */
    private boolean mergePacked(int slot, Object pending, PointsToSet pointsToSet,
                                int @Nullable [] indexes) {
        if (pending instanceof long[] words && !ringShared[slot]
                && (indexes != null
                ? ptsFactory.packedLargeAddAllInPlace(words, indexes)
                : ptsFactory.packedLargeAddAllInPlace(words, pointsToSet))) {
            if (fanSize != 0) {
                forgetFanOutSource(words);
            }
            ++packedInPlaceMerges;
            return true;
        }
        long[] union = packedUnion(pending, pointsToSet, indexes);
        if (union == null) {
            return false;
        }
        storePacked(slot, union);
        ++packedUnionMerges;
        return true;
    }

    /**
     * @param packed  packed words or a snapshot of them; only read
     * @param indexes the sorted indexes of {@code pointsToSet} if it is a
     *                small set of the factory, else null
     * @return new packed words of the union, or null if the packed form
     * does not read {@code pointsToSet}
     */
    private long @Nullable [] packedUnion(Object packed, PointsToSet pointsToSet,
                                          int @Nullable [] indexes) {
        if (packed instanceof SparseBitSet.PackedSnapshot snapshot) {
            return indexes != null
                    ? ptsFactory.packedLargeUnion(snapshot, indexes)
                    : ptsFactory.packedLargeUnion(snapshot, pointsToSet);
        }
        return indexes != null
                ? ptsFactory.packedLargeUnion((long[]) packed, indexes)
                : ptsFactory.packedLargeUnion((long[]) packed, pointsToSet);
    }

    /**
     * @return the sorted indexes of {@code pointsToSet} if it is a small set
     * of the factory, else null; computed once per set of a fan-out
     */
    private int @Nullable [] sortedIndexes(PointsToSet pointsToSet, boolean fanOut) {
        if (fanOut && fanIndexSource == pointsToSet) {
            return fanIndexes;
        }
        int[] indexes = ptsFactory.sortedSmallIndexes(pointsToSet);
        if (indexes != null) {
            ++indexComputations;
        }
        if (fanOut) {
            fanIndexSource = pointsToSet;
            fanIndexes = indexes;
        }
        return indexes;
    }

    /**
     * Holds {@code held}, the small pending set of {@code slot}, as the
     * extra of an overlay on the stored delta of {@code pointsToSet}, a
     * large set of the current fan-out, instead of adding the large set to
     * it. An extra that grows large flattens the overlay at once.
     *
     * @return {@code false} if the slot is unchanged: {@code held} is
     * large, {@code pointsToSet} is small, or the fan-out keeps no further
     * source
     */
    private boolean overlayOnto(int slot, PointsToSet held, PointsToSet pointsToSet) {
        if (!ptsFactory.isLarge(pointsToSet) || !ptsFactory.addAllTurnsLarge(held, pointsToSet)) {
            // only where the merged set is large, which iterates in index
            // order as the restored overlay does
            return false;
        }
        Object base = fanOutBase(pointsToSet);
        if (base == null) {
            return false;
        }
        PointsToSet extra;
        if (ringShared[slot]) {
            extra = held.copy();
            ++sharedCopies;
        } else {
            if (fanSize != 0) {
                forgetFanOutSource(held);
            }
            extra = held;
        }
        if (base instanceof Overlay shared) {
            // the same base as the overlay the large set was restored from
            extra.addAll(shared.extra);
            base = shared.base;
        }
        Overlay overlay = new Overlay(base, extra);
        ringDeltas[slot] = overlay;
        ringShared[slot] = false;
        ++overlays;
        touchCold(slot);
        if (ptsFactory.isLarge(extra)) {
            flatten(slot, overlay);
        }
        return true;
    }

    /**
     * @return the stored delta of {@code pointsToSet}, a large set of the
     * current fan-out, flagged shared in every slot that holds it as its
     * own delta, so that an overlay may take it as its base; stored now if
     * the fan-out has none for it; null if the fan-out keeps no further
     * source
     */
    private @Nullable Object fanOutBase(PointsToSet pointsToSet) {
        int i = fanSourceIndex(pointsToSet);
        if (i >= 0) {
            flagStored(i);
            return fanStored[i];
        }
        if (fanSize == FAN_OUT_SOURCES) {
            return null;
        }
        Overlay overlay = takenOverlayOf(pointsToSet);
        Object stored;
        if (overlay != null) {
            stored = overlay;
        } else if (!packLarge && pointsToSet == takenDelta) {
            // the delta handed out last is never changed
            stored = pointsToSet;
        } else {
            stored = newDelta(pointsToSet);
            if (stored instanceof long[] words) {
                long[] equal = equalWordsOrKeep(words, NO_SLOT);
                if (equal != null) {
                    stored = equal;
                }
            }
        }
        ++overlayBaseStores;
        addFanSource(pointsToSet, stored, NO_SLOT, true);
        return stored;
    }

    /**
     * Merges {@code pointsToSet} into the overlay of {@code slot}: an
     * unchanged merge if it is the base, or if the delta it was stored as
     * or restored from (its stored delta in the current fan-out, or the
     * overlay of the delta handed out last) is this overlay or its base;
     * else the extra of an overlay on the same base, or a small set that the
     * base does not hold, goes into the extra, first copied if the overlay
     * is shared; another large set flattens the overlay together with it
     * ({@link #flattenWith}).
     */
    private void mergeIntoOverlay(int slot, Overlay overlay, PointsToSet pointsToSet,
                                  boolean fanOut) {
        Object from = storedOrTakenOverlay(pointsToSet, fanOut);
        if (pointsToSet == overlay.base || from == overlay
                || (from != null && from == overlay.base)) {
            countOverlayUnchanged();
            return;
        }
        PointsToSet adding = pointsToSet;
        if (from instanceof Overlay other && other.base == overlay.base) {
            // the same base: only the other overlay's extra is new
            adding = other.extra;
            ++overlayBaseMerges;
        } else if (ptsFactory.isLarge(pointsToSet)) {
            flattenWith(slot, overlay, pointsToSet);
            return;
        }
        if (baseContainsAll(overlay.base, adding, adding == pointsToSet && fanOut)) {
            countOverlayUnchanged();
            return;
        }
        Overlay own = overlay;
        if (ringShared[slot]) {
            own = new Overlay(overlay.base, overlay.extra.copy());
            ringDeltas[slot] = own;
            ringShared[slot] = false;
            ++overlayExtraCopies;
        }
        boolean changed = own.extra.addAll(adding);
        if (counting && !changed) {
            ++mergesUnchanged;
        }
        touchCold(slot);
        if (ptsFactory.isLarge(own.extra)) {
            flatten(slot, own);
        } else {
            ++overlayMerges;
        }
    }

    /**
     * @return the stored delta of {@code pointsToSet} if it is a source of
     * the current fan-out ({@code fanOut} only), else the overlay it was
     * restored from if it is the delta handed out last; either holds the
     * same objects as {@code pointsToSet}, and no slot writes it
     */
    private @Nullable Object storedOrTakenOverlay(PointsToSet pointsToSet, boolean fanOut) {
        if (fanOut) {
            int i = fanSourceIndex(pointsToSet);
            if (i >= 0) {
                return fanStored[i];
            }
        }
        return takenOverlayOf(pointsToSet);
    }

    /**
     * Replaces the overlay of {@code slot} with one delta of the slot's own
     * holding its objects and those of {@code large}, copying the base once:
     * new packed words of the union of the packed base and {@code large},
     * which then take the extra in place, or, when the extra falls outside
     * their non-zero words, give way to the union with it; else (a set base,
     * or a set the packed form does not read) the restored or copied base
     * with the extra and {@code large} added. The base and the extra are
     * only read.
     */
    private void flattenWith(int slot, Overlay overlay, PointsToSet large) {
        long[] union = overlay.base instanceof PointsToSet
                ? null
                : packedUnion(overlay.base, large, null);
        if (union != null) {
            int[] indexes = sortedIndexes(overlay.extra, false);
            boolean inPlace = indexes != null
                    ? ptsFactory.packedLargeAddAllInPlace(union, indexes)
                    : ptsFactory.packedLargeAddAllInPlace(union, overlay.extra);
            if (!inPlace) {
                union = packedUnion(union, overlay.extra, indexes);
            }
        }
        if (union != null) {
            storePacked(slot, union);
        } else {
            PointsToSet set = materialize(overlay);
            boolean changed = set.addAll(large);
            if (counting && !changed) {
                ++mergesUnchanged;
            }
            ringDeltas[slot] = set;
            ringShared[slot] = false;
            touchCold(slot);
        }
        ++overlayFlattenings;
    }

    private void countOverlayUnchanged() {
        ++overlayMerges;
        if (counting) {
            ++mergesUnchanged;
        }
    }

    /**
     * @param fanOut whether {@code pointsToSet} is a set of the current
     *               fan-out
     * @return whether the base of an overlay holds every object of the
     * small set {@code pointsToSet}; the base is only read
     */
    private boolean baseContainsAll(Object base, PointsToSet pointsToSet, boolean fanOut) {
        if (base instanceof PointsToSet set) {
            return pointsToSet.objects().allMatch(set::contains);
        }
        return packedContainsAll(base, pointsToSet, sortedIndexes(pointsToSet, fanOut));
    }

    /**
     * Replaces the overlay of {@code slot} with one delta of the slot's
     * own holding the same objects: new packed words of the union where
     * the packed base reads the extra, else the restored set.
     */
    private void flatten(int slot, Overlay overlay) {
        long[] union = overlay.base instanceof PointsToSet
                ? null
                : packedUnion(overlay.base, overlay.extra, null);
        if (union != null) {
            storePacked(slot, union);
        } else {
            ringDeltas[slot] = materialize(overlay);
            ringShared[slot] = false;
        }
        ++overlayFlattenings;
    }

    /**
     * @return a new set of the objects of the overlay: its base restored,
     * or copied, and its extra added
     */
    private PointsToSet materialize(Overlay overlay) {
        PointsToSet set = overlay.base instanceof PointsToSet base
                ? base.copy()
                : restore(overlay.base);
        set.addAll(overlay.extra);
        return set;
    }

    private void touchCold(int slot) {
        if (coldDeltas != null) {
            coldDeltas.touch(ringPointers[slot]);
        }
    }

    /**
     * Stops reusing the stored set or packed words that a merge is about to
     * change, or has changed, in place.
     */
    private void forgetFanOutSource(Object held) {
        for (int i = 0; i < fanSize; ++i) {
            if (fanStored[i] == held) {
                fanSources[i] = null;
                fanStored[i] = null;
            }
        }
    }

    private Object newDelta(PointsToSet pointsToSet) {
        if (packLarge) {
            SparseBitSet.PackedSnapshot snapshot = ptsFactory.packedLargeSnapshot(pointsToSet);
            if (snapshot != null) {
                ++packs;
                ++packedByReference;
                packedReferenceWords += snapshot.length();
                return snapshot;
            }
            long[] packed = ptsFactory.toPackedLarge(pointsToSet);
            if (packed != null) {
                ++packs;
                packedCopyWords += packed.length;
                if (counting) {
                    packedBytes += longArrayBytes(packed);
                }
                return packed;
            }
        }
        return pointsToSet.copy();
    }

    /**
     * @return whether a packed pending delta (packed words or a snapshot of
     * them) holds every object of {@code pointsToSet}, told on its words
     * without a restore
     *
     * @param indexes the sorted indexes of {@code pointsToSet} if it is a
     *                small set of the factory, else null
     */
    private boolean packedContainsAll(Object packed, PointsToSet pointsToSet,
                                      int @Nullable [] indexes) {
        if (packed instanceof SparseBitSet.PackedSnapshot snapshot) {
            return indexes != null
                    ? ptsFactory.packedLargeContainsAll(snapshot, indexes)
                    : ptsFactory.packedLargeContainsAll(snapshot, pointsToSet);
        }
        return indexes != null
                ? ptsFactory.packedLargeContainsAll((long[]) packed, indexes)
                : ptsFactory.packedLargeContainsAll((long[]) packed, pointsToSet);
    }

    /**
     * @return a new set restored from a packed pending delta: packed words
     * or a snapshot of them.
     */
    private PointsToSet restore(Object packed) {
        ++unpacks;
        return packed instanceof SparseBitSet.PackedSnapshot snapshot
                ? ptsFactory.ofPackedLarge(snapshot)
                : ptsFactory.ofPackedLarge((long[]) packed);
    }

    /**
     * Doubles the ring. A pending insertion number keeps its meaning: the
     * pending numbers are consecutive and fewer than the old capacity, so
     * they map to distinct slots of the new ring.
     */
    private void growRing() {
        int oldCapacity = ringPointers.length;
        if (oldCapacity == MAX_CAPACITY) {
            throw new IllegalStateException("work list holds too many pointers");
        }
        int oldMask = oldCapacity - 1;
        int newMask = oldCapacity * 2 - 1;
        Pointer[] newPointers = new Pointer[oldCapacity * 2];
        Object[] newDeltas = new Object[oldCapacity * 2];
        boolean[] newShared = new boolean[oldCapacity * 2];
        boolean[] oldCold = ringCold;
        boolean[] newCold = oldCold == null ? null : new boolean[oldCapacity * 2];
        for (int i = 0; i < size; ++i) {
            int seq = headSeq + i;
            newPointers[seq & newMask] = ringPointers[seq & oldMask];
            newDeltas[seq & newMask] = ringDeltas[seq & oldMask];
            newShared[seq & newMask] = ringShared[seq & oldMask];
            if (oldCold != null && newCold != null) {
                newCold[seq & newMask] = oldCold[seq & oldMask];
            }
        }
        ringPointers = newPointers;
        ringDeltas = newDeltas;
        ringShared = newShared;
        ringCold = newCold;
    }

    private void growIndex(int index) {
        int length = seqByIndex.length;
        int grown = length + (length >> 1);
        int newLength = grown > index ? grown : index + 1;
        seqByIndex = Arrays.copyOf(seqByIndex, newLength);
    }

    void addEntry(Edge<CSCallSite, CSMethod> edge) {
        callEdges.add(edge);
    }

    boolean hasCallEdge() {
        return !callEdges.isEmpty();
    }

    /**
     * Polls a call edge ({@link Edge}) or a call hub link ({@link HubLink}).
     * For correctness, any call edges in the work list
     * must be processed prior to the pointers: the caller polls pointers
     * only while {@link #hasCallEdge()} is false.
     */
    Object pollCallEdge() {
        Object entry = callEdges.poll();
        if (entry == null) {
            throw new NoSuchElementException();
        }
        return entry;
    }

    /**
     * Queues a call hub link (option {@code call-hubs}) behind the pending
     * call edges.
     */
    void addHubLink(HubLink link) {
        callEdges.add(link);
    }

    /**
     * Polls the oldest pending pointer; its delta follows by
     * {@link #takePolledDelta()}.
     */
    Pointer pollPointer() {
        if (size == 0) {
            throw new NoSuchElementException();
        }
        if (polledDelta != null) {
            throw new IllegalStateException("polled pointer delta not taken");
        }
        takenDelta = null;
        takenOverlay = null;
        int slot = headSeq & (ringPointers.length - 1);
        Pointer pointer = ringPointers[slot];
        Object pending = ringDeltas[slot];
        ringPointers[slot] = null;
        ringDeltas[slot] = null;
        ringShared[slot] = false;
        ++headSeq;
        --size;
        if (size == 0 && equalKept) {
            Arrays.fill(equalWords, null);
            equalKept = false;
        }
        if (fanSize != 0 || fanIndexSource != null) {
            endFanOut();
        }
        if (coldDeltas != null) {
            coldDeltas.forget(pointer);
            countColdRestore(slot);
        }
        if (pending instanceof PointsToSet set) {
            polledDelta = set;
        } else if (pending instanceof Overlay overlay) {
            polledDelta = materialize(overlay);
            polledOverlay = overlay;
        } else {
            polledDelta = restore(pending);
        }
        return pointer;
    }

    /**
     * @return the delta of the pointer returned by the last
     * {@link #pollPointer()}; it can be taken once. The caller only reads
     * it and does not change it later: other pending pointers may hold the
     * same set, and fan-out entries may store it by reference.
     */
    PointsToSet takePolledDelta() {
        PointsToSet delta = polledDelta;
        if (delta == null) {
            throw new IllegalStateException("no polled pointer delta");
        }
        polledDelta = null;
        takenDelta = delta;
        takenOverlay = polledOverlay;
        polledOverlay = null;
        return delta;
    }

    boolean isEmpty() {
        return size == 0 && callEdges.isEmpty();
    }

    /**
     * @return the number of pending pointer entries.
     */
    int pointerEntryCount() {
        return size;
    }

    /**
     * @return the number of pending call edges.
     */
    int callEdgeCount() {
        return callEdges.size();
    }

    int pendingPointers() {
        return size;
    }

    int pendingPeak() {
        return pendingPeak;
    }

    long newEntries() {
        return newEntries;
    }

    long mergedEntries() {
        return mergedEntries;
    }

    long packs() {
        return packs;
    }

    long unpacks() {
        return unpacks;
    }

    /**
     * @return the packs that took a set's packed words by reference
     */
    long packedByReference() {
        return packedByReference;
    }

    /**
     * @return the bytes of the words that packs copied
     */
    long packedCopyBytes() {
        return packedCopyWords * Long.BYTES;
    }

    /**
     * @return the bytes of the words that packs took by reference
     */
    long packedReferenceBytes() {
        return packedReferenceWords * Long.BYTES;
    }

    /**
     * @return the new entries that reused a stored delta of their fan-out
     */
    long sharedEntries() {
        return sharedEntries;
    }

    /**
     * @return the merges that first copied a shared set
     */
    long sharedCopies() {
        return sharedCopies;
    }

    /**
     * @return the new entries that stored the delta handed out last by
     * reference
     */
    long referencedEntries() {
        return referencedEntries;
    }

    /**
     * @return the merges skipped as the slot already held the merged set
     */
    long skippedMerges() {
        return skippedMerges;
    }

    /**
     * @return the merges into a packed delta that held every object added,
     * answered on its packed words without a restore
     */
    long packedUnchangedMerges() {
        return packedUnchangedMerges;
    }

    /**
     * @return the merges into packed words held by one slot alone that took
     * the objects added in place
     */
    long packedInPlaceMerges() {
        return packedInPlaceMerges;
    }

    /**
     * @return the merges into a packed delta that gave the slot new packed
     * words of the union
     */
    long packedUnionMerges() {
        return packedUnionMerges;
    }

    /**
     * @return the overlays made by a merge
     */
    long overlays() {
        return overlays;
    }

    /**
     * @return the merges into an overlay that kept it: unchanged, or into
     * its extra
     */
    long overlayMerges() {
        return overlayMerges;
    }

    /**
     * @return the overlays replaced by one delta of their slot's own
     */
    long overlayFlattenings() {
        return overlayFlattenings;
    }

    /**
     * @return the new entries that stored the overlay of the delta handed
     * out last
     */
    long overlayEntries() {
        return overlayEntries;
    }

    /**
     * @return the merges into an overlay of the extra of a set restored from
     * an overlay on the same base
     */
    long overlayBaseMerges() {
        return overlayBaseMerges;
    }

    /**
     * @return the copies of a shared overlay's extra before a merge wrote it
     */
    long overlayExtraCopies() {
        return overlayExtraCopies;
    }

    /**
     * @return the fan-out sources whose stored delta was first kept as a
     * base that no entry of the fan-out was made with, equal words stored
     * before included
     */
    long overlayBaseStores() {
        return overlayBaseStores;
    }

    /**
     * @return the computations of a small set's sorted indexes for a merge
     * into a packed base or delta
     */
    long indexComputations() {
        return indexComputations;
    }

    /**
     * @return the estimated bytes of the words kept for reuse by equal deltas
     */
    long equalKeptBytes() {
        long bytes = 0;
        for (long[] words : equalWords) {
            if (words != null) {
                bytes += longArrayBytes(words);
            }
        }
        return bytes;
    }

    /**
     * @return the packed deltas and overlay bases held by reference as equal
     * words were stored
     */
    long equalShares() {
        return equalShares;
    }

    /**
     * @return the new fan-out entries among {@link #equalShares()} whose
     * equal words the slot they were stored in did not hold
     */
    long unheldFanShares() {
        return unheldFanShares;
    }

    /**
     * @return the bytes of the deltas of {@link #unheldFanShares()}
     */
    long unheldFanShareBytes() {
        return unheldFanShareWords * Long.BYTES;
    }

    /**
     * @return the pending deltas packed by {@link #packColdDeltas()}
     */
    long coldPacks() {
        return coldPacks;
    }

    /**
     * @return the bytes of the words of the pending deltas packed by
     * {@link #packColdDeltas()}
     */
    long coldPackedBytes() {
        return coldPackedWords * Long.BYTES;
    }

    /**
     * @return the restores, by a merge or poll, of pending deltas packed by
     * {@link #packColdDeltas()}
     */
    long coldUnpacks() {
        return coldUnpacks;
    }

    /**
     * With overlays, three counters count more than their names say:
     * {@code packs} counts every set packed into a stored delta, an entry's
     * or a new base that no entry holds (one kind of
     * {@code overlay_base_stores}); {@code unpacks} counts every restore of
     * packed words, including a packed base restored at the poll or
     * flattening of an overlay; and {@code shared_copies} counts the copies
     * of a shared set before a merge writes it, including a shared small set
     * that becomes an overlay's extra (the copies of a shared overlay's
     * extra are {@code overlay_extra_copies}). The measurement counter
     * {@code merges_unchanged} leaves out a large set that flattens an
     * overlay into packed words, whether or not it adds an object.
     *
     * @return the counters of the pointer entries, for the log; with a cold
     * window, followed by the counters of {@link #packColdDeltas()}; with
     * the measurement counters, followed by those.
     */
    String countersLine() {
        String line = countersLineWithoutWalk();
        if (!counting) {
            return line;
        }
        long[] pending = pendingFootprint();
        return line
                + " pending_packed_bytes=" + pending[0]
                + " pending_set_objects=" + pending[1]
                + " pending_reference_bytes=" + pending[2];
    }

    /**
     * @return {@link #countersLine()} without the counters that walk the
     * pending entries (the {@code pending_packed_bytes},
     * {@code pending_set_objects} and {@code pending_reference_bytes} of the
     * measurement counters), for the progress line
     */
    String countersLineWithoutWalk() {
        String cold = coldDeltas == null ? ""
                : " cold_packs=" + coldPacks
                + " cold_packed_bytes=" + coldPackedBytes()
                + " cold_unpacks=" + coldUnpacks;
        String line = "pending_pointers=" + size
                + " pending_peak=" + pendingPeak
                + " new_entries=" + newEntries
                + " merged_entries=" + mergedEntries
                + " packs=" + packs
                + " unpacks=" + unpacks
                + " shared_entries=" + sharedEntries
                + " shared_copies=" + sharedCopies
                + " packed_by_reference=" + packedByReference
                + " packed_copy_bytes=" + packedCopyBytes()
                + " packed_reference_bytes=" + packedReferenceBytes()
                + " referenced_entries=" + referencedEntries
                + " skipped_merges=" + skippedMerges
                + " packed_unchanged_merges=" + packedUnchangedMerges
                + " packed_in_place_merges=" + packedInPlaceMerges
                + " packed_union_merges=" + packedUnionMerges
                + " overlays=" + overlays
                + " overlay_merges=" + overlayMerges
                + " overlay_flattenings=" + overlayFlattenings
                + " overlay_entries=" + overlayEntries
                + " overlay_base_merges=" + overlayBaseMerges
                + " overlay_extra_copies=" + overlayExtraCopies
                + " overlay_base_stores=" + overlayBaseStores
                + " index_computations=" + indexComputations
                + " equal_shares=" + equalShares
                + " equal_share_bytes=" + equalShareWords * Long.BYTES
                + " equal_kept_bytes=" + equalKeptBytes()
                + " unheld_fan_shares=" + unheldFanShares
                + " unheld_fan_share_bytes=" + unheldFanShareBytes()
                + cold;
        if (!counting) {
            return line;
        }
        return line
                + " polled_bits=" + polledBits
                + " diff_bits=" + diffBits
                + " empty_diff_polls=" + emptyDiffPolls
                + " packed_bytes=" + packedBytes
                + " merges_unchanged=" + mergesUnchanged;
    }

    /**
     * @return whether the measurement counters are kept.
     */
    boolean isCounting() {
        return counting;
    }

    /**
     * Counts one propagation of a polled delta when the counters are kept.
     *
     * @param polledSize the objects in the polled delta
     * @param diffSize   the objects in the difference its propagation made
     */
    void recordPropagation(int polledSize, int diffSize) {
        if (counting) {
            polledBits += polledSize;
            diffBits += diffSize;
            if (diffSize == 0) {
                ++emptyDiffPolls;
            }
        }
    }

    long polledBits() {
        return polledBits;
    }

    long diffBits() {
        return diffBits;
    }

    long emptyDiffPolls() {
        return emptyDiffPolls;
    }

    long packedBytes() {
        return packedBytes;
    }

    long mergesUnchanged() {
        return mergesUnchanged;
    }

    /**
     * Walks the pending entries; an entry that shares its delta counts it
     * again.
     *
     * @return the estimated bytes of the pending packed deltas, the
     * objects in the pending deltas held as sets, and the estimated bytes
     * of the packed words that pending snapshots reference (shared with the
     * set they were taken from while that set is unchanged).
     */
    long[] pendingFootprint() {
        long packedPending = 0;
        long setObjects = 0;
        long referencedPending = 0;
        int mask = ringPointers.length - 1;
        for (int i = 0; i < size; ++i) {
            Object pending = ringDeltas[(headSeq + i) & mask];
            if (pending instanceof Overlay overlay) {
                // the extra, and the base as a delta of its own
                setObjects += overlay.extra.size();
                pending = overlay.base;
            }
            if (pending instanceof long[] packed) {
                packedPending += longArrayBytes(packed);
            } else if (pending instanceof PointsToSet set) {
                setObjects += set.size();
            } else if (pending instanceof SparseBitSet.PackedSnapshot snapshot) {
                referencedPending += 16L + 8L * snapshot.length();
            }
        }
        return new long[]{packedPending, setObjects, referencedPending};
    }

    /**
     * Counts every pending delta, as a set or as packed words, in the
     * census; reads the ring only.
     */
    void addPendingTo(HeapOwnerCensus census) {
        int mask = ringPointers.length - 1;
        for (int i = 0; i < size; ++i) {
            Object pending = ringDeltas[(headSeq + i) & mask];
            if (pending instanceof Overlay overlay) {
                census.addPending(overlay.extra);
                pending = overlay.base;
            }
            if (pending instanceof long[] packed) {
                census.addPending(packed);
            } else if (pending instanceof PointsToSet set) {
                census.addPending(set);
            } else if (pending instanceof SparseBitSet.PackedSnapshot snapshot) {
                census.addPending(snapshot);
            }
        }
    }

    /**
     * @return the estimated bytes of a {@code long[]} on a 64-bit JVM
     * with compressed oops: a 16-byte header and eight bytes a word.
     */
    private static long longArrayBytes(long[] words) {
        return 16L + 8L * words.length;
    }

    /**
     * A pending delta held as a shared base plus a private extra: it holds
     * the objects of both. The base is the stored delta of a large fan-out
     * source (packed words, a snapshot of them, or a large set) and is never
     * written through an overlay; the extra is a small set that only the
     * overlay holds, written only while no other slot holds the overlay.
     */
    private static final class Overlay {

        private final Object base;

        private final PointsToSet extra;

        private Overlay(Object base, PointsToSet extra) {
            this.base = base;
            this.extra = extra;
        }
    }
}
