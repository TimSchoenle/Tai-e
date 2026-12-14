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
import java.util.Deque;
import java.util.NoSuchElementException;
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
     * The number of containment tests whose answers are kept, a power of two.
     */
    static final int CONTAINMENTS = 8;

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
    private final Deque<Object> callEdges = new ArrayDeque<>();

    /**
     * A seeded order of the polls, for tests of order independence; null
     * for the order of the class comment. (The property is a compile-time
     * constant: the class is loaded only if it is set.)
     */
    private final @Nullable PollOrder pollOrder =
            System.getProperty(PollOrder.SEED_PROPERTY) == null ? null : PollOrder.ofProperties();

    /**
     * The order of option {@code worklist-order} other than {@code fifo}
     * ({@link #orderPolls}); null for the order of the class comment.
     */
    private @Nullable PollPriority pollPriority;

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
     * The last containment tests of large sets: whether the packed words
     * {@code [i]} hold every object of the tested set {@code [i]}, both known
     * by identity. Many pending pointers share one packed delta, so the same
     * pair often comes again. Dropped when a pointer is polled, when a
     * fan-out ends and when the solve ends ({@link #dropContainments()});
     * polls of call edges keep them, so over a run of call edges the arrays
     * of the last {@link #CONTAINMENTS} pairs stay alive.
     * <p>
     * Fields, not a class of their own: a class loaded from a jar draws an
     * identity hash code on the loading thread, which would shift the codes
     * of the solve.
     */
    private final @Nullable Object[] containmentPacked = new Object[CONTAINMENTS];

    private final @Nullable Object[] containmentTested = new Object[CONTAINMENTS];

    private final boolean[] containmentHeld = new boolean[CONTAINMENTS];

    /**
     * The index the next pair is kept at; the oldest one when all are used.
     */
    private int nextContainment;

    private boolean containmentsKept;

    /**
     * Whether answers are kept in {@link #containmentHeld}; false only in a
     * test that compares with the list without them.
     */
    private final boolean memoizing;

    /**
     * The option {@code word-merges}.
     */
    private final boolean wordMerges;

    /**
     * Whether each answer of the memo of merges is checked against the merge
     * without it; a test sets it. The counters of the memo are kept only then.
     */
    static boolean verifyMerges = Boolean.getBoolean("spd.mergememo.verify");

    /**
     * The entries of the memo of merges (option {@code pending-merge-memo}),
     * a power of two, and how many of them one pair may be kept in.
     */
    static final int PAIRS = 1 << 8;

    static final int PAIR_WAYS = 4;

    /**
     * The most words that the memo of merges keeps alive, each array counted
     * once per entry that names it.
     */
    static final long MAX_PAIR_WORDS = 1L << 22;

    /**
     * The memo of merges of large sets into packed deltas, or null without
     * the option. Entry {@code i} is for the packed words {@code pairPacked[i]}
     * and the added set {@code pairAdded[i]}, both known by identity: whether
     * the words hold the set, and the words of their union, or null while
     * they are not known.
     * <p>
     * Packed words are named only when no one writes them: words flagged
     * shared, or those of a snapshot. (Sharing flags every slot that holds
     * them, and only a merge into a slot that is not flagged writes words.)
     * The added set is named by its own packed words, by the words it was
     * restored from if it is the delta handed out last
     * ({@link #takenOrigin}), or, up to {@link #endFanOut()}, by itself.
     * A union is named only once a second slot shares it, so it is flagged.
     * So no entry has to be forgotten because words changed.
     * <p>
     * Fields, not a class of their own, and no identity hash codes, for the
     * reason given at {@link #containmentPacked}.
     */
    private final long @Nullable [] @Nullable [] pairPacked;

    private final @Nullable Object @Nullable [] pairAdded;

    private final long @Nullable [] @Nullable [] pairUnion;

    /**
     * The index in {@link #equalWords} of the union of each entry.
     */
    private final int @Nullable [] pairUnionIndex;

    private final boolean @Nullable [] pairHeld;

    /**
     * The way the next pair takes, by group of {@link #PAIR_WAYS} entries.
     */
    private final int @Nullable [] pairNext;

    /**
     * The entries that were put for a set known by itself since the last
     * {@link #endFanOut()}, in {@code [0, pairFanSize)}, each once.
     */
    private final int @Nullable [] pairFan;

    private final boolean @Nullable [] pairInFan;

    private int pairFanSize;

    private long pairWords;

    /**
     * The index in {@link #equalWords} of the words looked up last.
     */
    private int lastEqualIndex;

    /**
     * The packed words or snapshot that the polled delta was restored from,
     * if no one writes them; null otherwise and without the option. It moves
     * on with the delta to {@link #takenOrigin}.
     */
    private @Nullable Object polledOrigin;

    private @Nullable Object takenOrigin;

    /**
     * In verify mode: the hits by kind (answers, unions shared, unions
     * copied, those of them by the origin of the delta), the drops of every
     * entry, and the hashes of the arrays of each entry when it was put.
     */
    private long pairAnswerHits;

    private long pairSharedHits;

    private long pairCopiedHits;

    private long pairOriginHits;

    private long pairClears;

    private final int @Nullable [] pairHashes;

    /**
     * With the measurement counters: the containment tests of sets that are
     * not small, those answered by a kept answer, and the answers
     * dropped as their words were changed in place.
     */
    private long largeTests;

    private long containmentHits;

    private long containmentForgets;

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
        this(ptsFactory, packLarge, counting, coldWindow, true);
    }

    /**
     * For a test that compares with the list without the memo of the
     * containment tests; every other list has it.
     *
     * @param memoizing whether the answers of containment tests are kept
     */
    WorkList(PointsToSetFactory ptsFactory, boolean packLarge, boolean counting, int coldWindow,
             boolean memoizing) {
        this(ptsFactory, packLarge, counting, coldWindow, memoizing, false);
    }

    /**
     * @param wordMerges whether a large set is merged into a small pending
     *                   delta by words ({@link PointsToSetFactory#addAllByWords});
     *                   the results are the same
     */
    WorkList(PointsToSetFactory ptsFactory, boolean packLarge, boolean counting, int coldWindow,
             boolean memoizing, boolean wordMerges) {
        this(ptsFactory, packLarge, counting, coldWindow, memoizing, wordMerges, false);
    }

    /**
     * @param mergeMemo whether the answers and unions of merges into packed
     *                  deltas are kept ({@link #pairPacked}); the results are
     *                  the same
     */
    WorkList(PointsToSetFactory ptsFactory, boolean packLarge, boolean counting, int coldWindow,
             boolean memoizing, boolean wordMerges, boolean mergeMemo) {
        if (coldWindow < 0) {
            throw new IllegalArgumentException("negative cold window: " + coldWindow);
        }
        this.ptsFactory = ptsFactory;
        this.packLarge = packLarge;
        this.counting = counting;
        this.memoizing = memoizing;
        this.wordMerges = wordMerges;
        if (mergeMemo && memoizing) {
            pairPacked = new long[PAIRS][];
            pairAdded = new Object[PAIRS];
            pairUnion = new long[PAIRS][];
            pairUnionIndex = new int[PAIRS];
            pairHeld = new boolean[PAIRS];
            pairNext = new int[PAIRS / PAIR_WAYS];
            pairFan = new int[PAIRS];
            pairInFan = new boolean[PAIRS];
            pairHashes = verifyMerges ? new int[PAIRS] : null;
        } else {
            pairPacked = null;
            pairAdded = null;
            pairUnion = null;
            pairUnionIndex = null;
            pairHeld = null;
            pairNext = null;
            pairFan = null;
            pairInFan = null;
            pairHashes = null;
        }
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
     * {@link #addEntry} of the objects of the set one by one, in iteration
     * order: the same pending objects, and for a small pending delta the same
     * iteration order. The set is added at once where that cannot be told
     * apart: only a set of few objects (whatever its form) that
     * {@link #addEntry} would turn a small pending delta large with for the
     * sum of the sizes alone, though the union may be small, is added by
     * object.
     */
    void addEntryObjects(Pointer pointer, PointsToSet pointsToSet) {
        int slot = pendingSlot(pointer);
        if (slot >= 0 && ringDeltas[slot] instanceof PointsToSet held
                && ptsFactory.addAllTurnsLarge(held, pointsToSet)
                && !ptsFactory.exceedsSmall(pointsToSet)) {
            for (CSObj obj : pointsToSet) {
                addEntry(pointer, ptsFactory.make(obj));
            }
        } else {
            addEntry(pointer, pointsToSet);
        }
    }

    /**
     * {@link #addEntry} of a set that was added to the pointer before by
     * {@link #addEntry}, with no poll since and the set unchanged: the
     * pending delta holds it. The set is not compared with a delta that keeps
     * its form under any such merge, a packed or a large one; a small one may
     * turn large, and an overlay may be flattened, so they take the set as
     * ever. Leaves the same state as {@link #addEntry} and the same counters
     * but {@link #indexComputations()} and {@link #containmentLine()}; it
     * neither asks nor keeps an answer, and the kept ones stay right
     * as no words change.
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
        dropContainments();
        if (pairFanSize != 0) {
            dropFanPairs();
        }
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
        if (pollPriority != null) {
            pollPriority.added(index);
        }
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
            if (indexes != null
                    ? packedContainsAll(pending, pointsToSet, indexes)
                    : packedContainsLarge(slot, pending, pointsToSet, fanOut)) {
                // the packed delta holds every object added: an unchanged
                // merge, answered on its words, which stay packed and are
                // only read
                // addEntryAgain relies on this branch having no side effect
                // but a kept answer, which changes no later one
                ++mergedEntries;
                ++packedUnchangedMerges;
                if (counting) {
                    ++mergesUnchanged;
                }
                return;
            }
            if (mergePacked(slot, pending, pointsToSet, indexes, fanOut)) {
                // a changing merge that keeps the delta packed
                if (ringDeltas[slot] == pending) {
                    // the words were changed in place: a union is a new array
                    int forgotten = forgetContainments(pending);
                    if (counting) {
                        containmentForgets += forgotten;
                    }
                }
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
        boolean changed = wordMerges
                ? ptsFactory.addAllByWords(set, pointsToSet)
                : set.addAll(pointsToSet);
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
        int i = equalIndex(words);
        lastEqualIndex = i;
        long[] stored = equalWords[i];
        if (stored != null && Arrays.equals(stored, words)) {
            shareStored(i, stored);
            ++equalShares;
            equalShareWords += stored.length;
            return stored;
        }
        keepEqual(i, words, seq);
        return null;
    }

    /**
     * @return the index of words of this hash in {@link #equalWords}
     */
    private static int equalIndex(long[] words) {
        int hash = SparseBitSet.toPackedHash(words) * 0x9E3779B9;
        return hash >>> (Integer.SIZE - Integer.numberOfTrailingZeros(EQUAL_DELTAS));
    }

    /**
     * Flags the words {@code stored} at index {@code i} of {@link #equalWords}
     * in the slot they were stored in if it still holds them, for a further
     * holder.
     */
    private void shareStored(int i, long[] stored) {
        int first = equalSeq[i] & (ringPointers.length - 1);
        equalHeld = ringDeltas[first] == stored;
        if (equalHeld) {
            ringShared[first] = true;
        }
    }

    private void keepEqual(int i, long[] words, int seq) {
        equalKept = true;
        equalWords[i] = words;
        equalSeq[i] = seq;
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
                                int @Nullable [] indexes, boolean fanOut) {
        if (verifyMerges && pairPacked != null && pending instanceof long[] own
                && !ringShared[slot]) {
            verifyOwnWords(slot, own);
        }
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
        if (pairPacked != null && indexes == null) {
            long[] packedKey = pairPackedKey(slot, pending);
            Object addedKey = packedKey == null ? null : pairAddedKey(pointsToSet, fanOut);
            if (packedKey != null && addedKey != null) {
                return mergePair(slot, pending, pointsToSet, packedKey, addedKey);
            }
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
     * Never returns {@code packed} itself: {@link #merge} tells by that a change in place from a union.
     *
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
     * {@link #packedContainsAll} for a set that is not small. The answer is
     * kept for the packed words of a set that is stored packed, which are
     * never written, and in a fan-out for a set itself, which the caller does
     * not change before {@link #endFanOut()}.
     */
    private boolean packedContainsLarge(int slot, Object packed, PointsToSet pointsToSet,
                                        boolean fanOut) {
        if (counting) {
            ++largeTests;
        }
        if (!memoizing) {
            return packedContainsAll(packed, pointsToSet, null);
        }
        Object testedKey = ptsFactory.packedLargeKey(pointsToSet);
        if (testedKey == null) {
            if (!fanOut) {
                return packedContainsPair(slot, packed, pointsToSet, false);
            }
            testedKey = pointsToSet;
        }
        Object packedKey = packed instanceof SparseBitSet.PackedSnapshot snapshot
                ? snapshot.key()
                : packed;
        int i = findContainment(packedKey, testedKey);
        if (i >= 0) {
            if (counting) {
                ++containmentHits;
            }
            return containmentHeldAt(i);
        }
        boolean holds = packedContainsPair(slot, packed, pointsToSet, fanOut);
        putContainment(packedKey, testedKey, holds);
        return holds;
    }

    /**
     * @return the words of the packed delta of {@code slot} as an entry of the
     * memo of merges names them, or null if a merge may write them
     */
    private long @Nullable [] pairPackedKey(int slot, Object packed) {
        if (packed instanceof SparseBitSet.PackedSnapshot snapshot) {
            return (long[]) snapshot.key();
        }
        return ringShared[slot] ? (long[]) packed : null;
    }

    /**
     * @return what an entry of the memo of merges names the large set
     * {@code pointsToSet} by, or null if nothing fixes its contents
     */
    private @Nullable Object pairAddedKey(PointsToSet pointsToSet, boolean fanOut) {
        Object origin = takenOrigin;
        if (origin != null && pointsToSet == takenDelta) {
            return origin instanceof SparseBitSet.PackedSnapshot snapshot
                    ? snapshot.key()
                    : origin;
        }
        Object key = ptsFactory.packedLargeKey(pointsToSet);
        return key == null && fanOut ? pointsToSet : key;
    }

    /**
     * @return the first entry of the group that the pair is kept in. Read
     * from the words, which do not change: an identity hash code would be
     * drawn from the sequence of the solve.
     */
    private static int pairGroup(long[] packed, Object added) {
        long mix = pairMix(packed);
        if (added instanceof long[] words) {
            mix = mix * 31 + pairMix(words);
        }
        return (int) ((mix * 0x9E3779B97F4A7C15L) >>> 32) & (PAIRS - PAIR_WAYS);
    }

    private static long pairMix(long[] words) {
        int n = words.length;
        return n == 0 ? 0 : (words[n - 1] * 31 + words[n >> 1]) * 31 + n;
    }

    /**
     * @return the entry of the pair, or -1 if none is kept
     */
    private int findPair(long[] packed, Object added) {
        int group = pairGroup(packed, added);
        for (int i = group; i < group + PAIR_WAYS; ++i) {
            if (pairPacked[i] == packed && pairAdded[i] == added) {
                return i;
            }
        }
        return -1;
    }

    /**
     * Keeps the answer for a pair that has no entry.
     */
    private void putPair(long[] packed, Object added, boolean held) {
        long words = packed.length + (added instanceof long[] a ? (long) a.length : 0);
        if (!roomForPair(words)) {
            return;
        }
        int group = pairGroup(packed, added);
        int way = pairNext[group / PAIR_WAYS];
        pairNext[group / PAIR_WAYS] = (way + 1) & (PAIR_WAYS - 1);
        int i = group + way;
        dropPair(i);
        pairPacked[i] = packed;
        pairAdded[i] = added;
        pairHeld[i] = held;
        pairWords += words;
        if (!(added instanceof long[]) && !pairInFan[i]) {
            pairInFan[i] = true;
            pairFan[pairFanSize++] = i;
        }
        if (pairHashes != null) {
            pairHashes[i] = pairHash(i);
        }
    }

    /**
     * @return whether an entry of so many words may be kept, after every entry
     * was dropped if there was no room for it
     */
    private boolean roomForPair(long words) {
        if (words > MAX_PAIR_WORDS / 4) {
            return false;
        }
        if (pairWords + words > MAX_PAIR_WORDS) {
            dropPairs();
        }
        return true;
    }

    /**
     * Keeps the union of the pair of entry {@code i}: flagged shared words,
     * found at {@code index} of {@link #equalWords}.
     */
    private void putPairUnion(int i, long[] packed, long[] union, int index) {
        if (!roomForPair(union.length) || pairPacked[i] != packed) {
            // too many words, or the entry was dropped to make room
            return;
        }
        pairWords += union.length;
        pairUnion[i] = union;
        pairUnionIndex[i] = index;
        if (pairHashes != null) {
            pairHashes[i] = pairHash(i);
        }
    }

    private void dropPair(int i) {
        long[] packed = pairPacked[i];
        if (packed == null) {
            return;
        }
        pairWords -= packed.length;
        if (pairAdded[i] instanceof long[] added) {
            pairWords -= added.length;
        }
        long[] union = pairUnion[i];
        if (union != null) {
            pairWords -= union.length;
        }
        pairPacked[i] = null;
        pairAdded[i] = null;
        pairUnion[i] = null;
    }

    /**
     * Drops every entry of the memo of merges, and the arrays they keep
     * alive: also when the solve ends.
     */
    void dropPairs() {
        if (pairPacked != null) {
            for (int i = 0; i < PAIRS; ++i) {
                dropPair(i);
            }
            if (verifyMerges) {
                ++pairClears;
            }
        }
    }

    /**
     * Drops the entries of sets that are known by themselves, which the
     * caller may change after the fan-out.
     */
    private void dropFanPairs() {
        for (int k = 0; k < pairFanSize; ++k) {
            int i = pairFan[k];
            pairInFan[i] = false;
            if (!(pairAdded[i] instanceof long[])) {
                dropPair(i);
            }
        }
        pairFanSize = 0;
    }

    /**
     * {@link #packedContainsAll} of a large set, answered by the memo of merges
     * if the pair is kept.
     */
    private boolean packedContainsPair(int slot, Object packed, PointsToSet pointsToSet,
                                       boolean fanOut) {
        long[] packedKey = pairPacked == null ? null : pairPackedKey(slot, packed);
        Object addedKey = packedKey == null ? null : pairAddedKey(pointsToSet, fanOut);
        if (packedKey == null || addedKey == null) {
            return packedContainsAll(packed, pointsToSet, null);
        }
        int i = findPair(packedKey, addedKey);
        if (i >= 0) {
            if (verifyMerges) {
                verifyPairAnswer(i, packed, pointsToSet);
            }
            return pairHeld[i];
        }
        boolean holds = packedContainsAll(packed, pointsToSet, null);
        putPair(packedKey, addedKey, holds);
        return holds;
    }

    /**
     * The union merge of a large set into the packed delta of {@code slot},
     * with the memo of merges: leaves the same state as one without it.
     *
     * @return {@code false} if the delta is unchanged because the packed
     * words do not read {@code pointsToSet}
     */
    private boolean mergePair(int slot, Object pending, PointsToSet pointsToSet,
                              long[] packedKey, Object addedKey) {
        int i = findPair(packedKey, addedKey);
        long[] known = i < 0 ? null : pairUnion[i];
        if (known != null) {
            int index = pairUnionIndex[i];
            if (verifyMerges) {
                verifyStoreOfKnownUnion(i, slot, pending, pointsToSet, known, index);
            } else {
                storeKnownUnion(slot, known, index);
            }
            return true;
        }
        long[] union = packedUnion(pending, pointsToSet, null);
        if (union == null) {
            return false;
        }
        storePacked(slot, union);
        if (i >= 0 && ringDeltas[slot] != union) {
            // the second equal union: flagged in both slots
            putPairUnion(i, packedKey, (long[]) ringDeltas[slot], lastEqualIndex);
        }
        return true;
    }

    /**
     * {@link #storePacked} of new words equal to {@code known}, which are
     * flagged shared, without making or hashing them unless the slot keeps them.
     *
     * @param index the index of such words in {@link #equalWords}
     */
    private void storeKnownUnion(int slot, long[] known, int index) {
        // as if it held the new words, which are no other slot's
        ringDeltas[slot] = null;
        ringShared[slot] = false;
        long[] stored = equalWords[index];
        if (stored != null && (stored == known || Arrays.equals(stored, known))) {
            shareStored(index, stored);
            ringDeltas[slot] = stored;
            ringShared[slot] = true;
        } else {
            long[] own = known.clone();
            ringDeltas[slot] = own;
            keepEqual(index, own, seqByIndex[ringPointers[slot].getIndex()]);
        }
    }

    private int pairHash(int i) {
        return Arrays.hashCode(pairPacked[i]) * 31
                + (pairAdded[i] instanceof long[] added ? Arrays.hashCode(added) : 0) * 17
                + Arrays.hashCode(pairUnion[i]);
    }

    private static void verifyPair(boolean holds, String what) {
        if (!holds) {
            throw new AnalysisException(what);
        }
    }

    /**
     * Checks in verify mode that no array of the entry was written, and that
     * the origin of the delta handed out last still equals it.
     */
    private void verifyPairArrays(int i, PointsToSet pointsToSet) {
        verifyPair(pairHashes == null || pairHashes[i] == pairHash(i),
                "[spd] merge memo verify: words were written");
        Object origin = takenOrigin;
        if (origin != null && pointsToSet == takenDelta) {
            ++pairOriginHits;
            PointsToSet restored = origin instanceof SparseBitSet.PackedSnapshot snapshot
                    ? ptsFactory.ofPackedLarge(snapshot)
                    : ptsFactory.ofPackedLarge((long[]) origin);
            verifyPair(Arrays.equals(ptsFactory.toPackedLarge(restored),
                            ptsFactory.toPackedLarge(pointsToSet)),
                    "[spd] merge memo verify: the delta is not its origin");
        }
    }

    private void verifyPairAnswer(int i, Object packed, PointsToSet pointsToSet) {
        ++pairAnswerHits;
        verifyPairArrays(i, pointsToSet);
        verifyPair(pairHeld[i] == packedContainsAll(packed, pointsToSet, null),
                "[spd] merge memo verify: another answer");
    }

    /**
     * {@link #storeKnownUnion} in verify mode: checks that the slot, the flags
     * and the kept equal words are those that {@link #storePacked} of a
     * new union would leave.
     */
    private void verifyStoreOfKnownUnion(int i, int slot, Object pending,
                                         PointsToSet pointsToSet, long[] known, int index) {
        verifyPairArrays(i, pointsToSet);
        long[] union = packedUnion(pending, pointsToSet, null);
        verifyPair(union != null && Arrays.equals(union, known),
                "[spd] merge memo verify: another union");
        verifyPair(union.length >= MIN_EQUAL_WORDS && equalIndex(union) == index,
                "[spd] merge memo verify: another index");
        for (int s = 0; s < ringDeltas.length; ++s) {
            verifyPair(ringDeltas[s] != known || ringShared[s],
                    "[spd] merge memo verify: a union that is not flagged");
        }
        long[] stored = equalWords[index];
        boolean shares = stored != null && Arrays.equals(stored, union);
        int firstSeq = equalSeq[index];
        int first = firstSeq & (ringPointers.length - 1);
        boolean held = first != slot && ringDeltas[first] == stored;
        boolean firstFlag = first != slot && ringShared[first];
        boolean heldBefore = equalHeld;
        int seq = seqByIndex[ringPointers[slot].getIndex()];
        storeKnownUnion(slot, known, index);
        long[] now = (long[]) ringDeltas[slot];
        boolean right;
        if (shares) {
            ++pairSharedHits;
            right = now == stored && ringShared[slot] && equalWords[index] == stored
                    && equalSeq[index] == firstSeq && equalHeld == held
                    && (first == slot || ringShared[first] == (firstFlag || held));
        } else {
            ++pairCopiedHits;
            right = now != known && Arrays.equals(now, union) && !ringShared[slot]
                    && equalWords[index] == now && equalSeq[index] == seq && equalKept
                    && equalHeld == heldBefore
                    && (first == slot || ringShared[first] == firstFlag);
            for (int s = 0; s < ringDeltas.length; ++s) {
                right &= s == slot || ringDeltas[s] != now;
            }
        }
        verifyPair(right, "[spd] merge memo verify: another slot state");
    }

    /**
     * Checks in verify mode, before a merge writes the words of {@code slot} in
     * place, that no other slot holds them, and no entry names them.
     */
    private void verifyOwnWords(int slot, long[] words) {
        for (int s = 0; s < ringDeltas.length; ++s) {
            Object other = ringDeltas[s];
            verifyPair(s == slot || (other != words
                            && !(other instanceof Overlay overlay && overlay.base == words)),
                    "[spd] merge memo verify: a write of words of two slots");
        }
        for (int i = 0; i < PAIRS; ++i) {
            verifyPair(pairPacked[i] != words && pairAdded[i] != words
                            && pairUnion[i] != words,
                    "[spd] merge memo verify: a write of words of the memo");
        }
        verifyPair(polledOrigin != words && takenOrigin != words,
                "[spd] merge memo verify: a write of the words of a polled delta");
    }

    /**
     * @return the hits of the memo of merges in verify mode, by kind: answers,
     * unions shared, unions copied, hits by the origin of the delta, and drops
     * of every entry
     */
    long[] pairCounters() {
        return new long[]{pairAnswerHits, pairSharedHits, pairCopiedHits, pairOriginHits,
                pairClears};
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

    /**
     * Polls the pending pointers in the order of the priority (option
     * {@code worklist-order}) from now on: each poll moves the pending entry
     * that the priority names to the head ({@link #swapHead}) and polls it.
     * Only the choice of the entry differs; merges and deltas are those of
     * the class comment.
     *
     * @throws IllegalStateException if pointers are pending, an order is
     *                               set already or the seeded test order
     *                               ({@link PollOrder}) is on
     */
    void orderPolls(PollPriority priority) {
        if (size != 0 || pollPriority != null) {
            throw new IllegalStateException("the poll order is set on an empty work list, once");
        }
        if (pollOrder != null) {
            throw new IllegalStateException("worklist-order and -D" + PollOrder.SEED_PROPERTY
                    + " exclude each other");
        }
        pollPriority = priority;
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
        Object entry = pollOrder != null && pollOrder.newestCallEdge()
                ? callEdges.pollLast() : callEdges.poll();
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
     * Polls the oldest pending pointer, or the one the poll priority names
     * ({@link #orderPolls}); its delta follows by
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
        takenOrigin = null;
        dropContainments();
        if (pairFanSize != 0) {
            dropFanPairs();
        }
        if (pollPriority != null) {
            swapHead(seqByIndex[pollPriority.poll()] - headSeq);
        } else if (pollOrder != null) {
            swapHead(pollOrder.nextPointer(size));
        }
        int slot = headSeq & (ringPointers.length - 1);
        Pointer pointer = ringPointers[slot];
        Object pending = ringDeltas[slot];
        if (pairPacked != null && (pending instanceof SparseBitSet.PackedSnapshot
                || (pending instanceof long[] && ringShared[slot]))) {
            polledOrigin = pending;
        }
        ringPointers[slot] = null;
        ringDeltas[slot] = null;
        ringShared[slot] = false;
        ++headSeq;
        --size;
        if (size == 0) {
            dropPairs();
        }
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
     * Exchanges the oldest pending entry with the one {@code place} behind
     * it. Ends the fan-out, whose sources name slots. The kept equal words
     * name the slot that may own them too: packed words that move are
     * flagged shared, so no merge writes them. (The words that move to the
     * head are polled, which only reads them.)
     */
    private void swapHead(int place) {
        if (fanSize != 0 || fanIndexSource != null) {
            endFanOut();
        }
        if (place == 0) {
            return;
        }
        int mask = ringPointers.length - 1;
        int head = headSeq & mask;
        int other = (headSeq + place) & mask;
        Pointer moved = ringPointers[head];
        Pointer polled = ringPointers[other];
        Object movedDelta = ringDeltas[head];
        boolean movedShared = ringShared[head] || movedDelta instanceof long[];
        ringPointers[head] = polled;
        ringDeltas[head] = ringDeltas[other];
        ringShared[head] = ringShared[other];
        ringPointers[other] = moved;
        ringDeltas[other] = movedDelta;
        ringShared[other] = movedShared;
        if (ringCold != null) {
            boolean movedCold = ringCold[head];
            ringCold[head] = ringCold[other];
            ringCold[other] = movedCold;
        }
        seqByIndex[polled.getIndex()] = headSeq;
        seqByIndex[moved.getIndex()] = headSeq + place;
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
        takenOrigin = polledOrigin;
        polledOrigin = null;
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
     * @return the containment tests answered from the memo, if the
     * measurement counters are kept, else 0
     */
    long containmentHits() {
        return containmentHits;
    }

    /**
     * @return the answers dropped from the memo as their words were changed
     * in place, if the measurement counters are kept, else 0
     */
    long containmentForgets() {
        return containmentForgets;
    }

    /**
     * @return the counters of the containment tests of large sets, for the
     * log; apart from {@link #countersLine()}, which stays comparable with
     * that of a list without the memo
     */
    String containmentLine() {
        // not by +, whose call site is linked at its first use and may draw
        // identity hash codes
        return new StringBuilder("large_tests=").append(largeTests)
                .append(" containment_hits=").append(containmentHits)
                .append(" containment_forgets=").append(containmentForgets)
                .toString();
    }

    /**
     * @return the index of the kept answer for the pair, or -1 if there is
     * none
     */
    int findContainment(Object packedKey, Object testedKey) {
        for (int i = 0; i < CONTAINMENTS; ++i) {
            if (containmentPacked[i] == packedKey && containmentTested[i] == testedKey) {
                return i;
            }
        }
        return -1;
    }

    /**
     * @param i an index given by {@link #findContainment}
     */
    boolean containmentHeldAt(int i) {
        return containmentHeld[i];
    }

    /**
     * Keeps the answer for a pair that has none, in place of the oldest one.
     */
    void putContainment(Object packedKey, Object testedKey, boolean answer) {
        int i = nextContainment;
        containmentPacked[i] = packedKey;
        containmentTested[i] = testedKey;
        containmentHeld[i] = answer;
        nextContainment = (i + 1) & (CONTAINMENTS - 1);
        containmentsKept = true;
    }

    /**
     * Drops every answer for packed words that were changed.
     *
     * @return the number of answers dropped
     */
    int forgetContainments(Object packedKey) {
        int dropped = 0;
        for (int i = 0; i < CONTAINMENTS; ++i) {
            if (containmentPacked[i] == packedKey) {
                containmentPacked[i] = null;
                containmentTested[i] = null;
                ++dropped;
            }
        }
        return dropped;
    }

    /**
     * Drops the kept answers of containment tests, and with them the arrays
     * they keep alive. A solve stopped by its time limit has no later poll
     * that would.
     */
    void dropContainments() {
        if (containmentsKept) {
            Arrays.fill(containmentPacked, null);
            Arrays.fill(containmentTested, null);
            nextContainment = 0;
            containmentsKept = false;
        }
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
     * Gives every pending pointer to the action, in ring order from the
     * head; reads the ring only (option {@code probe-snapshot}).
     */
    void forEachPendingPointer(Consumer<Pointer> action) {
        int mask = ringPointers.length - 1;
        for (int i = 0; i < size; ++i) {
            Pointer pointer = ringPointers[(headSeq + i) & mask];
            // the size slots from the head are held: a null is never seen
            if (pointer != null) {
                action.accept(pointer);
            }
        }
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
