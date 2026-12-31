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
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.pts.DelegatePointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.util.Indexer;
import pascal.taie.util.collection.AbstractHybridSet;
import pascal.taie.util.collection.GenericBitSet;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.function.Supplier;

/**
 * The result of a type filter on the whole points-to set of a pointer, kept
 * for the next new edge from the same pointer with the same filter: the
 * initial transfer of a new edge filters the source's whole set, and many
 * new edges start from one pointer (one array store variable and many
 * arrays, one reflective args relay and many callee parameters).
 * <p>
 * A kept result is reused only while the source still holds the same set
 * object at the same size in the same storage (the inner set of a hybrid
 * set, which it replaces when it changes form). Points-to sets only grow,
 * and a hybrid set changes its iteration order only when it changes form,
 * which it may do on an add that adds nothing (it upgrades a full small
 * set before the duplicate check); so the same object at the same size in
 * the same storage holds the same objects in the same order, and the
 * filter, which depends only on its type and the objects, gives an equal
 * result. The one in-place removal, of a set the solver unshares for its
 * caller, clears the cache ({@link #clear()}). Consumers only read the
 * results (the filter may return its input itself).
 * <p>
 * Direct mapped, {@value #SLOTS} slots. The kept inputs and the kept
 * results that are not their input count their sizes against a bound
 * ({@value #MAX_KEPT_OBJECTS} objects by default); an entry that would
 * pass it is not kept, which bounds the memory the cache holds alive,
 * including inputs that their pointers no longer hold.
 * <p>
 * An incremental cache (option {@code array-store-incremental-filter})
 * also follows the growth of a kept input: the solver passes it the
 * filter's result on the difference of each propagation from the source
 * ({@link #advance}), and the next new edge from the source gets the kept
 * result joined with those filtered differences instead of a filter of
 * the whole set. The joined result has the objects, the order and the
 * representation of the filter's result (see {@link #join}).
 * <p>
 * With {@link SharedFilterResults} (option {@code share-filtered-sets}) a
 * pointer without a kept result takes the one of another pointer that holds
 * the same shared set.
 */
final class FilteredSetCache {

    /**
     * The system property that turns on verify mode for the caches created
     * from then on: it recomputes the result of every hit. Another object,
     * a missing one or another representation is an error. Another order of
     * the same objects is counted ({@link #verifyLine()}): a result kept
     * since its input was a small set has the order of that set, also after
     * the input became large by objects that all fail, where the filter
     * would give the order of the index.
     */
    static final String VERIFY_PROPERTY = "spd.filtercache.verify";

    private static final int SLOTS = 1 << 14;

    static final long MAX_KEPT_OBJECTS = 1L << 24;

    private final boolean verify = Boolean.getBoolean(VERIFY_PROPERTY);

    private final long maxKeptObjects;

    /**
     * The factory of the joined results and the indexer that orders a
     * small one; null unless the cache is incremental.
     */
    private final @Nullable Supplier<PointsToSet> sets;

    private final @Nullable Indexer<CSObj> indexer;

    /**
     * The results for all pointers that hold one set, null without option
     * {@code share-filtered-sets}.
     */
    private final @Nullable SharedFilterResults shared;

    /**
     * Per slot the filtered differences that are not joined to the kept
     * result yet, in the order in which the source took them (null while
     * there are none); the array is null unless the cache is incremental.
     */
    private final List<CSObj> @Nullable [] pending;

    private final Pointer[] sources = new Pointer[SLOTS];

    private final TypeFilter[] filters = new TypeFilter[SLOTS];

    private final PointsToSet[] inputs = new PointsToSet[SLOTS];

    private final int[] inputSizes = new int[SLOTS];

    /**
     * The storage of each kept input when its result was computed, see
     * {@link #storageOf(PointsToSet)}.
     */
    private final Object[] storages = new Object[SLOTS];

    private final PointsToSet[] results = new PointsToSet[SLOTS];

    /**
     * Objects of the kept inputs and of the kept results that are not
     * their input.
     */
    private long keptObjects;

    /**
     * Whether an entry was kept since the last {@link #clear()}.
     */
    private boolean keptSinceClear;

    private long hits;

    private long misses;

    private long filteredObjects;

    /**
     * In verify mode the results compared and those in another order: of the
     * pointer itself, and of another pointer with the same set.
     */
    private long verifiedOwn;

    private long verifiedShared;

    private long otherOrderOwn;

    private long otherOrderShared;

    FilteredSetCache() {
        this(MAX_KEPT_OBJECTS);
    }

    /**
     * @param maxKeptObjects the bound on the objects of the kept inputs
     *                       and results
     */
    FilteredSetCache(long maxKeptObjects) {
        this(maxKeptObjects, (SharedFilterResults) null);
    }

    /**
     * @param maxKeptObjects the bound on the objects of the kept inputs
     *                       and results
     * @param shared         the results for all pointers that hold one set,
     *                       null for none
     */
    FilteredSetCache(long maxKeptObjects, @Nullable SharedFilterResults shared) {
        this.maxKeptObjects = maxKeptObjects;
        this.sets = null;
        this.indexer = null;
        this.pending = null;
        this.shared = shared;
    }

    /**
     * An incremental cache (see the class comment).
     *
     * @param maxKeptObjects the bound on the objects of the kept inputs,
     *                       results and filtered differences
     * @param sets           the factory of the solver's points-to sets,
     *                       the one the filters use
     * @param indexer        the indexer of the objects
     */
    FilteredSetCache(long maxKeptObjects, Supplier<PointsToSet> sets, Indexer<CSObj> indexer) {
        this(maxKeptObjects, sets, indexer, null);
    }

    /**
     * An incremental cache as above.
     *
     * @param shared the results for all pointers that hold one set, null for
     *               none
     */
    @SuppressWarnings("unchecked")
    FilteredSetCache(long maxKeptObjects, Supplier<PointsToSet> sets, Indexer<CSObj> indexer,
                     @Nullable SharedFilterResults shared) {
        this.maxKeptObjects = maxKeptObjects;
        this.sets = sets;
        this.indexer = indexer;
        this.pending = (List<CSObj>[]) new List<?>[SLOTS];
        this.shared = shared;
    }

    /**
     * @return the filter's result on {@code input}, the points-to set that
     * {@code source} holds now: the kept result if {@code source} held this
     * set at this size in this storage when it was computed, else a new one
     * @param edge the new edge, passed on to the filter
     */
    PointsToSet apply(Pointer source, TypeFilter filter, PointsToSet input,
                      PointerFlowEdge edge) {
        int slot = slot(source, filter);
        int size = input.size();
        @Nullable Object storage = storageOf(input);
        if (sources[slot] == source && filters[slot] == filter
                && inputs[slot] == input && inputSizes[slot] == size
                && storages[slot] == storage) {
            ++hits;
            PointsToSet kept = results[slot];
            if (pending != null && pending[slot] != null) {
                kept = joinPending(slot, input);
            }
            if (verify) {
                ++verifiedOwn;
                if (!isInOrder(filter, edge, input, kept)) {
                    ++otherOrderOwn;
                }
            }
            return kept;
        }
        ++misses;
        PointsToSet result = applyShared(filter, input, edge);
        keep(slot, source, filter, input, size, storage, result);
        return result;
    }

    /**
     * @return the filter's result on {@code input}: the one that another
     * pointer with this very set got, if it is kept, else a new one
     */
    private PointsToSet applyShared(TypeFilter filter, PointsToSet input, PointerFlowEdge edge) {
        PointsToSet kept = shared == null ? null : shared.get(filter, input);
        if (kept != null) {
            if (verify) {
                ++verifiedShared;
                if (!isInOrder(filter, edge, input, kept)) {
                    ++otherOrderShared;
                }
            }
            return kept;
        }
        filteredObjects += input.size();
        PointsToSet result = filter.apply(edge, input);
        if (shared != null) {
            shared.put(filter, input, result);
        }
        return result;
    }

    /**
     * Drops every kept result. The solver calls it when a caller may change
     * a points-to set in place other than by adding objects.
     */
    void clear() {
        if (shared != null) {
            shared.clear();
        }
        if (!keptSinceClear) {
            // nothing to drop: repeated calls (one per unshared pointer)
            // stay cheap
            return;
        }
        keptSinceClear = false;
        Arrays.fill(sources, null);
        Arrays.fill(filters, null);
        Arrays.fill(inputs, null);
        Arrays.fill(inputSizes, 0);
        Arrays.fill(storages, null);
        Arrays.fill(results, null);
        if (pending != null) {
            Arrays.fill(pending, null);
        }
        keptObjects = 0;
    }

    /**
     * Follows the growth of the points-to set of {@code source} by one
     * propagation, for an incremental cache (a plain cache ignores it): if
     * the entry of {@code source} and {@code filter} holds the set that
     * the source held before the propagation, it is moved on to the set
     * that the source holds now, with {@code filteredDiff} to be joined to
     * its result; else the entry is dropped.
     * <p>
     * The kept input had its kept size and the source held it or a set of
     * the same objects before the propagation if the source's set now has
     * that size plus the difference's: a pointer's set only grows (the one
     * in-place removal clears the cache), and the difference holds just
     * the objects that the propagation added.
     *
     * @param diff         the objects that the propagation added to the
     *                     source's set
     * @param filteredDiff the filter's result on {@code diff}
     * @param current      the points-to set that the source holds now
     */
    void advance(Pointer source, TypeFilter filter, PointsToSet diff,
                 PointsToSet filteredDiff, PointsToSet current) {
        List<CSObj>[] adds = pending;
        if (adds == null) {
            return;
        }
        int slot = slot(source, filter);
        if (sources[slot] != source || filters[slot] != filter) {
            return;
        }
        int size = current.size();
        @Nullable AbstractHybridSet<CSObj> hybrid = hybridOf(current);
        if (inputSizes[slot] + diff.size() != size || hybrid == null) {
            removeEntry(slot);
            return;
        }
        PointsToSet input = inputs[slot];
        PointsToSet result = results[slot];
        long before = keptSize(slot);
        if (result == input) {
            // every object passed, and the filter's result was its large
            // input itself: so it is again if every new object passes
            if (filteredDiff.size() != diff.size()
                    || !(hybrid.set instanceof GenericBitSet<CSObj>)
                    || size <= hybrid.getThreshold()) {
                removeEntry(slot);
                return;
            }
            if (keptObjects - before + size > maxKeptObjects) {
                removeEntry(slot);
                return;
            }
            keptObjects += size - before;
            moveInput(slot, current, size);
            results[slot] = current;
            return;
        }
        List<CSObj> added = adds[slot];
        int passed = filteredDiff.size();
        long after = size + (long) result.size() + (added == null ? 0 : added.size()) + passed;
        if (keptObjects - before + after > maxKeptObjects) {
            removeEntry(slot);
            return;
        }
        if (passed != 0) {
            if (added == null) {
                added = new ArrayList<>(passed);
                adds[slot] = added;
            }
            for (CSObj o : filteredDiff) {
                added.add(o);
            }
        }
        keptObjects += after - before;
        moveInput(slot, current, size);
    }

    private void moveInput(int slot, PointsToSet current, int size) {
        inputs[slot] = current;
        inputSizes[slot] = size;
        storages[slot] = storageOf(current);
    }

    /**
     * Joins the pending filtered differences of {@code slot} to its kept
     * result.
     *
     * @param input the set that the entry keeps, which the source holds
     * @return the joined result, kept from now on
     */
    private PointsToSet joinPending(int slot, PointsToSet input) {
        List<CSObj>[] adds = Objects.requireNonNull(pending);
        List<CSObj> added = Objects.requireNonNull(adds[slot]);
        PointsToSet kept = results[slot];
        long before = keptSize(slot);
        PointsToSet joined = join(kept, added, input);
        adds[slot] = null;
        results[slot] = joined;
        keptObjects += keptSize(slot) - before;
        return joined;
    }

    /**
     * @return the filter's result on {@code input}, built from its result
     * {@code kept} on the objects that {@code input} held before and the
     * passing objects {@code added} since, in the order that the source
     * took them: a set of the same objects in the same order and the same
     * representation as {@link TypeFilter#apply} gives. On a large input
     * (a bit set) the filter gives the input itself if every object passes
     * and more than the threshold do, else a large set if more than the
     * threshold pass, else a small set in the order of the input, the
     * index order. On any other input it adds the passing objects to a new
     * set in the order of the input, which is the order of {@code kept}
     * followed by {@code added}: a small set grows by appending, and a
     * set that turns large is a large input from then on.
     */
    private PointsToSet join(PointsToSet kept, List<CSObj> added, PointsToSet input) {
        Supplier<PointsToSet> factory = Objects.requireNonNull(sets);
        int total = kept.size() + added.size();
        @Nullable AbstractHybridSet<CSObj> hybrid = hybridOf(input);
        PointsToSet joined = factory.get();
        if (hybrid != null && hybrid.set instanceof GenericBitSet<CSObj>) {
            if (total > hybrid.getThreshold()) {
                if (total == input.size()) {
                    return input;
                }
                joined.addAll(kept);
                added.forEach(joined::addObject);
                return joined;
            }
            Indexer<CSObj> objects = Objects.requireNonNull(indexer);
            List<CSObj> ordered = new ArrayList<>(total);
            kept.forEach(ordered::add);
            ordered.addAll(added);
            ordered.sort(Comparator.comparingInt(objects::getIndex));
            ordered.forEach(joined::addObject);
            return joined;
        }
        kept.forEach(joined::addObject);
        added.forEach(joined::addObject);
        return joined;
    }

    /**
     * @return the hybrid set inside {@code pts}, or null if it holds none
     */
    private static @Nullable AbstractHybridSet<CSObj> hybridOf(PointsToSet pts) {
        if (pts instanceof DelegatePointsToSet delegate
                && delegate.set instanceof AbstractHybridSet<CSObj> hybrid) {
            return hybrid;
        }
        return null;
    }

    private void removeEntry(int slot) {
        keptObjects -= keptSize(slot);
        drop(slot);
    }

    private void keep(int slot, Pointer source, TypeFilter filter,
                      PointsToSet input, int size, @Nullable Object storage,
                      PointsToSet result) {
        keptObjects -= keptSize(slot);
        long added = size + (result == input ? 0 : (long) result.size());
        if (keptObjects + added > maxKeptObjects) {
            drop(slot);
            return;
        }
        keptObjects += added;
        keptSinceClear = true;
        if (pending != null) {
            // the differences of the entry this one replaces
            pending[slot] = null;
        }
        sources[slot] = source;
        filters[slot] = filter;
        inputs[slot] = input;
        inputSizes[slot] = size;
        storages[slot] = storage;
        results[slot] = result;
    }

    /**
     * @return the objects that the entry in {@code slot} counts against the
     * bound, 0 if the slot is empty
     */
    private long keptSize(int slot) {
        PointsToSet input = inputs[slot];
        if (input == null) {
            return 0;
        }
        PointsToSet result = results[slot];
        List<CSObj> added = pending == null ? null : pending[slot];
        return inputSizes[slot] + (result == input ? 0 : (long) result.size())
                + (added == null ? 0 : added.size());
    }

    private void drop(int slot) {
        if (pending != null) {
            pending[slot] = null;
        }
        sources[slot] = null;
        filters[slot] = null;
        inputs[slot] = null;
        inputSizes[slot] = 0;
        storages[slot] = null;
        results[slot] = null;
    }

    /**
     * @return the object that holds the elements of {@code pts}: the inner
     * set of a hybrid set (null while it is empty or a singleton, which
     * the size tells apart), which the hybrid set replaces when it changes
     * form; else {@code pts} itself
     */
    private static @Nullable Object storageOf(PointsToSet pts) {
        if (pts instanceof DelegatePointsToSet delegate
                && delegate.set instanceof AbstractHybridSet<CSObj> hybrid) {
            return hybrid.set;
        }
        return pts;
    }

    /**
     * @return the slot of {@code source} and {@code filter}; package-private
     * for tests
     */
    static int slot(Pointer source, TypeFilter filter) {
        int h = source.getIndex() * 0x9E3779B9 + System.identityHashCode(filter);
        return (h ^ (h >>> 16)) & (SLOTS - 1);
    }

    /**
     * @return the reuses of a kept result
     */
    long hits() {
        return hits;
    }

    /**
     * @return how often the pointer had no kept result; without
     * {@link SharedFilterResults} the results computed
     */
    long misses() {
        return misses;
    }

    /**
     * @return the counters of the filter runs, with what the shared results
     * saved
     */
    String runsLine() {
        long sharedHits = shared == null ? 0 : shared.hits();
        return "runs=" + (misses - sharedHits) + " objects=" + filteredObjects
                + " shared_hits=" + sharedHits
                + " shared_objects=" + (shared == null ? 0 : shared.savedObjects());
    }

    /**
     * @return the objects that the kept inputs and results count against
     * the bound
     */
    long keptObjects() {
        return keptObjects;
    }

    /**
     * @return what verify mode found, or the empty text without it
     */
    String verifyLine() {
        return verify ? "own=" + verifiedOwn + " own_other_order=" + otherOrderOwn
                + " shared=" + verifiedShared + " shared_other_order=" + otherOrderShared : "";
    }

    /**
     * Computes a kept result again.
     *
     * @return whether the objects have the same order
     * @throws AssertionError if the objects or the representation differ
     */
    private static boolean isInOrder(TypeFilter filter, PointerFlowEdge edge,
                                     PointsToSet input, PointsToSet kept) {
        PointsToSet expected = filter.apply(edge, input);
        List<CSObj> want = new ArrayList<>(expected.getObjects());
        List<CSObj> got = new ArrayList<>(kept.getObjects());
        boolean isInOrder = want.equals(got);
        if (!isInOrder && (want.size() != got.size() || !Set.copyOf(want).equals(Set.copyOf(got)))
                || expected.getClass() != kept.getClass()
                || TypeFilter.representation(expected) != TypeFilter.representation(kept)) {
            throw new AssertionError("kept type filter result differs on " + edge
                    + ": expected " + want + " (" + TypeFilter.representation(expected)
                    + "), got " + got + " (" + TypeFilter.representation(kept) + ")");
        }
        return isInOrder;
    }
}
