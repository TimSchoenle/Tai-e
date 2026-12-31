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
import pascal.taie.analysis.pta.pts.DelegatePointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSet;

import java.lang.ref.Reference;
import java.lang.ref.ReferenceQueue;
import java.lang.ref.WeakReference;

/**
 * The results of type filters on whole shared points-to sets, for every
 * pointer that holds the set (option {@code share-filtered-sets}). Equal sets
 * of different pointers are one object with option
 * {@code share-points-to-sets}, so what the filter gives for one of these
 * pointers it gives for all of them. {@link FilteredSetCache} asks here when it
 * has no result of the pointer itself.
 * <p>
 * <b>An answer is never old.</b> An entry answers only for the same set object
 * at the same size. While a set is shared nothing changes it; the
 * interner takes a set back to change it for its only holder, and then only adds
 * objects, so the set has another size when it is shared again. The one
 * removal of objects, from a set the solver unshares for its caller, drops all
 * entries ({@link #clear()}). Only large sets are kept, which iterate in the
 * order of the index, so equal objects have one order.
 * <p>
 * <b>Memory.</b> An entry holds its input weakly and gives up its result once
 * the input is gone, so it keeps no set alive that no pointer holds. There are
 * {@value #SLOTS} slots, and the results count their sizes against a bound.
 * <p>
 * The slot follows from the hash that the interner keeps for the set. No
 * identity hash of a set is drawn, which could change the order of
 * collections keyed by identity; the filter's is drawn by
 * {@link FilteredSetCache#apply} in any case.
 */
final class SharedFilterResults {

    private static final int SLOTS = 1 << 15;

    static final long MAX_KEPT_OBJECTS = 1L << 22;

    /**
     * The result of {@link #filter} on the set referred to.
     */
    private static final class Entry extends WeakReference<PointsToSet> {

        private final TypeFilter filter;

        private final int size;

        /**
         * The result, null if it is the input itself.
         */
        private final @Nullable PointsToSet result;

        private final int slot;

        private Entry(PointsToSet input, TypeFilter filter, @Nullable PointsToSet result,
                      int slot, ReferenceQueue<PointsToSet> gone) {
            super(input, gone);
            this.filter = filter;
            this.size = input.size();
            this.result = result;
            this.slot = slot;
        }

        private int resultSize() {
            return result == null ? 0 : result.size();
        }
    }

    private final long maxKeptObjects;

    private final Entry[] entries;

    private final ReferenceQueue<PointsToSet> gone = new ReferenceQueue<>();

    private long keptObjects;

    /**
     * Whether an entry was kept since the last {@link #clear()}.
     */
    private boolean keptSinceClear;

    private long hits;

    private long savedObjects;

    SharedFilterResults() {
        this(MAX_KEPT_OBJECTS, SLOTS);
    }

    /**
     * @param maxKeptObjects the bound on the objects of the kept results
     * @param slots          the number of slots, a power of two
     */
    SharedFilterResults(long maxKeptObjects, int slots) {
        this.maxKeptObjects = maxKeptObjects;
        this.entries = new Entry[slots];
    }

    /**
     * @return the kept result of {@code filter} on {@code input}, or null
     */
    @Nullable PointsToSet get(TypeFilter filter, PointsToSet input) {
        dropGone();
        if (!isKeepable(input)) {
            return null;
        }
        Entry entry = entries[slot((DelegatePointsToSet) input, filter)];
        if (entry == null || entry.filter != filter || !entry.refersTo(input)
                || entry.size != input.size()) {
            return null;
        }
        ++hits;
        savedObjects += entry.size;
        return entry.result == null ? input : entry.result;
    }

    /**
     * Keeps {@code result}, what {@code filter} gave for {@code input} as it
     * is now.
     */
    void put(TypeFilter filter, PointsToSet input, PointsToSet result) {
        if (!isKeepable(input)) {
            return;
        }
        int slot = slot((DelegatePointsToSet) input, filter);
        drop(slot);
        Entry entry = new Entry(input, filter, result == input ? null : result, slot, gone);
        if (keptObjects + entry.resultSize() <= maxKeptObjects) {
            keptObjects += entry.resultSize();
            entries[slot] = entry;
            keptSinceClear = true;
        }
    }

    /**
     * Drops every result.
     */
    void clear() {
        if (!keptSinceClear) {
            // repeated calls (one per unshared pointer) stay cheap
            return;
        }
        keptSinceClear = false;
        for (int slot = 0; slot < entries.length; ++slot) {
            drop(slot);
        }
    }

    private void dropGone() {
        for (Reference<?> one = gone.poll(); one != null; one = gone.poll()) {
            Entry entry = (Entry) one;
            if (entries[entry.slot] == entry) {
                drop(entry.slot);
            }
        }
    }

    private void drop(int slot) {
        Entry entry = entries[slot];
        if (entry != null) {
            keptObjects -= entry.resultSize();
            entries[slot] = null;
        }
    }

    private static boolean isKeepable(PointsToSet input) {
        return input.isShared() && TypeFilter.representation(input) == TypeFilter.LARGE;
    }

    private int slot(DelegatePointsToSet input, TypeFilter filter) {
        int h = input.sharedHash() * 0x9E3779B9 + System.identityHashCode(filter);
        return (h ^ (h >>> 16)) & (entries.length - 1);
    }

    /**
     * @return how often a kept result was given
     */
    long hits() {
        return hits;
    }

    /**
     * @return the objects of the inputs of all {@link #hits()}, which no
     * filter had to look at
     */
    long savedObjects() {
        return savedObjects;
    }

    /**
     * @return the objects that the kept results count against the bound
     */
    long keptObjects() {
        return keptObjects;
    }
}
