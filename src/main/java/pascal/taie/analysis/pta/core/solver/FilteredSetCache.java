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
import pascal.taie.util.collection.AbstractHybridSet;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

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
 */
final class FilteredSetCache {

    /**
     * The system property that turns on verify mode for the caches created
     * from then on: it recomputes the result of every hit and compares
     * objects, order and representation.
     */
    static final String VERIFY_PROPERTY = "spd.filtercache.verify";

    private static final int SLOTS = 1 << 14;

    private static final long MAX_KEPT_OBJECTS = 1L << 24;

    private final boolean verify = Boolean.getBoolean(VERIFY_PROPERTY);

    private final long maxKeptObjects;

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

    FilteredSetCache() {
        this(MAX_KEPT_OBJECTS);
    }

    /**
     * @param maxKeptObjects the bound on the objects of the kept inputs
     *                       and results
     */
    FilteredSetCache(long maxKeptObjects) {
        this.maxKeptObjects = maxKeptObjects;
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
            if (verify) {
                verify(filter, edge, input, kept);
            }
            return kept;
        }
        ++misses;
        PointsToSet result = filter.apply(edge, input);
        keep(slot, source, filter, input, size, storage, result);
        return result;
    }

    /**
     * Drops every kept result. The solver calls it when a caller may change
     * a points-to set in place other than by adding objects.
     */
    void clear() {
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
        keptObjects = 0;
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
        return inputSizes[slot] + (result == input ? 0 : (long) result.size());
    }

    private void drop(int slot) {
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
     * @return the results computed
     */
    long misses() {
        return misses;
    }

    /**
     * @return the objects that the kept inputs and results count against
     * the bound
     */
    long keptObjects() {
        return keptObjects;
    }

    private static void verify(TypeFilter filter, PointerFlowEdge edge,
                               PointsToSet input, PointsToSet kept) {
        PointsToSet expected = filter.apply(edge, input);
        List<CSObj> want = new ArrayList<>(expected.getObjects());
        List<CSObj> got = new ArrayList<>(kept.getObjects());
        if (!want.equals(got) || expected.getClass() != kept.getClass()
                || TypeFilter.representation(expected) != TypeFilter.representation(kept)) {
            throw new AssertionError("kept type filter result differs on " + edge
                    + ": expected " + want + " (" + TypeFilter.representation(expected)
                    + "), got " + got + " (" + TypeFilter.representation(kept) + ")");
        }
    }
}
