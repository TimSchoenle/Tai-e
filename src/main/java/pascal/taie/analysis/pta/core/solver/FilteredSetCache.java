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

import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.pts.PointsToSet;

import java.util.ArrayList;
import java.util.List;

/**
 * The result of a type filter on the whole points-to set of a pointer, kept
 * for the next new edge from the same pointer with the same filter: the
 * initial transfer of a new edge filters the source's whole set, and many
 * new edges start from one pointer (one array store variable and many
 * arrays, one reflective args relay and many callee parameters).
 * <p>
 * A kept result is reused only while the source still holds the same set
 * object at the same size. Points-to sets only grow, so the same object at
 * the same size holds the same objects in the same order, and the filter,
 * which depends only on its type and the objects, gives an equal result.
 * Consumers only read the results (the filter may return its input itself).
 * <p>
 * Direct mapped, {@value #SLOTS} slots; a result of more than
 * {@value #MAX_KEPT_OBJECTS} objects in total over the kept results that
 * are not their input is not kept, which bounds the memory the cache holds
 * alive.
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

    private final Pointer[] sources = new Pointer[SLOTS];

    private final TypeFilter[] filters = new TypeFilter[SLOTS];

    private final PointsToSet[] inputs = new PointsToSet[SLOTS];

    private final int[] inputSizes = new int[SLOTS];

    private final PointsToSet[] results = new PointsToSet[SLOTS];

    /**
     * Objects of the kept results that are not their input.
     */
    private long keptObjects;

    private long hits;

    private long misses;

    /**
     * @return the filter's result on {@code input}, the points-to set that
     * {@code source} holds now: the kept result if {@code source} held this
     * set at this size when it was computed, else a new one
     * @param edge the new edge, passed on to the filter
     */
    PointsToSet apply(Pointer source, TypeFilter filter, PointsToSet input,
                      PointerFlowEdge edge) {
        int slot = slot(source, filter);
        int size = input.size();
        if (sources[slot] == source && filters[slot] == filter
                && inputs[slot] == input && inputSizes[slot] == size) {
            ++hits;
            PointsToSet kept = results[slot];
            if (verify) {
                verify(filter, edge, input, kept);
            }
            return kept;
        }
        ++misses;
        PointsToSet result = filter.apply(edge, input);
        keep(slot, source, filter, input, size, result);
        return result;
    }

    private void keep(int slot, Pointer source, TypeFilter filter,
                      PointsToSet input, int size, PointsToSet result) {
        PointsToSet old = results[slot];
        if (old != null && old != inputs[slot]) {
            keptObjects -= old.size();
        }
        long added = result == input ? 0 : result.size();
        if (keptObjects + added > MAX_KEPT_OBJECTS) {
            sources[slot] = null;
            filters[slot] = null;
            inputs[slot] = null;
            results[slot] = null;
            return;
        }
        keptObjects += added;
        sources[slot] = source;
        filters[slot] = filter;
        inputs[slot] = input;
        inputSizes[slot] = size;
        results[slot] = result;
    }

    private static int slot(Pointer source, TypeFilter filter) {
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
