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
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.util.collection.Maps;

import java.util.Map;

/**
 * Where the merges that change nothing come from: the merges into pending
 * deltas by the origin of the add, and what could have proven them empty.
 * Kept only with the solver's counters; it changes nothing it counts.
 */
final class MergeOrigins {

    /** The largest added set whose objects are looked up one by one. */
    private static final int MAX_LOOKUPS = 64;

    private final String[] names;

    private final long[] merged;

    private final long[] unchanged;

    /** Unchanged merges of one object. */
    private final long[] single;

    /** Adds of a set whose objects the target's set holds already. */
    private final long[] held;

    /** Of {@link #held}, those that made the target pending. */
    private final long[] heldNew;

    /** Unchanged merges of sets over {@link #MAX_LOOKUPS} (not looked up). */
    private final long[] wide;

    /** The polled call-edge entries by class: all, and those linked already. */
    private final Map<String, long[]> polledEdges = Maps.newOrderedMap();

    /** Receiver adds of a batched call to the callee node of the add before. */
    private long repeatedThis;

    /** Getter loads offered, and those of the getter offered just before. */
    private long getterOffers;

    private long repeatedGetters;

    MergeOrigins(String[] names) {
        this.names = names;
        merged = new long[names.length];
        unchanged = new long[names.length];
        single = new long[names.length];
        held = new long[names.length];
        heldNew = new long[names.length];
        wide = new long[names.length];
    }

    /**
     * Counts one add after it was made.
     *
     * @param target the set of the pointer added to, null if it has none
     * @param merges the merges into pending deltas it made
     * @param empty  those that changed nothing
     */
    void record(int origin, @Nullable PointsToSet target, PointsToSet added,
                long merges, long empty) {
        int size = added.size();
        merged[origin] += merges;
        unchanged[origin] += empty;
        if (empty != 0) {
            if (size == 1) {
                ++single[origin];
            } else if (size > MAX_LOOKUPS) {
                ++wide[origin];
            }
        }
        if (target != null && size <= MAX_LOOKUPS && holds(target, added)) {
            ++held[origin];
            if (merges == 0) {
                ++heldNew[origin];
            }
        }
    }

    private static boolean holds(PointsToSet target, PointsToSet added) {
        for (CSObj obj : added) {
            if (!target.contains(obj)) {
                return false;
            }
        }
        return true;
    }

    void repeatedThis() {
        ++repeatedThis;
    }

    void getterOffer(boolean repeated) {
        ++getterOffers;
        if (repeated) {
            ++repeatedGetters;
        }
    }

    /**
     * Counts a polled call-edge entry; {@code known} if it added no edge.
     */
    void polled(Object entry, boolean known) {
        long[] counts = polledEdges.computeIfAbsent(entry.getClass().getSimpleName(),
                k -> new long[2]);
        ++counts[0];
        if (known) {
            ++counts[1];
        }
    }

    /**
     * @return the counters in one line
     */
    String line() {
        StringBuilder line = new StringBuilder("merge origins");
        for (int i = 0; i < names.length; ++i) {
            line.append("; ").append(names[i])
                    .append(" merged=").append(merged[i])
                    .append(" unchanged=").append(unchanged[i])
                    .append(" unchanged_single=").append(single[i])
                    .append(" unchanged_wide=").append(wide[i])
                    .append(" held=").append(held[i])
                    .append(" held_new_entry=").append(heldNew[i]);
        }
        line.append("; repeated_this=").append(repeatedThis)
                .append(" getter_offers=").append(getterOffers)
                .append(" repeated_getters=").append(repeatedGetters);
        polledEdges.forEach((name, counts) -> line.append("; polled ").append(name)
                .append('=').append(counts[0]).append(" known=").append(counts[1]));
        return line.toString();
    }
}
