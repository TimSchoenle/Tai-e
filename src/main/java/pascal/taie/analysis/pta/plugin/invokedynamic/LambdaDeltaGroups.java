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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.language.type.Type;

import java.util.Arrays;
import java.util.function.Function;

/**
 * The grouping by type of the last large new points-to set of a lambda
 * receiver variable, given again for an equal one: many variables receive
 * the same set one after another. A large set iterates its objects in index
 * order, so equal ones have equal groupings, types and objects in equal
 * order; a small set keeps the order of its additions and is always grouped.
 * The grouping is only read by its users.
 * <p>
 * Holds one grouping and the packed words of its set, a copy, as the set
 * itself may change after the event. They outlive the event (the sets to
 * compare come from several events); {@link #clear} drops them.
 */
final class LambdaDeltaGroups {

    /**
     * The fewest objects of a set that is worth a comparison, and the most
     * of one whose grouping is kept.
     */
    static final int MIN_OBJECTS = 64;

    static final int MAX_OBJECTS = 1 << 18;

    /**
     * The most packed words kept: 2 MB for the words. The kept grouping
     * comes on top, with a reference per object and key and the array
     * headers of its lists: for {@link #MAX_OBJECTS} objects 1 MB packed, and
     * more in lists, which grow with the number of types.
     */
    static final int MAX_WORDS = 1 << 18;

    private final PointsToSetFactory factory;

    private final Function<PointsToSet, ReceiverGroups<Type, CSObj>> grouper;

    /**
     * The packed words of the set that {@link #groups} groups, or null.
     */
    private long @Nullable [] words;

    private int objects;

    private @Nullable ReceiverGroups<Type, CSObj> groups;

    private final @Nullable LambdaCounters counters;

    /**
     * For the counters only: the number of objects (0 for none) and the hash
     * of the words of the last set kept and of the one kept before it.
     */
    private int lastObjects;

    private int lastHash;

    private int beforeLastObjects;

    private int beforeLastHash;

    /**
     * @param factory  the factory of the sets
     * @param grouper  makes the grouping of a set, in its iteration order
     * @param counters counts the sets that are not found, or null
     */
    LambdaDeltaGroups(PointsToSetFactory factory,
                      Function<PointsToSet, ReceiverGroups<Type, CSObj>> grouper,
                      @Nullable LambdaCounters counters) {
        this.factory = factory;
        this.grouper = grouper;
        this.counters = counters;
    }

    /**
     * @return the kept grouping if it is that of {@code pts}, else null
     */
    @Nullable
    ReceiverGroups<Type, CSObj> find(PointsToSet pts) {
        // as many objects as the kept set, all of them in it: the same set
        return words != null && factory.isLarge(pts) && pts.size() == objects
                && factory.packedLargeContainsAll(words, pts) ? groups : null;
    }

    /**
     * @return the new grouping of {@code pts}, kept if the set is large and
     * within the bounds
     */
    ReceiverGroups<Type, CSObj> group(PointsToSet pts) {
        if (!factory.isLarge(pts)) {
            return grouper.apply(pts);
        }
        int oldObjects = objects;
        drop();
        ReceiverGroups<Type, CSObj> made = grouper.apply(pts);
        int size = pts.size();
        if (size <= MAX_OBJECTS && factory.packedLargeLength(pts) <= MAX_WORDS) {
            long[] packed = factory.toPackedLarge(pts);
            words = packed;
            objects = size;
            groups = made;
            if (counters != null && packed != null) {
                int hash = Arrays.hashCode(packed);
                counters.deltaMiss(size == oldObjects,
                        size == beforeLastObjects && hash == beforeLastHash, packed.length);
                beforeLastObjects = lastObjects;
                beforeLastHash = lastHash;
                lastObjects = size;
                lastHash = hash;
            }
        } else if (counters != null) {
            counters.deltaRefused();
        }
        return made;
    }

    /**
     * Drops the kept grouping, and what the counters know of the last sets.
     */
    void clear() {
        drop();
        lastObjects = 0;
        beforeLastObjects = 0;
    }

    private void drop() {
        words = null;
        objects = 0;
        groups = null;
    }

    /**
     * @return whether a grouping is kept
     */
    boolean isKeeping() {
        return words != null;
    }
}
