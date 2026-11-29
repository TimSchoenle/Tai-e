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
import pascal.taie.language.classes.ClassBuilds;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.Type;

import java.util.ArrayList;
import java.util.List;

/**
 * Indexes of receiver groupings for the own calls of call sites, which
 * {@link LambdaAnalysis#onUnresolvedCall} handles one per receiver object
 * and outside of a drain: consecutive ones may ask for new targets of the
 * same receiver variable. The slots are those of {@link ReceiverTypeIndexes},
 * which serves the calls of a drain and is emptied at its end; these indexes
 * live over several own calls, for the {@link #MAX_GROUPINGS} groupings
 * asked for last.
 * <p>
 * An index is used only as long as its grouping has the types it was built
 * of and no class was built since
 * ({@link ReceiverTypeIndexes.Index#isCurrent}); otherwise the grouping starts
 * over. None is used once a class was built while in the hierarchy
 * ({@link ClassBuilds#rebuiltInHierarchy}), nor without a usable subtype
 * index ({@link ClassHierarchy#hasUsableSubtypeIndex}).
 * <p>
 * Between two calls of {@link #clear} no receiver variable may give up its
 * grouping; then the groupings held here are held by a receiver variable
 * as well. The indexes held take at most {@link #maxBytes}; one that is
 * larger is not kept, and groupings of as many types or more are scanned
 * from then on, also after {@link #clear}: a grouping only grows. While an
 * index is built, it comes on top of those held.
 * <p>
 * Nothing here draws an identity hash code; for the dispatches left out see
 * {@link ReceiverTypeIndexes}.
 */
class OwnCallTypeIndexes {

    /**
     * The largest number of groupings held.
     */
    static final int MAX_GROUPINGS = 4;

    /**
     * The number of scans a grouping gets before its index.
     */
    private static final int BUILD_AFTER = 3;

    /**
     * Groupings of fewer types are scanned.
     */
    private static final int MIN_TYPES = 16;

    /**
     * The default {@link #maxBytes}.
     */
    private static final long MAX_BYTES = 8L << 20;

    private final ClassHierarchy hierarchy;

    private final JClass objectClass;

    private final int buildAfter;

    private final int minTypes;

    /**
     * The largest size of the indexes held.
     */
    private final long maxBytes;

    /**
     * The counters, or null if none are kept.
     */
    private final @Nullable LambdaCounters counters;

    /**
     * The first {@link #size} are the entries, the one asked for last first.
     */
    private final Entry[] entries = new Entry[MAX_GROUPINGS];

    private int size;

    /**
     * The fewest types of a grouping whose index was larger than
     * {@link #maxBytes}.
     */
    private int tooManyTypes = Integer.MAX_VALUE;

    OwnCallTypeIndexes(ClassHierarchy hierarchy, JClass objectClass,
                       @Nullable LambdaCounters counters) {
        this(hierarchy, objectClass, BUILD_AFTER, MIN_TYPES, MAX_BYTES, counters);
    }

    OwnCallTypeIndexes(ClassHierarchy hierarchy, JClass objectClass, int buildAfter,
                       int minTypes, long maxBytes, @Nullable LambdaCounters counters) {
        this.hierarchy = hierarchy;
        this.objectClass = objectClass;
        this.buildAfter = buildAfter;
        this.minTypes = minTypes;
        this.maxBytes = maxBytes;
        this.counters = counters;
    }

    /**
     * @return the slots of {@code groups} whose type may dispatch a target
     * declared in {@code declaringClass}, or null if every slot is to be
     * visited.
     */
    ReceiverTypeIndexes.@Nullable Slots slotsFor(ReceiverGroups<Type, ?> groups,
                                                 JClass declaringClass) {
        if (groups.keyCount() < minTypes || declaringClass.equals(objectClass)
                || ClassBuilds.rebuiltInHierarchy() || !hierarchy.hasUsableSubtypeIndex()) {
            if (counters != null) {
                counters.ownScanNotIndexable();
            }
            return null;
        }
        if (groups.keyCount() >= tooManyTypes) {
            if (counters != null) {
                counters.ownScan();
            }
            return null;
        }
        Entry entry = entryOf(groups);
        if (counters != null) {
            ++entry.asks;
        }
        ReceiverTypeIndexes.Index index = indexOf(entry);
        ReceiverTypeIndexes.Slots slots = index == null ? null : index.slotsFor(declaringClass);
        if (counters != null) {
            if (slots == null) {
                counters.ownScan();
            } else {
                counters.ownIndexed(groups.keyCount() - slots.count());
            }
        }
        return slots;
    }

    /**
     * @return the entry of {@code groups}, now the first one; a new one
     * replaces the last if there is no room.
     */
    private Entry entryOf(ReceiverGroups<Type, ?> groups) {
        int at = 0;
        while (at < size && entries[at].groups != groups) {
            ++at;
        }
        Entry entry;
        if (at < size) {
            entry = entries[at];
        } else {
            entry = new Entry(groups);
            if (size == MAX_GROUPINGS) {
                --at;
                endOf(entries[at]);
            } else {
                ++size;
            }
            if (counters != null) {
                counters.ownGrouping();
            }
        }
        System.arraycopy(entries, 0, entries, 1, at);
        entries[0] = entry;
        return entry;
    }

    private ReceiverTypeIndexes.@Nullable Index indexOf(Entry entry) {
        ReceiverTypeIndexes.Index index = entry.index;
        if (index != null && index.isCurrent(entry.groups)) {
            return index;
        }
        if (index != null) {
            entry.index = null;
            entry.scans = 0;
        }
        int builds = ClassBuilds.count();
        if (entry.index == null && entry.scanBuilds != builds) {
            entry.scans = 0;
            entry.scanBuilds = builds;
        }
        if (entry.scans < buildAfter) {
            ++entry.scans;
            return null;
        }
        return build(entry);
    }

    /**
     * Builds the index of {@code entry}, the first one.
     */
    private ReceiverTypeIndexes.@Nullable Index build(Entry entry) {
        ReceiverTypeIndexes.Index index =
                new ReceiverTypeIndexes.Index(entry.groups, objectClass);
        if (counters != null) {
            counters.ownIndexBuilt(entry.built);
        }
        entry.built = true;
        if (index.bytes() > maxBytes) {
            tooManyTypes = entry.groups.keyCount();
            if (counters != null) {
                counters.ownIndexTooLarge();
            }
            return null;
        }
        entry.index = index;
        long bytes = index.bytes();
        // the first that no longer fit, those asked for longest ago, go
        for (int i = 1; i < size; ++i) {
            Entry other = entries[i];
            if (other.index == null) {
                continue;
            }
            bytes += other.index.bytes();
            if (bytes > maxBytes) {
                bytes -= other.index.bytes();
                other.index = null;
                other.scans = 0;
                if (counters != null) {
                    counters.ownIndexDropped();
                }
            }
        }
        return index;
    }

    /**
     * Counts the asks of {@code entry}, which is given up.
     */
    private void endOf(Entry entry) {
        if (counters != null) {
            counters.ownGroupingAsks(entry.asks);
        }
    }

    /**
     * Gives up every grouping and its index.
     */
    void clear() {
        for (int i = 0; i < size; ++i) {
            endOf(entries[i]);
            entries[i] = null;
        }
        size = 0;
    }

    /**
     * @return the groupings held, the one asked for last first. For tests.
     */
    List<ReceiverGroups<Type, ?>> groupings() {
        List<ReceiverGroups<Type, ?>> groupings = new ArrayList<>();
        for (Entry entry : entries) {
            if (entry != null) {
                groupings.add(entry.groups);
            }
        }
        return groupings;
    }

    /**
     * @return the size of the indexes held. For tests.
     */
    long bytes() {
        long bytes = 0;
        for (Entry entry : entries) {
            if (entry != null && entry.index != null) {
                bytes += entry.index.bytes();
            }
        }
        return bytes;
    }

    /**
     * A grouping, its scans and its index.
     */
    private static final class Entry {

        private final ReceiverGroups<Type, ?> groups;

        /**
         * The scans since the entry was made, the index dropped, for size
         * or as it was out of date, or a class built.
         */
        private int scans;

        /**
         * {@link ClassBuilds#count} at these scans.
         */
        private int scanBuilds;

        /**
         * The calls of {@link #slotsFor}; kept only with counters.
         */
        private int asks;

        private boolean built;

        private ReceiverTypeIndexes.@Nullable Index index;

        private Entry(ReceiverGroups<Type, ?> groups) {
            this.groups = groups;
        }
    }
}
