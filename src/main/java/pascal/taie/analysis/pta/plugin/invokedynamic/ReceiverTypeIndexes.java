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
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/**
 * Indexes of receiver groupings, from the declaring class of a target to the
 * slots of the receiver types that may dispatch it, for the calls of one
 * drain of {@link LambdaAnalysis}: the drain asks for many new targets of
 * the same receiver variable, and each would otherwise visit every type.
 * <p>
 * A receiver type may dispatch a target, or be the type of a lambda object
 * whose functional method the target is, only if the target's declaring
 * class is the type's class or one of its superclasses or superinterfaces;
 * an array type only for a target of {@code java.lang.Object}, and any other
 * type never. So the slots of a declaring class are those of the class types
 * that have it as a supertype, ascending; they may be more than those the
 * hierarchy's subclass check accepts (below a phantom superinterface), never
 * fewer. Targets of {@code java.lang.Object} match every type and have no
 * slots here.
 * <p>
 * An index takes about as long to build as a few scans of its grouping, so a
 * grouping gets one after {@link #buildAfter} scans. Groupings only append
 * keys; an index of fewer keys than its grouping has, or from before a
 * class was built ({@link ClassBuilds}), is dropped and the grouping starts
 * over. A grouping with a type whose class is missing, or with a supertype
 * that is not in the class hierarchy (index -1, which a later addition to
 * the hierarchy may change), is scanned until then, and every grouping is
 * once a class was built while in the hierarchy.
 * <p>
 * Nothing here draws an identity hash code: a grouping holds its entry in a
 * field, and classes are found by {@link JClass#getIndex}. What a dispatch
 * that an index leaves out would have hashed:
 * <ul>
 *     <li>classes, in the subclass check. The hierarchy's subtype index
 *     hashes all classes of the hierarchy when it is computed. While it is
 *     not computed, as after a class was added, or is unusable, so that the
 *     check enumerates subclasses, every type is visited
 *     ({@link ClassHierarchy#hasUsableSubtypeIndex}). A class built before
 *     the index of the grouping starts the scans over;</li>
 *     <li>the method references the receiver class was dispatched for. The
 *     hierarchy keeps what each resolves to in a map, which hashes it at its
 *     first dispatch, and each answer, also a miss, in a map of the receiver
 *     class that compares up to 8 references and hashes all of them from
 *     the ninth on, also those that other dispatches put there. Their hash
 *     is that of strings, classes, class loaders (by class types),
 *     primitive types and {@code VoidType.VOID}. The type system hashes the
 *     default loader and the primitive types when it is made;
 *     {@code VoidType.VOID} and other loaders have no such place.</li>
 * </ul>
 * So the identity hash codes drawn, and the orders that follow them, are
 * those of a run without indexes if {@code VoidType.VOID} and the loaders
 * were hashed before the first dispatch left out. This is not checked.
 * <p>
 * When the indexes outgrow {@link #maxBytes}, all but the newest are
 * dropped and their groupings start over. The bound covers the indexes only,
 * not the entries of the groupings (32 bytes each and a place in the list),
 * also those that are only scanned. A single index
 * larger than the bound is kept. The peak, while an index is built, is the
 * bound (or the one larger index) and the new index. {@link #clear} takes the entry out of every
 * grouping, so that nothing is held after the drain.
 */
class ReceiverTypeIndexes {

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
    private static final long MAX_BYTES = 32L << 20;

    /**
     * The size of a {@link Slots}, in the layout the sizes here are for:
     * compact object headers, 16-byte alignment and compressed references.
     */
    private static final int SLOTS_BYTES = 32;

    private final ClassHierarchy hierarchy;

    private final JClass objectClass;

    private final int buildAfter;

    private final int minTypes;

    /**
     * The largest size of all indexes, unless one alone is larger.
     */
    private final long maxBytes;

    /**
     * The counters, or null if none are kept.
     */
    private final @Nullable LambdaCounters counters;

    /**
     * The entries of the groupings of this drain, in first-seen order;
     * replaced rather than cleared, which would keep a grown array.
     */
    private List<Entry> entries = new ArrayList<>();

    private long bytes;

    ReceiverTypeIndexes(ClassHierarchy hierarchy, JClass objectClass,
                        @Nullable LambdaCounters counters) {
        this(hierarchy, objectClass, BUILD_AFTER, MIN_TYPES, MAX_BYTES, counters);
    }

    ReceiverTypeIndexes(ClassHierarchy hierarchy, JClass objectClass, int buildAfter,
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
    @Nullable
    Slots slotsFor(ReceiverGroups<Type, ?> groups, JClass declaringClass) {
        if (groups.keyCount() < minTypes || declaringClass.equals(objectClass)
                || ClassBuilds.rebuiltInHierarchy() || !hierarchy.hasUsableSubtypeIndex()) {
            if (counters != null) {
                counters.drainScanNotIndexable();
            }
            return null;
        }
        Entry entry = groups.drainEntry;
        if (entry == null) {
            entry = new Entry(groups);
            groups.drainEntry = entry;
            entries.add(entry);
            if (counters != null) {
                counters.drainGrouping();
            }
        }
        if (counters != null) {
            ++entry.asks;
        }
        Slots slots = slotsOf(entry, declaringClass);
        if (counters != null) {
            counters.drainScan(slots != null);
            if (slots != null) {
                counters.drainSkipped(groups.keyCount() - slots.count());
            }
        }
        return slots;
    }

    private @Nullable Slots slotsOf(Entry entry, JClass declaringClass) {
        Index index = entry.index;
        if (index != null && !index.isCurrent(entry.groups)) {
            // before another is built, so that both are never held
            bytes -= index.bytes;
            entry.index = null;
            entry.scans = 0;
            index = null;
        }
        int builds = ClassBuilds.count();
        if (entry.index == null && entry.scanBuilds != builds) {
            entry.scans = 0;
            entry.scanBuilds = builds;
        }
        if (index == null) {
            if (entry.scans < buildAfter) {
                ++entry.scans;
                return null;
            }
            index = build(entry);
        }
        return index.slotsFor(declaringClass);
    }

    /**
     * Builds the index of {@code entry}, which has none.
     */
    private Index build(Entry entry) {
        Index index = new Index(entry.groups, objectClass);
        entry.index = index;
        bytes += index.bytes;
        if (counters != null) {
            counters.drainIndexBuilt(entry.built);
        }
        entry.built = true;
        if (bytes > maxBytes) {
            int dropped = 0;
            for (Entry other : entries) {
                if (other != entry && other.index != null) {
                    other.index = null;
                    other.scans = 0;
                    ++dropped;
                }
            }
            bytes = index.bytes;
            if (counters != null) {
                counters.drainIndexesDropped(dropped);
            }
        }
        return index;
    }

    /**
     * Ends the drain: drops the indexes and the scan counts.
     */
    void clear() {
        if (entries.isEmpty()) {
            return;
        }
        for (Entry entry : entries) {
            entry.groups.drainEntry = null;
            if (counters != null) {
                counters.drainGroupingScans(entry.asks);
            }
        }
        entries = new ArrayList<>();
        bytes = 0;
        if (counters != null) {
            counters.drainEnd();
        }
    }

    /**
     * @return the number of groupings asked for since the last
     * {@link #clear}. For tests.
     */
    int size() {
        return entries.size();
    }

    /**
     * @return the number of indexes held. For tests.
     */
    int indexCount() {
        int count = 0;
        for (Entry entry : entries) {
            if (entry.index != null) {
                ++count;
            }
        }
        return count;
    }

    /**
     * Slots of a grouping whose type has one class as a supertype,
     * ascending and distinct.
     */
    static final class Slots {

        private static final Slots NONE = new Slots(null);

        private final @Nullable JClass jclass;

        private int[] slots = new int[1];

        private int count;

        private Slots(@Nullable JClass jclass) {
            this.jclass = jclass;
        }

        /**
         * @return the slots, in the first {@link #count} elements.
         */
        int[] slots() {
            return slots;
        }

        int count() {
            return count;
        }

        /**
         * Adds {@code slot}, at least the last one, unless it is the last
         * one already.
         *
         * @return whether the slot was added
         */
        private boolean add(int slot) {
            if (count > 0 && slots[count - 1] == slot) {
                return false;
            }
            if (count == slots.length) {
                slots = Arrays.copyOf(slots, count + Math.max(1, count >> 1));
            }
            slots[count++] = slot;
            return true;
        }
    }

    /**
     * A grouping of the drain, its scans and its index.
     */
    static final class Entry {

        private final ReceiverGroups<Type, ?> groups;

        /**
         * The scans since the drain began, the index was dropped, for size
         * or as it was out of date, or a class was built.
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

        private @Nullable Index index;

        private Entry(ReceiverGroups<Type, ?> groups) {
            this.groups = groups;
        }
    }

    /**
     * The index of one grouping, shared by the indexes of a drain and by
     * {@link OwnCallTypeIndexes}.
     */
    static final class Index {

        private static final int INITIAL_CAPACITY = 16;

        /**
         * The number of types of the grouping when the index was built.
         */
        private final int typeCount;

        /**
         * {@link ClassBuilds#count} before the first class was read.
         */
        private final int classBuilds = ClassBuilds.count();

        /**
         * Per supertype of a class type of the grouping, but
         * {@code java.lang.Object}, its slots: linear probing by the class
         * index, at most half full.
         */
        private Slots[] table = new Slots[INITIAL_CAPACITY];

        private int classCount;

        /**
         * False if the grouping has a type whose class is missing or a
         * supertype without a class index (the table is then empty), or if
         * a class was built during the build of the index.
         */
        private boolean usable = true;

        /**
         * The size of the table, the slots and their arrays.
         */
        private final long bytes;

        Index(ReceiverGroups<Type, ?> groups, JClass objectClass) {
            typeCount = groups.keyCount();
            for (int slot = 0; slot < typeCount && usable; ++slot) {
                if (groups.keyAt(slot) instanceof ClassType classType) {
                    JClass jclass = classType.getJClass();
                    if (jclass == null) {
                        usable = false;
                    } else {
                        addSupertypes(jclass, slot, objectClass);
                    }
                }
            }
            usable &= classBuilds == ClassBuilds.count();
            if (!usable) {
                table = new Slots[0];
            }
            bytes = sizeOf(table);
        }

        /**
         * @return whether {@code groups}, the grouping of this index, has no
         * more types than when the index was built, and no class got its
         * supertypes since.
         */
        boolean isCurrent(ReceiverGroups<Type, ?> groups) {
            return typeCount == groups.keyCount() && classBuilds == ClassBuilds.count();
        }

        long bytes() {
            return bytes;
        }

        /**
         * @return the slots whose type may dispatch a target declared in
         * {@code declaringClass}, or null if every slot is to be visited.
         */
        @Nullable
        Slots slotsFor(JClass declaringClass) {
            if (!usable) {
                return null;
            }
            Slots slots = get(declaringClass);
            return slots != null ? slots : Slots.NONE;
        }

        private static long sizeOf(Slots[] table) {
            long size = arrayBytes(table.length);
            for (Slots s : table) {
                if (s != null) {
                    size += SLOTS_BYTES + arrayBytes(s.slots.length);
                }
            }
            return size;
        }

        /**
         * @return the size of an array of {@code length} ints or references.
         */
        private static long arrayBytes(int length) {
            return (12L + 4L * length + 15) & ~15L;
        }

        /**
         * @return the slots of {@code jclass}, or null if no type has it as
         * a supertype. The classes of the table had their index when added
         * and keep it, so a class without one is none of them.
         */
        private @Nullable Slots get(JClass jclass) {
            return table[position(table, jclass)];
        }

        /**
         * Adds {@code slot} to the slots of {@code jclass} and its
         * supertypes.
         */
        private void addSupertypes(@Nullable JClass jclass, int slot, JClass objectClass) {
            for (JClass c = jclass; c != null && !c.equals(objectClass); c = c.getSuperClass()) {
                if (c.getIndex() < 0) {
                    usable = false;
                    return;
                }
                if (!slotsOf(c).add(slot)) {
                    // reached before: so were the supertypes
                    return;
                }
                for (JClass iface : c.getInterfaces()) {
                    addSupertypes(iface, slot, objectClass);
                }
            }
        }

        private Slots slotsOf(JClass jclass) {
            int position = position(table, jclass);
            Slots slots = table[position];
            if (slots != null) {
                return slots;
            }
            slots = new Slots(jclass);
            table[position] = slots;
            if (2 * ++classCount > table.length) {
                Slots[] grown = new Slots[2 * table.length];
                for (Slots s : table) {
                    if (s != null && s.jclass != null) {
                        grown[position(grown, s.jclass)] = s;
                    }
                }
                table = grown;
            }
            return slots;
        }

        /**
         * @return the position of {@code jclass} in {@code table}, or the
         * free one where it belongs. Any index is valid: it is only where
         * the probing starts, and the class itself is compared.
         */
        private static int position(Slots[] table, JClass jclass) {
            int mask = table.length - 1;
            int position = jclass.getIndex() & mask;
            Slots s;
            while ((s = table[position]) != null && s.jclass != jclass) {
                position = (position + 1) & mask;
            }
            return position;
        }
    }
}
