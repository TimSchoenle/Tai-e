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
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.JClass;

import java.util.Arrays;

/**
 * The target method references of the lambda invocations on one receiver
 * variable, indexed by their declaring class, so that a receiver type finds
 * the targets it may dispatch by walking its own supertypes instead of
 * trying every target. A receiver type can dispatch a target only if the
 * target's declaring class is the type's class or one of its supertypes
 * (see {@link pascal.taie.language.classes.ClassHierarchy#dispatch}).
 * <p>
 * Per target it keeps two ascending lists of slots of a
 * {@link ReceiverGroups} keyed by receiver type: the known slots, of the
 * variable's grouping of its whole points-to set, and the delta slots, of
 * the grouping of the new points-to set being handled (event). Each list
 * holds at least the slots whose type dispatches the target.
 * <p>
 * Compact layout (one receiver variable holds hundreds of targets): the
 * targets sit in one open-addressing table by reference; the targets of one
 * declaring class form a chain through {@link Target#nextInClass()} in the
 * order they were added, and a second open-addressing table keeps the first
 * and the last target of each chain. The slot lists are fields of the
 * target; targets of any variables with equal known slots may share the
 * array of them ({@link #shareKnown}).
 */
final class ReceiverTargets {

    private static final int INITIAL_CAPACITY = 4;

    /**
     * Length of a table of shared lists ({@link #shareKnown}), a power of
     * two: it bounds the lists that only the table keeps alive.
     */
    static final int SHARED_LISTS = 1 << 18;

    /**
     * Length of the longest list that is shared. A longer one would cost a
     * copy at each event that changes it, and the table would keep its
     * earlier versions alive.
     */
    static final int MAX_SHARED_LENGTH = 256;

    /**
     * Length of the first array of slot ranges ({@link #shareKnown}).
     */
    static final int MIN_RANGE_LENGTH = 1 << 10;

    /**
     * The longest array of slot ranges that the next one doubles.
     */
    private static final int MAX_RANGE_DOUBLED = 1 << 29;

    /**
     * Whether each list that becomes a slot range is compared with it; a
     * test sets it.
     */
    static boolean verifyRanges = Boolean.getBoolean("spd.slotrange.verify");

    /**
     * The targets by reference, linear probing, at most three quarters full.
     */
    private Target[] byRef = new Target[INITIAL_CAPACITY];

    private int targetCount;

    /**
     * The first target of each declaring class, linear probing by the class,
     * at most three quarters full.
     */
    private Target[] firstInClass = new Target[INITIAL_CAPACITY];

    /**
     * The last target of the chain whose first target is at the same index
     * of {@link #firstInClass}.
     */
    private Target[] lastInClass = new Target[INITIAL_CAPACITY];

    private int classCount;

    /**
     * @return the target of {@code ref}, or null if no invocation on the
     * variable has it yet.
     */
    @Nullable
    Target get(MethodRef ref) {
        return byRef[refSlot(byRef, ref)];
    }

    /**
     * Adds the target {@code ref}, absent so far, with no slots, at the end
     * of the chain of its declaring class.
     */
    Target add(MethodRef ref) {
        int slot = refSlot(byRef, ref);
        if (byRef[slot] != null) {
            throw new IllegalStateException("target added twice: " + ref);
        }
        Target target = new Target(ref);
        byRef[slot] = target;
        if (++targetCount > threshold(byRef.length)) {
            byRef = rehashRefs(byRef);
        }
        int classSlot = classSlot(firstInClass, ref.getDeclaringClass());
        if (firstInClass[classSlot] == null) {
            firstInClass[classSlot] = target;
            lastInClass[classSlot] = target;
            if (++classCount > threshold(firstInClass.length)) {
                rehashClasses();
            }
        } else {
            lastInClass[classSlot].nextInClass = target;
            lastInClass[classSlot] = target;
        }
        return target;
    }

    /**
     * @return the first target declared in {@code declaringClass}, the
     * others following through {@link Target#nextInClass()} in the order
     * they were added, or null if there is none.
     */
    @Nullable
    Target declaredIn(JClass declaringClass) {
        return firstInClass[classSlot(firstInClass, declaringClass)];
    }

    /**
     * Maps the known slots of every target from the variable's old grouping
     * {@code from} to its new grouping {@code to}, which holds the keys of
     * {@code from} and more, each possibly in another slot: a known slot
     * becomes the slot of its key in {@code to}. The lists are then
     * unordered until {@link #sortKnown}.
     *
     * @throws IllegalStateException if the key of a known slot is absent
     *                               from {@code to}: the target would lose
     *                               its receivers of that key
     */
    <K> void remapKnown(ReceiverGroups<K, ?> from, ReceiverGroups<K, ?> to) {
        for (Target target : byRef) {
            if (target != null) {
                target.remapKnown(from, to);
            }
        }
    }

    /**
     * Sorts the known slots of every target after {@link #remapKnown} and
     * the slots added since, dropping repeated slots.
     */
    void sortKnown() {
        for (Target target : byRef) {
            if (target != null) {
                target.sortKnown();
            }
        }
    }

    /**
     * Drops the delta slots of every target, at the end of the event that
     * read them, and lets the targets share the lists of known slots that
     * changed ({@link #shareKnown}).
     */
    void endEvent(int[][] sharedLists, int @Nullable [] @Nullable [] slotRange, int rangeAbove) {
        for (Target target : byRef) {
            if (target != null) {
                if (target.delta != null) {
                    target.delta = null;
                }
                target.shareKnown(sharedLists, slotRange, rangeAbove);
            }
        }
    }

    /**
     * Lets {@code target} hold its known slots in the array of an equal list
     * in {@code sharedLists}, the lists shared last by hash, or puts its own
     * list there for later ones. An array in the table is never written: a
     * target copies it before it changes.
     * <p>
     * With {@code slotRange}, a list of more than {@code rangeAbove} slots
     * that are 0, 1, 2 and so on is held as a prefix of the array in
     * {@code slotRange}, whose elements are their own indexes; it is never
     * written either.
     *
     * @param slotRange the one array of such lists, made here when it is
     *                  null or too short (the targets that hold the shorter
     *                  one keep it), or null to share no such list.
     *                  (An array, not a class of its own: a class loaded
     *                  from a jar draws an identity hash code.)
     */
    static void shareKnown(Target target, int[][] sharedLists,
                           int @Nullable [] @Nullable [] slotRange, int rangeAbove) {
        target.shareKnown(sharedLists, slotRange, rangeAbove);
    }

    /**
     * @return the array in {@code slotRange}, replaced by a longer one if it
     * has fewer than {@code count} elements.
     */
    private static int[] rangeOf(int @Nullable [][] slotRange, int count) {
        int[] range = slotRange[0];
        if (range == null || range.length < count) {
            int length = MIN_RANGE_LENGTH;
            while (length < count) {
                // at most Integer.MAX_VALUE slots: double without overflow
                length = length > MAX_RANGE_DOUBLED ? count : 2 * length;
            }
            range = new int[length];
            for (int i = 0; i < length; ++i) {
                range[i] = i;
            }
            slotRange[0] = range;
        }
        return range;
    }

    private static int threshold(int capacity) {
        return capacity - (capacity >>> 2);
    }

    private static int spread(int h) {
        return h ^ (h >>> 16);
    }

    /**
     * @return the slot of the target of {@code ref} in {@code table}, or the
     * empty slot where it belongs.
     */
    private static int refSlot(Target[] table, MethodRef ref) {
        int mask = table.length - 1;
        int slot = spread(ref.hashCode()) & mask;
        Target t;
        while ((t = table[slot]) != null && !t.ref.equals(ref)) {
            slot = (slot + 1) & mask;
        }
        return slot;
    }

    /**
     * @return the slot of the chain of {@code declaringClass} in
     * {@code firsts}, or the empty slot where it belongs.
     */
    private static int classSlot(Target[] firsts, JClass declaringClass) {
        int mask = firsts.length - 1;
        int slot = spread(declaringClass.hashCode()) & mask;
        Target t;
        while ((t = firsts[slot]) != null
                && !t.ref.getDeclaringClass().equals(declaringClass)) {
            slot = (slot + 1) & mask;
        }
        return slot;
    }

    private static Target[] rehashRefs(Target[] old) {
        Target[] table = new Target[2 * old.length];
        for (Target t : old) {
            if (t != null) {
                table[refSlot(table, t.ref)] = t;
            }
        }
        return table;
    }

    private void rehashClasses() {
        Target[] firsts = new Target[2 * firstInClass.length];
        Target[] lasts = new Target[firsts.length];
        for (int i = 0; i < firstInClass.length; ++i) {
            Target first = firstInClass[i];
            if (first != null) {
                int slot = classSlot(firsts, first.ref.getDeclaringClass());
                firsts[slot] = first;
                lasts[slot] = lastInClass[i];
            }
        }
        firstInClass = firsts;
        lastInClass = lasts;
    }

    /**
     * One target method reference of the variable and its slots: the known
     * slots and the delta slots of one event ({@link #delta}), each a list of
     * slots in a prefix of an array, ascending and distinct except for the
     * known slots between {@link ReceiverTargets#remapKnown} and
     * {@link ReceiverTargets#sortKnown}, which may then be unordered and
     * repeated.
     */
    static final class Target {

        private static final int[] EMPTY = {};

        private final MethodRef ref;

        /**
         * The next target of the same declaring class, in the order of
         * {@link ReceiverTargets#add}.
         */
        @Nullable
        private Target nextInClass;

        private int[] knownSlots = EMPTY;

        private int knownCount;

        /**
         * Whether other targets may have the array {@link #knownSlots}, which
         * is then not written, and exactly as long as the list unless it is
         * a slot range ({@link #knownInRange}).
         */
        private boolean knownShared;

        /**
         * Whether the shared array is a slot range: longer than the list
         * perhaps, with each element its own index.
         */
        private boolean knownInRange;

        /**
         * False between {@link ReceiverTargets#remapKnown} and
         * {@link ReceiverTargets#sortKnown}: known slots may then come in
         * any order.
         */
        private boolean knownOrdered = true;

        /**
         * The delta slots, or null if none were added since the last
         * {@link ReceiverTargets#endEvent}.
         */
        @Nullable
        private Delta delta;

        private Target(MethodRef ref) {
            this.ref = ref;
        }

        MethodRef ref() {
            return ref;
        }

        /**
         * @return the next target of the same declaring class, or null if
         * this is the last one.
         */
        @Nullable
        Target nextInClass() {
            return nextInClass;
        }

        int[] knownSlots() {
            return knownSlots;
        }

        int knownCount() {
            return knownCount;
        }

        /**
         * Appends {@code slot} to the known slots unless it is the last
         * one already.
         *
         * @throws IllegalStateException if {@code slot} is below the last
         *                               known slot while they are ordered
         */
        void addKnown(int slot) {
            if (!isLast(knownSlots, knownCount, slot)) {
                checkAbove(knownSlots, knownCount, knownOrdered, slot);
                if (knownInRange) {
                    if (slot == knownCount && slot < knownSlots.length) {
                        // the range holds the slot there already
                        ++knownCount;
                        return;
                    }
                    // the copy has no room, so that the next line grows it
                    knownSlots = Arrays.copyOf(knownSlots, knownCount);
                    knownInRange = false;
                }
                checkOwn();
                // a shared array has no room, so that this copies it
                knownSlots = withRoom(knownSlots, knownCount);
                knownShared = false;
                knownSlots[knownCount++] = slot;
            }
        }

        private void shareKnown(int[][] lists, int @Nullable [] @Nullable [] slotRange,
                                int rangeAbove) {
            if (knownShared) {
                return;
            }
            // ordered and distinct slots from 0 up end at their count minus
            // one only if none is left out
            if (slotRange != null && knownCount > rangeAbove && knownOrdered
                    && knownSlots[knownCount - 1] == knownCount - 1) {
                int[] range = rangeOf(slotRange, knownCount);
                if (verifyRanges && !Arrays.equals(knownSlots, 0, knownCount,
                        range, 0, knownCount)) {
                    throw new IllegalStateException("the known slots of " + ref
                            + " are no slot range");
                }
                knownSlots = range;
                knownShared = true;
                knownInRange = true;
                return;
            }
            if (knownCount > MAX_SHARED_LENGTH) {
                return;
            }
            int[] list = knownCount == knownSlots.length
                    ? knownSlots : Arrays.copyOf(knownSlots, knownCount);
            int hash = Arrays.hashCode(list) * 0x9E3779B9;
            int i = hash >>> (Integer.SIZE - Integer.numberOfTrailingZeros(lists.length));
            int[] equal = lists[i];
            if (equal != null && Arrays.equals(equal, list)) {
                list = equal;
            } else {
                lists[i] = list;
            }
            knownSlots = list;
            knownShared = true;
        }

        /**
         * Adds {@code slot} to the delta slots of {@code event}, dropping
         * those of an earlier event first.
         *
         * @throws IllegalStateException if {@code slot} is below the last
         *                               delta slot of {@code event}
         */
        void addDelta(long event, int slot) {
            Delta d = delta;
            if (d == null || d.event != event) {
                d = new Delta(event);
                delta = d;
            }
            if (!isLast(d.slots, d.count, slot)) {
                checkAbove(d.slots, d.count, true, slot);
                d.slots = withRoom(d.slots, d.count);
                d.slots[d.count++] = slot;
            }
        }

        int[] deltaSlots() {
            return delta == null ? EMPTY : delta.slots;
        }

        /**
         * @return the number of delta slots of {@code event}.
         */
        int deltaCount(long event) {
            return delta != null && delta.event == event ? delta.count : 0;
        }

        /**
         * The delta slots of one event, a prefix of {@link #slots}. They are
         * read in that event only, so they are kept apart from the target,
         * which holds no slot array of an event between the events.
         */
        private static final class Delta {

            private final long event;

            private int[] slots = EMPTY;

            private int count;

            private Delta(long event) {
                this.event = event;
            }
        }

        private static boolean isLast(int[] slots, int count, int slot) {
            return count > 0 && slots[count - 1] == slot;
        }

        private static void checkAbove(int[] slots, int count, boolean ordered, int slot) {
            if (ordered && count > 0 && slots[count - 1] > slot) {
                throw new IllegalStateException("slot " + slot + " after " + slots[count - 1]);
            }
        }

        /**
         * @return {@code slots}, or a copy grown as {@link java.util.ArrayList}
         * grows from capacity one, with room after its {@code count} slots.
         */
        private static int[] withRoom(int[] slots, int count) {
            return count < slots.length
                    ? slots
                    : Arrays.copyOf(slots, count + Math.max(1, count >> 1));
        }

        private <K> void remapKnown(ReceiverGroups<K, ?> from, ReceiverGroups<K, ?> to) {
            if (knownShared) {
                knownSlots = Arrays.copyOf(knownSlots, knownCount);
                knownShared = false;
                knownInRange = false;
            }
            checkOwn();
            for (int i = 0; i < knownCount; ++i) {
                K key = from.keyAt(knownSlots[i]);
                int slot = to.slotOf(key);
                if (slot < 0) {
                    throw new IllegalStateException("key " + key + " of a known slot of "
                            + ref + " missing from the new grouping");
                }
                knownSlots[i] = slot;
            }
            knownOrdered = false;
        }

        /**
         * In verify mode, refuses a write of {@link #knownSlots} while it is
         * a slot range, even of equal values.
         */
        private void checkOwn() {
            if (verifyRanges && knownInRange) {
                throw new IllegalStateException("write of the slot range that " + ref + " shares");
            }
        }

        private void sortKnown() {
            if (knownInRange) {
                // a target added since the remap: sorted, and not written
                return;
            }
            checkOwn();
            Arrays.sort(knownSlots, 0, knownCount);
            int distinct = 0;
            for (int i = 0; i < knownCount; ++i) {
                if (distinct == 0 || knownSlots[distinct - 1] != knownSlots[i]) {
                    knownSlots[distinct++] = knownSlots[i];
                }
            }
            knownCount = distinct;
            knownOrdered = true;
        }
    }
}
