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

package pascal.taie.analysis.pta.core.cs.element;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.TypeFilter;

import java.util.Arrays;

/**
 * The layout of the out-edge array of an {@link AbstractPointer}. An entry
 * is a {@link PointerFlowEdge} (an edge stored as an object), or a target
 * {@link Pointer} and a tag for the kind and the only transfer of the edge
 * (a {@link FlowKind}, or a {@link TypeFilter.EdgeTag}).
 * The entries in use come first; an unused entry is null. The class of
 * slot 0 tells the form of the array:
 * <ul>
 *     <li>paired (null, a target or an edge object in slot 0): two slots
 *     per entry, the target or edge object and the tag (null for an edge
 *     object). The array grows by half up to {@link #MAX_PAIRED} entries,
 *     by an eighth above.
 *     <li>split (a tag or a {@link TagColumn} in slot 0): entry {@code i}
 *     is slot {@code i + 1}. A tag in slot 0 is the one of every target
 *     in the array ({@link #NO_TAG} if there was none yet); a
 *     {@link TagColumn} holds a code per entry. An array that grows beyond
 *     {@link #MAX_PAIRED} entries becomes split and then grows by an eighth.
 *     One that gets more than {@link TagColumn#MAX_TAGS} tags becomes paired
 *     again.
 * </ul>
 * Tags are only compared by identity: a hash code of an EdgeTag would draw
 * identity hash codes. The order of the entries is the order of their
 * additions in every form.
 */
final class OutEdgeArray {

    /**
     * Largest capacity, in entries, at which an array does not become split.
     */
    static final int MAX_PAIRED = 255;

    /**
     * Slot 0 of a split array that never had a target; no target has it.
     */
    private static final Object NO_TAG = new Object();

    /**
     * Slots per entry of a paired array.
     */
    static final int PAIR = 2;

    /**
     * Split arrays fill whole 16-byte units (the object alignment of heaps
     * above 32 GB): the 16-byte array header, then four references a unit.
     */
    private static final int UNIT_SLOTS = 4;

    private OutEdgeArray() {
    }

    /**
     * The tags of the targets of a split array with at least two tags. With
     * the option {@code tag-code-bits} a column of at most
     * {@link #MAX_PACKED_TAGS} tags has codes of two bits; one more tag
     * makes them bytes for good.
     */
    static class TagColumn {

        /**
         * Largest number of tags of a column.
         */
        static final int MAX_TAGS = 0xFF;

        private static final int INITIAL_TAGS = 4;

        /**
         * Largest number of tags of a column with codes of two bits.
         */
        private static final int MAX_PACKED_TAGS = 3;

        /**
         * The length of {@link #tags} that tells codes of two bits from
         * bytes, whose tags have a power of two as length: the column has no
         * room for a field that does. The last element is never used.
         */
        private static final int PACKED_LENGTH = 5;

        /**
         * Per entry of the array: the position of its tag in {@link #tags}
         * (an unsigned byte, or two bits of one, the first entry in the low
         * ones), or 0 if the entry is an edge object or unused.
         */
        private byte[] codes;

        /**
         * The tags in order of addition from position 1 on, then nulls;
         * position 0 stands for no tag.
         */
        private Object[] tags;

        TagColumn(int capacity, Object firstTag, boolean packed) {
            codes = new byte[packed ? packedLength(capacity) : capacity];
            tags = new Object[packed ? PACKED_LENGTH : INITIAL_TAGS];
            tags[1] = firstTag;
        }

        TagColumn(TagColumn column, int capacity) {
            codes = Arrays.copyOf(column.codes,
                    column.isPacked() ? packedLength(capacity) : capacity);
            tags = column.tags.clone();
        }

        private static TagColumn of(int capacity, Object firstTag) {
            return MapBasedCSManager.hasTagCodeBits() && MapBasedCSManager.verifyTagCodes
                    ? VerifiedTagColumn.of(capacity, firstTag)
                    : new TagColumn(capacity, firstTag, MapBasedCSManager.hasTagCodeBits());
        }

        private static int packedLength(int capacity) {
            return (capacity + 3) >> 2;
        }

        private boolean isPacked() {
            return tags.length == PACKED_LENGTH;
        }

        /**
         * @return a copy for an array with room for more entries. The column
         * of the smaller array stays as it is: a reader may still walk that
         * array.
         */
        TagColumn copy(int capacity) {
            return new TagColumn(this, capacity);
        }

        Object tag(int entry) {
            Object[] known = tags;
            return known[known.length == PACKED_LENGTH
                    ? codes[entry >> 2] >> ((entry & 3) << 1) & 3 : codes[entry] & 0xFF];
        }

        int code(int entry) {
            return isPacked()
                    ? codes[entry >> 2] >> ((entry & 3) << 1) & 3 : codes[entry] & 0xFF;
        }

        void setCode(int entry, int code) {
            if (isPacked()) {
                int shift = (entry & 3) << 1;
                codes[entry >> 2] = (byte) (codes[entry >> 2] & ~(3 << shift) | code << shift);
            } else {
                codes[entry] = (byte) code;
            }
        }

        /**
         * @return the number of bytes of the codes.
         */
        int byteLength() {
            return codes.length;
        }

        /**
         * Makes the codes bytes. A reader that walks the array sees the
         * same tags: it reads the codes and the tags anew for each entry.
         */
        private void unpack(int capacity) {
            byte[] bytes = new byte[capacity];
            for (int entry = 0; entry < capacity; entry++) {
                bytes[entry] = (byte) (codes[entry >> 2] >> ((entry & 3) << 1) & 3);
            }
            codes = bytes;
            tags = Arrays.copyOf(tags, 2 * INITIAL_TAGS);
        }

        /**
         * @param entry    the entry the tag is for, the first unused one
         * @param capacity the number of entries the array has room for
         * @return the position of the tag, added if absent, or 0 if it is
         * absent and there are {@link #MAX_TAGS} tags.
         */
        int codeOf(Object tag, int entry, int capacity) {
            if (entry > 0) {
                // runs of edges of one tag are common; tags[0] is null
                int last = code(entry - 1);
                if (tags[last] == tag) {
                    return last;
                }
            }
            int code = 1;
            for (; code < tags.length && tags[code] != null; code++) {
                if (tags[code] == tag) {
                    return code;
                }
            }
            if (code > MAX_TAGS) {
                return 0;
            }
            if (code > MAX_PACKED_TAGS && isPacked()) {
                unpack(capacity);
            } else if (code == tags.length) {
                tags = Arrays.copyOf(tags, code * 2);
            }
            tags[code] = tag;
            return code;
        }
    }

    static boolean isSplit(Object[] slots) {
        if (slots.length <= MAX_PAIRED / 2) {
            // an array becomes split with more than 2/3 * 255 entries: spare
            // small pointers the load of the first target's class
            return false;
        }
        Object head = slots[0];
        return head instanceof FlowKind
                || head instanceof TypeFilter.EdgeTag
                || head instanceof TagColumn
                || head == NO_TAG;
    }

    /**
     * @return the number of entries the array has room for.
     */
    static int capacity(Object[] slots) {
        return capacity(slots, isSplit(slots));
    }

    private static int capacity(Object[] slots, boolean split) {
        return split ? slots.length - 1 : slots.length / PAIR;
    }

    /**
     * @return the slot of the target or edge object of the entry.
     */
    static int slot(boolean split, int entry) {
        return split ? entry + 1 : entry * PAIR;
    }

    /**
     * @return the number of entries in use, found by a binary search for
     * the first unused entry.
     */
    static int used(Object[] slots) {
        boolean split = isSplit(slots);
        int low = 0; // entries below low are in use
        int high = capacity(slots, split); // entries from high on are unused
        while (low < high) {
            int mid = (low + high) >>> 1;
            if (slots[slot(split, mid)] != null) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        return low;
    }

    /**
     * @return the target or edge object of the entry, which is in use.
     */
    static Object get(Object[] slots, int entry) {
        return slots[slot(isSplit(slots), entry)];
    }

    /**
     * @return the tag of the entry, which holds a target.
     */
    static Object tag(Object[] slots, boolean split, int entry) {
        if (!split) {
            return slots[entry * PAIR + 1];
        }
        Object head = slots[0];
        return head instanceof TagColumn column ? column.tag(entry) : head;
    }

    /**
     * Writes the entry after the {@code used} entries in use.
     *
     * @param slots the array, or null before the first entry
     * @param first the target or edge object
     * @param tag   the tag of a target, null for an edge object
     * @return the array that holds the entries: {@code slots}, or a new one
     * if it was full or cannot hold one more tag.
     */
    static Object[] append(Object @Nullable [] slots, int used, Object first,
                           @Nullable Object tag) {
        if (slots == null) {
            return new Object[]{first, tag};
        }
        Object[] target = slots;
        boolean split = isSplit(slots);
        if (used == capacity(slots, split)) {
            target = grow(slots, used, split);
            split = isSplit(target);
        }
        if (split) {
            if (tag == null || putTag(target, used, tag)) {
                target[used + 1] = first;
                return target;
            }
            target = pair(target, used);
        }
        target[used * PAIR] = first;
        target[used * PAIR + 1] = tag;
        return target;
    }

    /**
     * @return a copy with room for more entries of the full array.
     */
    private static Object[] grow(Object[] slots, int used, boolean split) {
        if (split) {
            Object[] grown = Arrays.copyOf(slots, splitLength(used));
            if (grown[0] instanceof TagColumn column) {
                grown[0] = column.copy(grown.length - 1);
            }
            return grown;
        }
        int capacity = used + Math.max(1, used >> 1);
        if (capacity <= MAX_PAIRED) {
            return Arrays.copyOf(slots, capacity * PAIR);
        } else if (used > MAX_PAIRED) {
            // it had too many tags for a column
            return Arrays.copyOf(slots, (splitLength(used) - 1) * PAIR);
        }
        return split(slots, used);
    }

    /**
     * @return the length of a split array with room for an eighth more than
     * the {@code used} entries, at least one more.
     */
    private static int splitLength(int used) {
        int length = 1 + used + Math.max(1, used >> 3);
        return (length + UNIT_SLOTS - 1) / UNIT_SLOTS * UNIT_SLOTS;
    }

    /**
     * @return a split array of the entries in use of the paired array. It
     * has at most {@link #MAX_PAIRED} entries, so that their tags fit.
     */
    private static Object[] split(Object[] slots, int used) {
        Object[] split = new Object[splitLength(used)];
        split[0] = NO_TAG;
        for (int entry = 0; entry < used; entry++) {
            Object tag = slots[entry * PAIR + 1];
            if (tag != null) {
                putTag(split, entry, tag);
            }
            split[entry + 1] = slots[entry * PAIR];
        }
        return split;
    }

    /**
     * Sets the tag of the entry after the ones in use of a split array.
     *
     * @return false if the array cannot hold one more tag.
     */
    private static boolean putTag(Object[] slots, int entry, Object tag) {
        Object head = slots[0];
        if (head == tag) {
            return true;
        } else if (head == NO_TAG) {
            slots[0] = tag;
            return true;
        }
        TagColumn column;
        if (head instanceof TagColumn existing) {
            column = existing;
        } else {
            column = TagColumn.of(slots.length - 1, head);
            for (int i = 0; i < entry; i++) {
                if (!(slots[i + 1] instanceof PointerFlowEdge)) {
                    column.setCode(i, 1);
                }
            }
            slots[0] = column;
        }
        int code = column.codeOf(tag, entry, slots.length - 1);
        column.setCode(entry, code);
        return code != 0;
    }

    /**
     * @return a paired array of the entries in use of the split array, with
     * room for more.
     */
    private static Object[] pair(Object[] slots, int used) {
        Object[] paired = new Object[(splitLength(used) - 1) * PAIR];
        for (int entry = 0; entry < used; entry++) {
            Object first = slots[entry + 1];
            paired[entry * PAIR] = first;
            if (!(first instanceof PointerFlowEdge)) {
                paired[entry * PAIR + 1] = tag(slots, true, entry);
            }
        }
        return paired;
    }

    /**
     * Replaces the target of the entry by the edge object.
     */
    static void setEdge(Object[] slots, int entry, PointerFlowEdge edge) {
        if (!isSplit(slots)) {
            slots[entry * PAIR + 1] = null;
            slots[entry * PAIR] = edge;
            return;
        }
        slots[entry + 1] = edge;
        if (slots[0] instanceof TagColumn column) {
            column.setCode(entry, 0);
        }
    }

    /**
     * Replaces the tag of the entry, which holds a target, in a paired array.
     *
     * @return false if the array is split and so is unchanged.
     */
    static boolean setPairedTag(Object[] slots, int entry, Object tag) {
        if (isSplit(slots)) {
            return false;
        }
        slots[entry * PAIR + 1] = tag;
        return true;
    }

    /**
     * Exchanges two entries that hold edge objects (which have no tags).
     */
    static void swapEdges(Object[] slots, int entry, int other) {
        boolean split = isSplit(slots);
        Object first = slots[slot(split, entry)];
        slots[slot(split, entry)] = slots[slot(split, other)];
        slots[slot(split, other)] = first;
    }

    /**
     * Moves the entries in use that are not removed to the front, in order,
     * and clears the others.
     */
    static void remove(Object[] slots, boolean[] removed) {
        boolean split = isSplit(slots);
        TagColumn column = slots[0] instanceof TagColumn found ? found : null;
        int used = removed.length;
        int kept = 0;
        for (int entry = 0; entry < used; entry++) {
            if (!removed[entry]) {
                slots[slot(split, kept)] = slots[slot(split, entry)];
                if (!split) {
                    slots[kept * PAIR + 1] = slots[entry * PAIR + 1];
                } else if (column != null) {
                    column.setCode(kept, column.code(entry));
                }
                kept++;
            }
        }
        Arrays.fill(slots, slot(split, kept), slot(split, used), null);
        if (column != null) {
            for (int entry = kept; entry < used; entry++) {
                column.setCode(entry, 0);
            }
        }
    }
}
