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
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;

/**
 * Membership of the out-edge targets of an {@link AbstractPointer}, read
 * from its out-edge array (an {@link OutEdgeArray}).
 * <p>
 * An edge array of at most {@link #LINEAR_ENTRIES} entries has no index:
 * its entries are scanned. A larger one has an open-addressing table of
 * entry numbers plus one (0 marks a free slot), sized for a number of
 * entries at load 0.85 at most, of the narrowest element type that
 * holds the entry numbers ({@code byte[]} up to 255 entries,
 * {@code char[]} up to 65,535, {@code int[]} above). The table holds the
 * first entry of each target; the target of a slot is read from the edge
 * array. The table of a paired edge array of at most
 * {@link OutEdgeArray#MAX_PAIRED} entries is a {@code byte[]} (or none),
 * sized for its capacity and rebuilt whenever the array is replaced; no
 * other edge array has such a table. The table of any other edge array
 * grows apart from the array, which keeps the entry numbers when replaced.
 * <p>
 * A tagged table (option {@code array-index-edge-fingerprints}, built for
 * the out edges of array index pointers) is an {@code int[]} of odd length
 * (other {@code int[]} tables have an even one) for at most
 * {@link #TAGGED_ENTRIES} entries; a slot holds the entry number plus one in
 * its low {@link #TAGGED_ENTRY_BITS} bits and a fingerprint of the target's
 * index in its high bits. A probe reads the target of a slot only if the
 * fingerprints match, so that a target that is not there is mostly found
 * absent without reading the edge array or any target. The answers are those
 * of an untagged table.
 */
final class OutEdgeIndex {

    /**
     * Largest edge-array capacity, in entries, that is scanned instead of
     * indexed.
     */
    static final int LINEAR_ENTRIES = 8;

    private static final int MAX_LOAD_NUMERATOR = 17;

    private static final int MAX_LOAD_DENOMINATOR = 20;

    private static final int HASH_MULTIPLIER = 0x9E3779B9;

    private static final int BYTE_ENTRIES = 0xFF;

    private static final int CHAR_ENTRIES = 0xFFFF;

    /**
     * Bits of a tagged slot that hold the entry number plus one.
     */
    static final int TAGGED_ENTRY_BITS = 24;

    /**
     * Largest number of entries a tagged table holds.
     */
    static final int TAGGED_ENTRIES = (1 << TAGGED_ENTRY_BITS) - 1;

    /**
     * Multiplier of the fingerprint hash, another odd constant than
     * {@link #HASH_MULTIPLIER}, so that fingerprint and home slot depend on
     * different bits of the target.
     */
    private static final int FINGERPRINT_MULTIPLIER = 0x85EBCA6B;

    /**
     * Bytes to which array payloads are padded (object alignment).
     */
    private static final int ALIGNMENT = 8;

    private OutEdgeIndex() {
    }

    /**
     * @return the index of the target, given the target or the edge object
     * of an entry.
     */
    static int targetIndex(Object first) {
        return first instanceof PointerFlowEdge edge
                ? edge.target().getIndex() : ((Pointer) first).getIndex();
    }

    /**
     * @param slots    the edge array
     * @param capacity the number of entries the table must have room for
     * @param entries  the number of entries in use, at most the capacity
     * @return the table for the edge array, holding the first entry of each
     * target among the entries in use, or null if the capacity is at most
     * {@link #LINEAR_ENTRIES}.
     */
    static @Nullable Object build(Object[] slots, int capacity, int entries) {
        return build(slots, capacity, entries, false);
    }

    /**
     * {@link #build(Object[], int, int)}, a tagged table if {@code tagged}
     * and the capacity is at most {@link #TAGGED_ENTRIES}.
     */
    static @Nullable Object build(Object[] slots, int capacity, int entries, boolean tagged) {
        if (capacity <= LINEAR_ENTRIES) {
            return null;
        }
        int needed = (int) (((long) capacity * MAX_LOAD_DENOMINATOR + MAX_LOAD_NUMERATOR - 1)
                / MAX_LOAD_NUMERATOR);
        if (tagged && capacity <= TAGGED_ENTRIES) {
            int[] table = new int[needed | 1];
            boolean split = OutEdgeArray.isSplit(slots);
            for (int entry = 0; entry < entries; entry++) {
                int target = targetAt(slots, split, entry);
                int slot = probeTagged(table, slots, target);
                if (table[slot] == 0) {
                    table[slot] = taggedValue(target, entry);
                }
            }
            return table;
        }
        Object table;
        if (capacity <= BYTE_ENTRIES) {
            table = new byte[roundUp(needed, ALIGNMENT)];
        } else if (capacity <= CHAR_ENTRIES) {
            table = new char[roundUp(needed, ALIGNMENT / Character.BYTES)];
        } else {
            table = new int[roundUp(needed, ALIGNMENT / Integer.BYTES)];
        }
        boolean split = isSplit(table, slots);
        for (int entry = 0; entry < entries; entry++) {
            int slot = probe(table, slots, split, targetAt(slots, split, entry));
            if (get(table, slot) == 0) {
                set(table, slot, entry + 1);
            }
        }
        return table;
    }

    /**
     * Keeps the table of an edge array up to date with an entry just
     * appended to it ({@link OutEdgeArray#append}).
     *
     * @param table     the table before, null for none
     * @param old       the edge array before
     * @param slots     the edge array with the entry
     * @param used      the number of entries before
     * @param newTarget whether no other entry has the target of this one
     * @param tagged    whether a table built here is a tagged one
     * @return the table of the array, null for none
     */
    static @Nullable Object appended(@Nullable Object table, Object @Nullable [] old,
                                     Object[] slots, int used, boolean newTarget,
                                     boolean tagged) {
        int count = used + 1;
        boolean replaced;
        int capacity;
        if (table == null || table instanceof byte[]) {
            // a paired array of at most MAX_PAIRED entries before this one
            replaced = slots != old;
            capacity = replaced && !OutEdgeArray.isSplit(slots)
                    ? OutEdgeArray.capacity(slots) : used + (used >> 1);
        } else {
            // the table grows apart from the array
            replaced = capacity(table) < count;
            capacity = used + (used >> 1);
        }
        if (replaced) {
            return build(slots, capacity, count, tagged);
        }
        if (newTarget && table != null) {
            insert(table, slots, used);
        }
        return table;
    }

    /**
     * @return whether the edge array of the table is split; that of a
     * {@code byte[]} is paired, so its first slot is not read.
     */
    private static boolean isSplit(Object table, Object[] slots) {
        return !(table instanceof byte[]) && OutEdgeArray.isSplit(slots);
    }

    /**
     * @param table a {@code char[]} or {@code int[]} table
     * @return the number of entries the table has room for.
     */
    static int capacity(Object table) {
        if (table instanceof char[] chars) {
            return Math.min(loadable(chars.length), CHAR_ENTRIES);
        }
        int[] ints = (int[]) table;
        return isTagged(ints) ? Math.min(loadable(ints.length), TAGGED_ENTRIES)
                : loadable(ints.length);
    }

    /**
     * @return whether the table is a tagged table.
     */
    static boolean isTagged(@Nullable Object table) {
        return table instanceof int[] ints && (ints.length & 1) != 0;
    }

    /**
     * @return the value of a tagged slot for the entry with the target.
     */
    private static int taggedValue(int target, int entry) {
        return fingerprint(target) << TAGGED_ENTRY_BITS | (entry + 1);
    }

    /**
     * @return the fingerprint of the target, in
     * {@code [0, 2^(32 - TAGGED_ENTRY_BITS))}.
     */
    private static int fingerprint(int target) {
        return (target * FINGERPRINT_MULTIPLIER) >>> TAGGED_ENTRY_BITS;
    }

    /**
     * @return the slot of a tagged table that holds the first entry with the
     * target, or the free slot where it belongs; reads the target of a slot
     * only if its fingerprint is that of the target.
     */
    private static int probeTagged(int[] table, Object[] slots, int target) {
        int length = table.length;
        int print = fingerprint(target);
        // computed on the first match: a miss reads no part of the edge array
        int split = -1;
        int i = home(target, length);
        while (true) {
            int value = table[i];
            if (value == 0) {
                return i;
            }
            if (value >>> TAGGED_ENTRY_BITS == print) {
                if (split < 0) {
                    split = OutEdgeArray.isSplit(slots) ? 1 : 0;
                }
                if (targetAt(slots, split == 1, (value & TAGGED_ENTRIES) - 1) == target) {
                    return i;
                }
            }
            if (++i == length) {
                i = 0;
            }
        }
    }

    /**
     * @return the number of entries a table of the length may hold.
     */
    private static int loadable(int length) {
        return (int) ((long) length * MAX_LOAD_NUMERATOR / MAX_LOAD_DENOMINATOR);
    }

    /**
     * @param table the table of the edge array, or null if it has none
     * @param slots the edge array, or null if there is none
     * @return whether an entry in use has the target {@code target}.
     */
    static boolean contains(@Nullable Object table, Object @Nullable [] slots, int target) {
        if (slots == null) {
            return false;
        }
        if (table == null) {
            // an edge array without a table has room for at most
            // LINEAR_ENTRIES entries and so is paired
            for (int i = 0; i < slots.length; i += OutEdgeArray.PAIR) {
                Object first = slots[i];
                if (first == null) {
                    return false;
                }
                if (targetIndex(first) == target) {
                    return true;
                }
            }
            return false;
        }
        if (isTagged(table)) {
            int[] ints = (int[]) table;
            return ints[probeTagged(ints, slots, target)] != 0;
        }
        return get(table, probe(table, slots, isSplit(table, slots), target)) != 0;
    }

    /**
     * @return the first entry in use with the target {@code target}, or -1;
     * the arguments are those of {@link #contains}.
     */
    static int find(@Nullable Object table, Object @Nullable [] slots, int target) {
        if (slots == null) {
            return -1;
        }
        if (table == null) {
            for (int i = 0; i < slots.length; i += OutEdgeArray.PAIR) {
                Object first = slots[i];
                if (first == null) {
                    return -1;
                }
                if (targetIndex(first) == target) {
                    return i / OutEdgeArray.PAIR;
                }
            }
            return -1;
        }
        if (isTagged(table)) {
            int[] ints = (int[]) table;
            return (ints[probeTagged(ints, slots, target)] & TAGGED_ENTRIES) - 1;
        }
        return get(table, probe(table, slots, isSplit(table, slots), target)) - 1;
    }

    /**
     * Adds entry {@code entry}, whose target no other entry has, to the
     * table.
     */
    static void insert(Object table, Object[] slots, int entry) {
        if (isTagged(table)) {
            int[] ints = (int[]) table;
            int target = targetAt(slots, OutEdgeArray.isSplit(slots), entry);
            ints[probeTagged(ints, slots, target)] = taggedValue(target, entry);
            return;
        }
        boolean split = isSplit(table, slots);
        set(table, probe(table, slots, split, targetAt(slots, split, entry)), entry + 1);
    }

    private static int targetAt(Object[] slots, boolean split, int entry) {
        return targetIndex(slots[OutEdgeArray.slot(split, entry)]);
    }

    /**
     * @return the slot of the table that holds the first entry with the
     * target, or the free slot where it belongs.
     */
    private static int probe(Object table, Object[] slots, boolean split, int target) {
        // one type test per probe, then a loop over the typed table
        if (table instanceof byte[] bytes) {
            int length = bytes.length;
            int i = home(target, length);
            while (true) {
                int value = bytes[i] & BYTE_ENTRIES;
                if (value == 0 || targetAt(slots, false, value - 1) == target) {
                    return i;
                }
                if (++i == length) {
                    i = 0;
                }
            }
        } else if (table instanceof char[] chars) {
            int length = chars.length;
            int i = home(target, length);
            while (true) {
                int value = chars[i];
                if (value == 0 || targetAt(slots, split, value - 1) == target) {
                    return i;
                }
                if (++i == length) {
                    i = 0;
                }
            }
        }
        int[] ints = (int[]) table;
        int length = ints.length;
        int i = home(target, length);
        while (true) {
            int value = ints[i];
            if (value == 0 || targetAt(slots, split, value - 1) == target) {
                return i;
            }
            if (++i == length) {
                i = 0;
            }
        }
    }

    /**
     * @return the high bits of the 32-bit hash of the target, scaled to
     * [0, length).
     */
    private static int home(int target, int length) {
        return (int) (((target * HASH_MULTIPLIER) & 0xFFFF_FFFFL) * length >>> 32);
    }

    private static int roundUp(int length, int multiple) {
        return (length + multiple - 1) / multiple * multiple;
    }

    private static int get(Object table, int i) {
        if (table instanceof byte[] bytes) {
            return bytes[i] & BYTE_ENTRIES;
        } else if (table instanceof char[] chars) {
            return chars[i];
        }
        return ((int[]) table)[i];
    }

    private static void set(Object table, int i, int value) {
        if (table instanceof byte[] bytes) {
            bytes[i] = (byte) value;
        } else if (table instanceof char[] chars) {
            chars[i] = (char) value;
        } else {
            ((int[]) table)[i] = value;
        }
    }
}
