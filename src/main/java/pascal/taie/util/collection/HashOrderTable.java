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

package pascal.taie.util.collection;

import java.util.Arrays;
import java.util.ConcurrentModificationException;
import java.util.HashMap;
import java.util.NoSuchElementException;

/**
 * The keys of a {@link HashOrderSet} or {@link HashOrderMap}: a hash table in
 * flat arrays (no node object per key) that has, after every operation, the
 * buckets of a {@link HashMap} given the same operations, and so iterates in
 * its order.
 * <p>
 * Emulated from the JDK 25 {@link HashMap} source: the spread hash
 * {@code h ^ (h >>> 16)}, the lazy table of {@code tableSizeFor(initial
 * capacity)} buckets, the resize thresholds (load factor 0.75), the new key
 * at the end of its bucket, the order-preserving split of a resize, the
 * removal that unlinks a key, the clear that keeps the table, and
 * {@code putAll}'s pre-sizing. Not emulated: a tree bin. {@link HashMap}
 * makes one (or resizes a table under 64 buckets) when a new key goes into a
 * bucket of {@link #TREEIFY_THRESHOLD} keys, and a tree bin iterates in an
 * order that depends on its red-black tree. {@link #insert} refuses that key
 * instead, and the subclass then copies its keys, in iteration order, into a
 * real {@link HashMap} of the same table length and adds the key there. As
 * no bucket ever exceeds {@link #TREEIFY_THRESHOLD} keys here, the copy
 * builds the same buckets without a resize or a tree bin, and the real map
 * then makes the tree bin (or the resize) itself.
 * <p>
 * Each key lives in a slot of the parallel arrays {@link #keys},
 * {@link #hashes} and {@link #next}; the order of the slots does not matter,
 * as iteration follows the buckets. Freed slots are reused.
 * {@code HashOrderTableModelTest} compares the subclasses with
 * {@link java.util.HashSet} and {@link HashMap} on random operations with
 * colliding hashes, and is the guard for a JDK change.
 *
 * @param <K> type of the keys
 */
abstract class HashOrderTable<K> {

    /**
     * {@link HashMap}'s bucket length at which a new key turns the bucket
     * into a tree bin (its {@code TREEIFY_THRESHOLD}).
     */
    static final int TREEIFY_THRESHOLD = 8;

    /**
     * {@link HashMap}'s {@code MAXIMUM_CAPACITY}.
     */
    private static final int MAXIMUM_CAPACITY = 1 << 30;

    /**
     * {@link HashMap}'s {@code DEFAULT_INITIAL_CAPACITY}.
     */
    private static final int DEFAULT_INITIAL_CAPACITY = 16;

    /**
     * {@link HashMap}'s {@code DEFAULT_LOAD_FACTOR}.
     */
    private static final float LOAD_FACTOR = 0.75f;

    /**
     * Per bucket, the first slot of the bucket plus one ({@code 0}: empty);
     * {@code null} until the first key, as {@link HashMap}'s table.
     */
    private int[] table;

    /**
     * Per slot, its key; {@code null} for a free slot.
     */
    Object[] keys = new Object[0];

    /**
     * Per slot, the spread hash of its key.
     */
    private int[] hashes = new int[0];

    /**
     * Per slot, the next slot of its bucket (or of the free list) plus one
     * ({@code 0}: last).
     */
    private int[] next = new int[0];

    /**
     * Number of slots ever used; slots from here on are unused.
     */
    private int used;

    /**
     * First free slot below {@link #used} plus one ({@code 0}: none).
     */
    private int free;

    /**
     * Number of keys.
     */
    int size;

    /**
     * As {@link HashMap}'s threshold: the size above which the table
     * resizes, and before the table exists its initial length ({@code 0}:
     * the default length).
     */
    private int threshold;

    /**
     * Number of structural changes, for fail-fast iteration.
     */
    int modCount;

    /**
     * As {@link HashMap#HashMap()}: the table gets the default length.
     */
    HashOrderTable() {
    }

    /**
     * As {@link HashMap#HashMap(int)}.
     */
    HashOrderTable(int initialCapacity) {
        if (initialCapacity < 0) {
            throw new IllegalArgumentException(
                    "Illegal initial capacity: " + initialCapacity);
        }
        threshold = tableSizeFor(Math.min(initialCapacity, MAXIMUM_CAPACITY));
    }

    /**
     * @return the initial capacity of the map that {@link java.util.HashSet}'s
     * {@code readObject} builds for {@code size} elements at the load factor
     * 0.75 (which it then fills in the stream's order).
     */
    static int hashSetReadCapacity(int size) {
        return (int) Math.min(size * Math.min(1 / LOAD_FACTOR, 4.0f), MAXIMUM_CAPACITY);
    }

    /**
     * @return the table length that {@link HashMap}'s {@code readObject}
     * creates for {@code mappings > 0} entries at the load factor 0.75, with
     * the threshold {@code (int) (length * 0.75)}, as a table of this
     * initial capacity gets on its first key.
     */
    static int hashMapReadCapacity(int mappings) {
        double dc = Math.ceil(mappings / (double) LOAD_FACTOR);
        return dc < DEFAULT_INITIAL_CAPACITY ? DEFAULT_INITIAL_CAPACITY
                : dc >= MAXIMUM_CAPACITY ? MAXIMUM_CAPACITY
                : tableSizeFor((int) dc);
    }

    /**
     * Grows the per-slot arrays of the subclass to {@code length} slots.
     */
    abstract void growSlots(int length);

    /**
     * Clears the per-slot data of the subclass of the first {@code used}
     * slots.
     */
    abstract void clearSlots(int used);

    /**
     * @return the hash of {@code key} as {@link HashMap} spreads it.
     */
    static int hash(Object key) {
        int h;
        return key == null ? 0 : (h = key.hashCode()) ^ (h >>> 16);
    }

    /**
     * @return the slot of {@code key}, whose hash is {@code hash}, or
     * {@code -1}.
     */
    final int find(Object key, int hash) {
        int[] tab = table;
        if (tab == null) {
            return -1;
        }
        for (int e = tab[hash & (tab.length - 1)]; e != 0; e = next[e - 1]) {
            if (matches(e - 1, key, hash)) {
                return e - 1;
            }
        }
        return -1;
    }

    private boolean matches(int slot, Object key, int hash) {
        Object k;
        return hashes[slot] == hash
                && ((k = keys[slot]) == key || (key != null && key.equals(k)));
    }

    /**
     * Adds the absent {@code key}, whose hash is {@code hash}, as
     * {@link HashMap}'s {@code putVal} adds a new key: the table if there is
     * none, the key at the end of its bucket, the resize for the size.
     *
     * @return the slot of the key, or {@code -1} and no change when its
     * bucket holds {@link #TREEIFY_THRESHOLD} keys, where {@link HashMap}
     * would make a tree bin or resize.
     */
    final int insert(Object key, int hash) {
        if (table == null) {
            resize();
        }
        int bucket = hash & (table.length - 1);
        int length = 0;
        int last = 0;
        for (int e = table[bucket]; e != 0; e = next[e - 1]) {
            last = e;
            ++length;
        }
        if (length >= TREEIFY_THRESHOLD) {
            return -1;
        }
        int slot = allocate();
        keys[slot] = key;
        hashes[slot] = hash;
        next[slot] = 0;
        if (last == 0) {
            table[bucket] = slot + 1;
        } else {
            next[last - 1] = slot + 1;
        }
        ++modCount;
        if (++size > threshold) {
            resize();
        }
        return slot;
    }

    private int allocate() {
        if (free != 0) {
            int slot = free - 1;
            free = next[slot];
            return slot;
        }
        if (used == keys.length) {
            // no more than threshold + 1 slots: a resize follows the add
            // that passes the threshold
            int bound = (int) Math.min((long) threshold + 1, Integer.MAX_VALUE - 8);
            int grown = keys.length == 0 ? bound
                    : Math.min(bound, keys.length + (keys.length >> 1));
            int length = Math.max(used + 1, grown);
            keys = Arrays.copyOf(keys, length);
            hashes = Arrays.copyOf(hashes, length);
            next = Arrays.copyOf(next, length);
            growSlots(length);
        }
        return used++;
    }

    /**
     * Removes {@code key}, whose hash is {@code hash}, as {@link HashMap}'s
     * {@code removeNode} does: unlinks it from its bucket. The slot is freed;
     * the subclass reads and clears its own data of the slot.
     *
     * @return the slot the key had, or {@code -1}.
     */
    final int remove(Object key, int hash) {
        int[] tab = table;
        if (tab == null) {
            return -1;
        }
        int bucket = hash & (tab.length - 1);
        int previous = 0;
        for (int e = tab[bucket]; e != 0; previous = e, e = next[e - 1]) {
            int slot = e - 1;
            if (matches(slot, key, hash)) {
                if (previous == 0) {
                    tab[bucket] = next[slot];
                } else {
                    next[previous - 1] = next[slot];
                }
                keys[slot] = null;
                next[slot] = free;
                free = slot + 1;
                ++modCount;
                --size;
                return slot;
            }
        }
        return -1;
    }

    /**
     * As {@link HashMap#clear()}: no keys, the table keeps its length.
     */
    final void clearKeys() {
        ++modCount;
        if (table != null && size > 0) {
            size = 0;
            Arrays.fill(table, 0);
            Arrays.fill(keys, 0, used, null);
            clearSlots(used);
            used = 0;
            free = 0;
        }
    }

    /**
     * As the pre-sizing of {@link HashMap}'s {@code putMapEntries} for a
     * map of {@code s} entries.
     */
    final void presize(int s) {
        if (s <= 0) {
            return;
        }
        if (table == null) {
            double dt = Math.ceil(s / (double) LOAD_FACTOR);
            int t = dt < (double) MAXIMUM_CAPACITY ? (int) dt : MAXIMUM_CAPACITY;
            if (t > threshold) {
                threshold = tableSizeFor(t);
            }
        } else {
            while (s > threshold && table.length < MAXIMUM_CAPACITY) {
                resize();
            }
        }
    }

    /**
     * As {@link HashMap}'s {@code resize}: creates the table or doubles it;
     * each bucket splits into the bucket of the same index and the bucket
     * one old length higher, both in the old bucket's order.
     */
    private void resize() {
        int[] oldTab = table;
        int oldCap = oldTab == null ? 0 : oldTab.length;
        int oldThr = threshold;
        int newCap;
        int newThr = 0;
        if (oldCap > 0) {
            if (oldCap >= MAXIMUM_CAPACITY) {
                threshold = Integer.MAX_VALUE;
                return;
            } else if ((newCap = oldCap << 1) < MAXIMUM_CAPACITY
                    && oldCap >= DEFAULT_INITIAL_CAPACITY) {
                newThr = oldThr << 1;
            }
        } else if (oldThr > 0) {
            newCap = oldThr;
        } else {
            newCap = DEFAULT_INITIAL_CAPACITY;
            newThr = (int) (LOAD_FACTOR * DEFAULT_INITIAL_CAPACITY);
        }
        if (newThr == 0) {
            float ft = (float) newCap * LOAD_FACTOR;
            newThr = newCap < MAXIMUM_CAPACITY && ft < (float) MAXIMUM_CAPACITY
                    ? (int) ft : Integer.MAX_VALUE;
        }
        threshold = newThr;
        int[] newTab = new int[newCap];
        table = newTab;
        if (oldTab == null) {
            return;
        }
        for (int j = 0; j < oldCap; ++j) {
            int loHead = 0;
            int loTail = 0;
            int hiHead = 0;
            int hiTail = 0;
            for (int e = oldTab[j]; e != 0; e = next[e - 1]) {
                if ((hashes[e - 1] & oldCap) == 0) {
                    if (loTail == 0) {
                        loHead = e;
                    } else {
                        next[loTail - 1] = e;
                    }
                    loTail = e;
                } else {
                    if (hiTail == 0) {
                        hiHead = e;
                    } else {
                        next[hiTail - 1] = e;
                    }
                    hiTail = e;
                }
            }
            if (loTail != 0) {
                next[loTail - 1] = 0;
                newTab[j] = loHead;
            }
            if (hiTail != 0) {
                next[hiTail - 1] = 0;
                newTab[j + oldCap] = hiHead;
            }
        }
    }

    /**
     * @return the table length, which a real {@link HashMap} copy of this
     * table must have; {@code 0} before the first key.
     */
    final int tableLength() {
        return table == null ? 0 : table.length;
    }

    /**
     * Drops all arrays once a real {@link HashMap} holds the keys; a
     * subclass also drops its own.
     */
    void release() {
        ++modCount;
        table = null;
        keys = new Object[0];
        hashes = new int[0];
        next = new int[0];
        used = 0;
        free = 0;
        size = 0;
    }

    /**
     * @return the size of an array of {@code length} references or ints
     * (both 4 bytes with compressed oops), with a 16-byte header and the
     * given object alignment.
     */
    static long arrayBytes(int length, int alignment) {
        long raw = 16L + 4L * length;
        return (raw + alignment - 1) / alignment * alignment;
    }

    /**
     * @return the bytes of the arrays of this table (not the subclass's
     * own arrays) with the given object alignment.
     */
    final long tableBytes(int alignment) {
        return (table == null ? 0 : arrayBytes(table.length, alignment))
                + 3 * arrayBytes(keys.length, alignment);
    }

    /**
     * @return the size of {@code capacity} rounded up to a power of two, as
     * {@link HashMap}'s {@code tableSizeFor}.
     */
    private static int tableSizeFor(int capacity) {
        int n = -1 >>> Integer.numberOfLeadingZeros(capacity - 1);
        return n < 0 ? 1 : n >= MAXIMUM_CAPACITY ? MAXIMUM_CAPACITY : n + 1;
    }

    /**
     * Iterates the slots in {@link HashMap}'s order, as its
     * {@code HashIterator}: by bucket, each bucket in its order.
     */
    abstract class SlotIterator {

        private int nextSlot;

        private int current = -1;

        private int bucket;

        private int expectedModCount = modCount;

        SlotIterator() {
            int[] tab = table;
            if (tab != null && size > 0) {
                advance(tab, 0);
            }
        }

        /**
         * Sets {@link #nextSlot} to the first slot of the first non-empty
         * bucket from {@code from} on, or to {@code 0}.
         */
        private void advance(int[] tab, int from) {
            int b = from;
            while (b < tab.length && tab[b] == 0) {
                ++b;
            }
            bucket = b;
            nextSlot = b < tab.length ? tab[b] : 0;
        }

        public final boolean hasNext() {
            return nextSlot != 0;
        }

        /**
         * @return the next slot.
         */
        final int nextSlot() {
            if (modCount != expectedModCount) {
                throw new ConcurrentModificationException();
            }
            int e = nextSlot;
            if (e == 0) {
                throw new NoSuchElementException();
            }
            current = e - 1;
            int following = next[current];
            if (following != 0) {
                nextSlot = following;
            } else {
                advance(table, bucket + 1);
            }
            return current;
        }

        public final void remove() {
            if (current < 0) {
                throw new IllegalStateException();
            }
            if (modCount != expectedModCount) {
                throw new ConcurrentModificationException();
            }
            int slot = current;
            current = -1;
            removeSlot(slot);
            expectedModCount = modCount;
        }
    }

    /**
     * Removes the key of {@code slot} through the subclass, so that it
     * clears its own data of the slot.
     */
    abstract void removeSlot(int slot);

    /**
     * @return the spread hash stored for {@code slot}.
     */
    final int hashOf(int slot) {
        return hashes[slot];
    }
}
