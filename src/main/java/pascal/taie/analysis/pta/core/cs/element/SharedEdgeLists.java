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
import pascal.taie.util.collection.Maps;

import java.util.Arrays;
import java.util.Map;

/**
 * Lists of out edges that many pointers hold a prefix of (option
 * {@code pfg-shared-array-edges}). Every array that a variable points to
 * gets an edge for each load through that variable, and a stored value one
 * for each such array, so that many arrays (many values) get the same edges
 * in the same order.
 * <p>
 * A pointer that holds the first {@code n} entries of a list and gets a new
 * edge asks for {@link #next}: if the entry at {@code n} is that edge, the
 * pointer holds one entry more, with nothing stored and no look-up; if the
 * list ends there, the edge is appended; else the pointer goes on in another
 * list, which begins with the same {@code n} entries. So each pointer has
 * its own edges in the order it got them.
 * <p>
 * Nothing here draws an identity hash code: these decide the order of other
 * parts of a solve.
 */
final class SharedEdgeLists {

    /**
     * One list. Its entries have a target and a tag, never an edge object,
     * and no two of them have the same target.
     */
    static final class EdgeList {

        private final int id;

        /**
         * An {@link OutEdgeArray}.
         */
        private Object @Nullable [] slots;

        /**
         * The {@link OutEdgeIndex} table of {@link #slots}.
         */
        private @Nullable Object index;

        private int size;

        private EdgeList(int id) {
            this.id = id;
        }

        Object @Nullable [] slots() {
            return slots;
        }

        /**
         * @return the position of the entry with the target, or -1
         */
        int find(int target) {
            return OutEdgeIndex.find(index, slots, target);
        }

        private boolean holdsAt(int entry, Pointer target, Object tag) {
            return OutEdgeArray.get(slots, entry) == target
                    && OutEdgeArray.tag(slots, OutEdgeArray.isSplit(slots), entry) == tag;
        }

        private void append(Pointer target, Object tag) {
            Object[] old = slots;
            slots = OutEdgeArray.append(old, size, target, tag);
            index = OutEdgeIndex.appended(index, old, slots, size, true,
                    MapBasedCSManager.hasArrayIndexEdgeFingerprints());
            ++size;
        }
    }

    /**
     * Where a pointer left a list, and with which edge.
     */
    private record Step(int list, int entries, Pointer target, Object tag) {

        @Override
        public boolean equals(Object o) {
            return o instanceof Step other && list == other.list && entries == other.entries
                    && target == other.target && tag == other.tag;
        }

        @Override
        public int hashCode() {
            return (list * 31 + entries) * 31 + target.getIndex();
        }
    }

    /**
     * The id of the empty list, which every pointer leaves with its first
     * edge.
     */
    private static final int EMPTY = 0;

    private static final int[] NONE = {};

    /**
     * Loads these classes with this one, before a solve and also without the
     * option: loading a class draws identity hash codes.
     */
    private static final Class<?>[] LOADED = {EdgeList.class, Step.class, View.class};

    private final Map<Step, EdgeList> lists = Maps.newMap();

    private int lastId = EMPTY;

    /**
     * The shared edges of all pointers.
     */
    private long edges;

    private long copiedEntries;

    private long unshared;

    /**
     * @param list    the list of a pointer, null for one without an edge
     * @param entries how many entries of it the pointer holds
     * @param target  not a target of these entries
     * @return a list whose first entries are these, followed by the edge
     */
    EdgeList next(@Nullable EdgeList list, int entries, Pointer target, Object tag) {
        ++edges;
        if (list != null) {
            if (entries == list.size) {
                list.append(target, tag);
                return list;
            }
            if (list.holdsAt(entries, target, tag)) {
                return list;
            }
        }
        Step step = new Step(list == null ? EMPTY : list.id, entries, target, tag);
        EdgeList next = lists.get(step);
        if (next == null) {
            next = new EdgeList(++lastId);
            for (int entry = 0; entry < entries; ++entry) {
                next.append((Pointer) OutEdgeArray.get(list.slots, entry),
                        OutEdgeArray.tag(list.slots, OutEdgeArray.isSplit(list.slots), entry));
            }
            copiedEntries += entries;
            next.append(target, tag);
            lists.put(step, next);
        }
        return next;
    }

    /**
     * Counts a pointer that went back to a list of its own.
     */
    void countUnshared() {
        ++unshared;
    }

    /**
     * Drops what only new edges need. No edge can be added afterwards.
     */
    void releaseDedup() {
        lists.values().forEach(list -> list.index = null);
    }

    /**
     * @return the counters, for the log
     */
    String counters() {
        long entries = lists.values().stream().mapToLong(list -> list.size).sum();
        return "edges=" + edges + " lists=" + lists.size() + " entries=" + entries
                + " copied_entries=" + copiedEntries + " unshared_pointers=" + unshared;
    }

    /**
     * What a pointer with shared edges holds besides its own edges.
     */
    static final class View {

        private EdgeList list;

        /**
         * How many entries of {@link #list} the pointer holds.
         */
        private int entries;

        /**
         * The dedup state of the pointer's own edges, see
         * {@link AbstractPointer}.
         */
        @Nullable Object ownDedup;

        /**
         * For each own edge how many shared ones came before it.
         */
        private int[] sharedBefore = NONE;

        View(EdgeList list) {
            this.list = list;
            this.entries = 1;
        }

        EdgeList list() {
            return list;
        }

        int entries() {
            return entries;
        }

        void take(EdgeList next) {
            list = next;
            ++entries;
        }

        /**
         * @return whether a shared edge of the pointer has the target
         */
        boolean contains(int target) {
            int entry = list.find(target);
            return entry >= 0 && entry < entries;
        }

        /**
         * @param own the number of the own edge just added
         */
        void ownAdded(int own) {
            if (own == sharedBefore.length) {
                sharedBefore = Arrays.copyOf(sharedBefore, own + Math.max(1, own >> 1));
            }
            sharedBefore[own] = entries;
        }

        /**
         * Tells that the first {@code count} own edges came before every
         * shared one.
         */
        void ownBefore(int count) {
            sharedBefore = count == 0 ? NONE : new int[count];
        }

        int sharedBefore(int own) {
            return sharedBefore[own];
        }

        /**
         * @param position a position among all edges of the pointer
         * @param ownCount the number of own edges
         * @return the number of the own edge there, or {@code -1 - s} for
         * the shared entry {@code s}
         */
        int at(int position, int ownCount) {
            // own edge i stands at sharedBefore[i] + i, which grows with i
            int low = 0;
            int high = ownCount;
            while (low < high) {
                int mid = (low + high) >>> 1;
                if (sharedBefore[mid] + mid < position) {
                    low = mid + 1;
                } else {
                    high = mid;
                }
            }
            return low < ownCount && sharedBefore[low] + low == position
                    ? low : -1 - (position - low);
        }
    }
}
