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
import pascal.taie.analysis.pta.core.cs.element.Pointer;

import java.util.Arrays;

/**
 * Chooses the pending pointer that the work list polls next, for the
 * orders {@link WorkListOrder#TOPO} and {@link WorkListOrder#LRF} (option
 * {@code worklist-order}). A binary min-heap holds one key per pending
 * pointer: the pointer's priority in the high 32 bits, its index in the low
 * 32 bits, so ties go to the lower index. The work list reports each new
 * pending entry ({@link #added}) and asks for the next one
 * ({@link #poll}); a merge into a pending entry does not change its key.
 */
final class PollPriority {

    /**
     * The pointers that a ranking reads, for {@link WorkListOrder#TOPO}.
     */
    interface PointerSource {

        /**
         * @return the number of pointers created so far; negative if
         * unknown (then the pointers are ranked once only)
         */
        int count();

        /**
         * @return the pointers by index, null where an index has none
         */
        @Nullable Pointer[] byIndex();
    }

    private static final int INITIAL_CAPACITY = 16;

    private static final long INDEX_MASK = 0xFFFF_FFFFL;

    private final WorkListOrder order;

    private final @Nullable PointerSource pointers;

    private long[] heap = new long[INITIAL_CAPACITY];

    private int heapSize;

    /**
     * Topological ranks by pointer index ({@link PfgTopoRanks}); an index
     * beyond it has rank 0.
     */
    private int[] ranks = new int[0];

    /**
     * The number of pointers at which the next ranking is due after the
     * first (which the first poll makes), {@link Integer#MAX_VALUE} when no
     * further one is due.
     */
    private int nextRanking;

    private int rankings;

    private long rankNanos;

    /**
     * The poll number of each pointer's last poll, by pointer index, for
     * {@link WorkListOrder#LRF}; 0 if never polled.
     */
    private int[] lastPolled = new int[INITIAL_CAPACITY];

    private int polls;

    private PollPriority(WorkListOrder order, @Nullable PointerSource pointers) {
        this.order = order;
        this.pointers = pointers;
    }

    /**
     * @param pointers the pointers to rank; read only by
     *                 {@link WorkListOrder#TOPO}
     * @return the priority of the order, or null for {@link WorkListOrder#FIFO}
     * (the work list's own order)
     */
    static @Nullable PollPriority of(WorkListOrder order, PointerSource pointers) {
        return switch (order) {
            case FIFO -> null;
            case TOPO -> new PollPriority(order, pointers);
            case LRF -> new PollPriority(order, null);
        };
    }

    /**
     * Takes a pointer that became pending.
     */
    void added(int index) {
        if (heapSize == heap.length) {
            heap = Arrays.copyOf(heap, heapSize * 2);
        }
        heap[heapSize] = key(index);
        siftUp(heapSize++);
    }

    /**
     * Removes the pending pointer to poll next, ranking the pointers first
     * where a ranking is due.
     *
     * @return its index
     */
    int poll() {
        if (heapSize == 0) {
            throw new IllegalStateException("no pending pointer");
        }
        if (pointers != null) {
            rankIfDue(pointers);
        }
        int index = (int) (heap[0] & INDEX_MASK);
        heap[0] = heap[--heapSize];
        if (heapSize > 0) {
            siftDown(0);
        }
        if (order == WorkListOrder.LRF) {
            if (index >= lastPolled.length) {
                lastPolled = Arrays.copyOf(lastPolled, Math.max(index + 1,
                        lastPolled.length + (lastPolled.length >> 1)));
            }
            // saturates: past 2^31 - 1 polls the latest ones tie
            if (polls < Integer.MAX_VALUE) {
                ++polls;
            }
            lastPolled[index] = polls;
        }
        return index;
    }

    int size() {
        return heapSize;
    }

    /**
     * @return the counters of the order, for the log
     */
    String line() {
        return "order=" + order.name().toLowerCase() + " rankings=" + rankings
                + " rank_ms=" + rankNanos / 1_000_000 + " polls=" + polls;
    }

    private void rankIfDue(PointerSource source) {
        int count = source.count();
        if (rankings > 0 && count < nextRanking) {
            return;
        }
        long start = System.nanoTime();
        ranks = PfgTopoRanks.of(source.byIndex());
        rankNanos += System.nanoTime() - start;
        ++rankings;
        // the next ranking when the pointers have grown by half
        nextRanking = count < 0 || count > (Integer.MAX_VALUE - 1) / 3 * 2
                ? Integer.MAX_VALUE : count + count / 2 + 1;
        for (int i = 0; i < heapSize; ++i) {
            heap[i] = key((int) (heap[i] & INDEX_MASK));
        }
        for (int i = heapSize / 2 - 1; i >= 0; --i) {
            siftDown(i);
        }
    }

    private long key(int index) {
        int priority;
        if (order == WorkListOrder.TOPO) {
            priority = index < ranks.length ? ranks[index] : 0;
        } else {
            priority = index < lastPolled.length ? lastPolled[index] : 0;
        }
        return ((long) priority << 32) | index;
    }

    private void siftUp(int i) {
        long key = heap[i];
        while (i > 0) {
            int parent = (i - 1) >>> 1;
            if (heap[parent] <= key) {
                break;
            }
            heap[i] = heap[parent];
            i = parent;
        }
        heap[i] = key;
    }

    private void siftDown(int i) {
        long key = heap[i];
        int half = heapSize >>> 1;
        while (i < half) {
            int child = 2 * i + 1;
            int right = child + 1;
            if (right < heapSize && heap[right] < heap[child]) {
                child = right;
            }
            if (key <= heap[child]) {
                break;
            }
            heap[i] = heap[child];
            i = child;
        }
        heap[i] = key;
    }
}
