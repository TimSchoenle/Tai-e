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

import java.util.ArrayDeque;
import java.util.Deque;

/**
 * Pairs of pointers with a tag, each pointer by its index: 12 bytes a pair
 * while they are added, 8 bytes a pair and 4 a pointer once they are grouped
 * by their source.
 */
final class FlowLog {

    private static final int WIDTH = 3;

    private static final int CHUNK = WIDTH << 18;

    /** Null once the pairs are grouped. */
    private @Nullable Deque<int[]> chunks = new ArrayDeque<>();

    /** The filled part of the last chunk. */
    private int used = CHUNK;

    private int size;

    /** Per source the place of its first pair in {@link #pairs}. */
    private int[] starts = {};

    /** Target and tag, grouped by source, in the order they were added. */
    private long[] pairs = {};

    /**
     * What a pair says besides its source.
     */
    interface PairConsumer {
        void accept(int target, int tag);
    }

    /**
     * @throws IllegalStateException if the pairs are grouped already.
     */
    void add(int source, int target, int tag) {
        if (chunks == null) {
            throw new IllegalStateException("a flow after the end of the solve");
        }
        if (used == CHUNK) {
            chunks.addLast(new int[CHUNK]);
            used = 0;
        }
        int[] chunk = chunks.getLast();
        chunk[used] = source;
        chunk[used + 1] = target;
        chunk[used + 2] = tag;
        used += WIDTH;
        size = Math.addExact(size, 1);
    }

    int size() {
        return size;
    }

    /**
     * Gives the pairs of a source in the order they were added. The first
     * call groups them; nothing can be added from then on.
     */
    void forEach(int source, PairConsumer action) {
        if (chunks != null) {
            group(chunks);
            chunks = null;
        }
        if (source + 1 < starts.length) {
            for (int at = starts[source]; at < starts[source + 1]; at++) {
                action.accept((int) (pairs[at] >>> 32), (int) pairs[at]);
            }
        }
    }

    /**
     * Drops each chunk once its pairs stand in {@link #pairs}.
     */
    private void group(Deque<int[]> log) {
        int largest = -1;
        for (int[] chunk : log) {
            for (int at = 0, end = end(chunk, log); at < end; at += WIDTH) {
                largest = Math.max(largest, chunk[at]);
            }
        }
        // starts[s + 1] counts the pairs of s, then holds the place of its
        // next pair, and at the end the start of s + 1
        starts = new int[largest + 2];
        for (int[] chunk : log) {
            for (int at = 0, end = end(chunk, log); at < end; at += WIDTH) {
                starts[chunk[at] + 1]++;
            }
        }
        int first = 0;
        for (int at = 1; at < starts.length; at++) {
            int count = starts[at];
            starts[at] = first;
            first += count;
        }
        pairs = new long[size];
        while (!log.isEmpty()) {
            int[] chunk = log.getFirst();
            for (int at = 0, end = end(chunk, log); at < end; at += WIDTH) {
                pairs[starts[chunk[at] + 1]++] = (long) chunk[at + 1] << 32 | chunk[at + 2];
            }
            log.removeFirst();
        }
    }

    private int end(int[] chunk, Deque<int[]> log) {
        return chunk == log.getLast() ? used : CHUNK;
    }
}
