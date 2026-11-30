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

import pascal.taie.analysis.pta.core.cs.element.CSCallSite;

import java.util.Arrays;
import java.util.Objects;

/**
 * A set of pairs (call site, source) compared by identity, in open-addressing
 * segments without a pair object or a hash node per element. Identity equals
 * {@link Object#equals} for the pairs of {@link LambdaAnalysis}: a
 * {@link CSCallSite} has identity equality, and the sources are interned
 * ({@link ChainedSources}). Elements are never removed; there is no
 * iteration.
 * <p>
 * The hash of a pair selects one of a fixed number of segments. A segment is
 * one array with the call site of slot {@code i} at {@code 2 * i} (null: the
 * slot is empty) and its source after it. A segment grows by a quarter when
 * it is three quarters full, so a growth copies that segment alone, and a
 * lookup of an absent pair reads about eight slots on average just before it
 * (the estimate of linear probing, {@code (1 + 1 / (1 - load)^2) / 2}).
 * <p>
 * The live size, after a full collection, is 2.67 (before a growth) to 3.33
 * (after it) references per pair in large segments; small ones round their
 * slots and take relatively more. The two doubling arrays of load two thirds
 * before took 3 to 6. The used heap is more: the array a growth replaces is
 * ordinary garbage, for an old segment in the old generation, until the
 * collector reclaims it.
 * <p>
 * Identity hash codes: {@link #add} and {@link #contains} read that of the
 * call site, then that of the source, before anything else; a growth reads
 * those of stored elements only, which were drawn when they were added.
 * <p>
 * Not final: {@code LambdaReceiverVerifyTest} overrides {@link #add} to
 * drop every call and checks that the verify mode reports it.
 */
class ChainedCalls {

    /**
     * Number of segments, a power of two.
     */
    private static final int SEGMENTS = 1024;

    /**
     * Slots of a segment after its first growth.
     */
    private static final int INITIAL_CAPACITY = 8;

    /**
     * The most slots of a segment: two array elements per slot, below the
     * array length limit of the JVM.
     */
    private static final int MAX_CAPACITY = (Integer.MAX_VALUE - 8) >>> 1;

    /**
     * The segment without elements, of one slot that stays empty; shared,
     * never written.
     */
    private static final Object[] EMPTY_SEGMENT = new Object[2];

    private final int segmentCount;

    private final int maxCapacity;

    private final int maxSize;

    private Object[][] segments;

    /**
     * Number of pairs in each segment.
     */
    private int[] counts;

    private int size;

    ChainedCalls() {
        this(SEGMENTS, MAX_CAPACITY, Integer.MAX_VALUE);
    }

    /**
     * For tests.
     *
     * @param segmentCount the number of segments, a power of two
     * @param maxCapacity  the most slots of a segment, at least two
     * @param maxSize      the most pairs of the set
     */
    ChainedCalls(int segmentCount, int maxCapacity, int maxSize) {
        if (Integer.bitCount(segmentCount) != 1 || segmentCount < 0
                || maxCapacity < 2 || maxCapacity > MAX_CAPACITY) {
            throw new IllegalArgumentException(segmentCount + " segments of "
                    + maxCapacity + " slots");
        }
        this.segmentCount = segmentCount;
        this.maxCapacity = maxCapacity;
        this.maxSize = maxSize;
        this.segments = emptySegments();
        this.counts = new int[segmentCount];
    }

    private Object[][] emptySegments() {
        Object[][] empty = new Object[segmentCount][];
        Arrays.fill(empty, EMPTY_SEGMENT);
        return empty;
    }

    /**
     * Adds the pair {@code (csCallSite, source)}.
     *
     * @return whether the set did not contain the pair
     * @throws IllegalStateException if the pair is new and the set or its
     *                               segment has its maximum size; the set is
     *                               unchanged
     */
    boolean add(CSCallSite csCallSite, LambdaSource source) {
        // null is the empty slot
        Objects.requireNonNull(csCallSite);
        Objects.requireNonNull(source);
        long hash = hash(csCallSite, source);
        int index = segmentOf(hash);
        Object[] segment = segments[index];
        int slot = findSlot(segment, hash, csCallSite, source);
        if (segment[slot] != null) {
            return false;
        }
        if (size == maxSize) {
            throw new IllegalStateException("more than " + maxSize + " calls");
        }
        if (counts[index] >= limit(segment.length >>> 1)) {
            segment = grow(segment);
            segments[index] = segment;
            slot = findSlot(segment, hash, csCallSite, source);
        }
        segment[slot] = csCallSite;
        segment[slot + 1] = source;
        ++counts[index];
        ++size;
        return true;
    }

    /**
     * @return whether the set contains the pair {@code (csCallSite, source)}
     */
    boolean contains(CSCallSite csCallSite, LambdaSource source) {
        Objects.requireNonNull(csCallSite);
        Objects.requireNonNull(source);
        long hash = hash(csCallSite, source);
        Object[] segment = segments[segmentOf(hash)];
        return segment[findSlot(segment, hash, csCallSite, source)] != null;
    }

    int size() {
        return size;
    }

    /**
     * Drops every pair and every segment.
     */
    void clear() {
        segments = emptySegments();
        counts = new int[segmentCount];
        size = 0;
    }

    /**
     * @return the hash of the pair: its low bits select the segment, its
     * high 32 bits the slot. Overridden by the tests of collisions.
     */
    long hash(CSCallSite csCallSite, LambdaSource source) {
        // the order of the two draws
        int siteHash = System.identityHashCode(csCallSite);
        int sourceHash = System.identityHashCode(source);
        // the finalizer of MurmurHash3: linear probing at a high load needs
        // evenly spread slots, also for few sources at many call sites
        long h = (long) siteHash << 32 | sourceHash & 0xFFFFFFFFL;
        h = (h ^ h >>> 33) * 0xFF51AFD7ED558CCDL;
        h = (h ^ h >>> 33) * 0xC4CEB9FE1A85EC53L;
        return h ^ h >>> 33;
    }

    private int segmentOf(long hash) {
        return (int) hash & segmentCount - 1;
    }

    /**
     * @return the most pairs of a segment of {@code capacity} slots: three
     * quarters of them, rounded up; all but one for a small segment (under
     * eight slots) or one that cannot grow. Always less than its slots, so
     * that every probe ends at an empty slot, in a full segment the last one.
     */
    private int limit(int capacity) {
        return capacity < maxCapacity
                ? capacity - Math.max(1, capacity >>> 2)
                : capacity - 1;
    }

    /**
     * @return a larger segment with the pairs of {@code old}
     * @throws IllegalStateException if {@code old} has the most slots
     */
    private Object[] grow(Object[] old) {
        int capacity = old.length >>> 1;
        if (capacity >= maxCapacity) {
            throw new IllegalStateException("more than " + limit(capacity)
                    + " calls in a segment");
        }
        // below 2^31: the maximum capacity is below 2^30
        int wanted = Math.max(INITIAL_CAPACITY, capacity + (capacity >>> 2));
        Object[] grown = new Object[2 * Math.min(wanted, maxCapacity)];
        for (int i = 0; i < old.length; i += 2) {
            if (old[i] != null) {
                CSCallSite site = (CSCallSite) old[i];
                LambdaSource source = (LambdaSource) old[i + 1];
                int slot = findSlot(grown, hash(site, source), site, source);
                grown[slot] = site;
                grown[slot + 1] = source;
            }
        }
        return grown;
    }

    /**
     * @return the array index of the pair's call site in {@code segment}, or
     * that of the empty slot where it belongs.
     */
    private static int findSlot(Object[] segment, long hash,
                                CSCallSite csCallSite, LambdaSource source) {
        int capacity = segment.length >>> 1;
        // the high 32 bits, scaled to the slots
        int slot = 2 * (int) ((hash >>> 32) * capacity >>> 32);
        Object site;
        while ((site = segment[slot]) != null) {
            if (site == csCallSite && segment[slot + 1] == source) {
                return slot;
            }
            slot += 2;
            if (slot == segment.length) {
                slot = 0;
            }
        }
        return slot;
    }
}
