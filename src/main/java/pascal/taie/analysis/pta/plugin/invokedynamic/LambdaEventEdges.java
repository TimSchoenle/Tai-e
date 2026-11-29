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
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;

import java.util.Arrays;

/**
 * The lambda call edges that one event (a new points-to set of a receiver
 * variable) offered, so that {@link LambdaAnalysis} queues each edge once
 * per event. Nothing is polled during an event, so an edge offered again in
 * it is queued behind the equal edge, which the call graph has taken when
 * the second one is polled, or was in the call graph before: its poll has no
 * effect but to count an iteration.
 * <p>
 * Edges are compared by the identity of the call site, the shape and the
 * callee, all of which are interned. Only the edges of the call site offered
 * last are kept, for up to {@link #MAX_SHAPES} shapes and
 * {@link #MAX_CAPACITY} slots: an edge that is not kept counts as new.
 * Reads no hash code but the callee's, which the grouping of the event's
 * receivers by callee has read before.
 */
final class LambdaEventEdges {

    /**
     * The shapes told apart at one call site; the edges of further shapes
     * are not kept. A power of two: a slot's stamp holds the shape's number
     * in its low bits.
     */
    static final int MAX_SHAPES = 8;

    /**
     * The slots kept between events, a power of two.
     */
    static final int MIN_CAPACITY = 1 << 10;

    /**
     * The most slots, half of which hold edges: it bounds the memory of an
     * event to 8 MB (with the copy of a growth, 12 MB).
     */
    static final int MAX_CAPACITY = 1 << 20;

    private static final int HASH_FACTOR = 0x9E3779B9;

    /**
     * Callees by open addressing with linear probing, at most half full. A
     * slot is free unless its stamp is of the current call site.
     */
    private @Nullable CSMethod[] callees = new CSMethod[MIN_CAPACITY];

    /**
     * Per slot, the number of the call site the slot was filled for times
     * {@link #MAX_SHAPES}, plus the number of the shape.
     */
    private int[] stamps = new int[MIN_CAPACITY];

    private final @Nullable LambdaEdgeSource[] shapes =
            new LambdaEdgeSource[MAX_SHAPES];

    private int shapeCount;

    private @Nullable CSCallSite site;

    /**
     * The number of the current call site times {@link #MAX_SHAPES}, from 1
     * call site on, so that no slot never filled holds it. Not private for
     * the test of the stamps' wrap, which starts from a late one.
     */
    int siteStamp;

    /**
     * The edges kept of the current call site.
     */
    private int size;

    /**
     * Offers the edge.
     *
     * @return whether the event offered it before; false if that is not
     * known
     */
    boolean offer(CSCallSite csCallSite, LambdaEdgeSource shape, CSMethod csCallee) {
        if (site != csCallSite) {
            startSite(csCallSite);
        }
        int number = numberOf(shape);
        if (number < 0) {
            return false;
        }
        int stamp = siteStamp + number;
        int slot = find(csCallee, stamp);
        if (stamps[slot] == stamp) {
            return true;
        }
        if (size * 2 >= callees.length) {
            if (callees.length == MAX_CAPACITY) {
                return false;
            }
            grow();
            slot = find(csCallee, stamp);
        }
        callees[slot] = csCallee;
        stamps[slot] = stamp;
        ++size;
        return false;
    }

    /**
     * Forgets the event's edges, and the memory they took beyond the
     * smallest capacity.
     */
    void clear() {
        if (callees.length > MIN_CAPACITY) {
            callees = new CSMethod[MIN_CAPACITY];
            stamps = new int[MIN_CAPACITY];
            siteStamp = 0;
        } else {
            Arrays.fill(callees, null);
        }
        Arrays.fill(shapes, null);
        shapeCount = 0;
        size = 0;
        site = null;
    }

    private void startSite(CSCallSite csCallSite) {
        site = csCallSite;
        size = 0;
        Arrays.fill(shapes, 0, shapeCount, null);
        shapeCount = 0;
        siteStamp += MAX_SHAPES;
        if (siteStamp <= 0) {
            // the stamps wrapped
            Arrays.fill(stamps, 0);
            siteStamp = MAX_SHAPES;
        }
    }

    private int numberOf(LambdaEdgeSource shape) {
        for (int i = 0; i < shapeCount; ++i) {
            if (shapes[i] == shape) {
                return i;
            }
        }
        if (shapeCount == MAX_SHAPES) {
            return -1;
        }
        shapes[shapeCount] = shape;
        return shapeCount++;
    }

    /**
     * @return the slot that holds {@code csCallee} with {@code stamp}, or
     * the free slot where it belongs
     */
    private int find(CSMethod csCallee, int stamp) {
        int mask = callees.length - 1;
        int slot = ((csCallee.hashCode() + stamp % MAX_SHAPES) * HASH_FACTOR
                >>> Integer.numberOfLeadingZeros(mask)) & mask;
        while (isFilled(slot) && (stamps[slot] != stamp || callees[slot] != csCallee)) {
            slot = (slot + 1) & mask;
        }
        return slot;
    }

    private boolean isFilled(int slot) {
        return stamps[slot] >= siteStamp;
    }

    private void grow() {
        @Nullable CSMethod[] oldCallees = callees;
        int[] oldStamps = stamps;
        callees = new CSMethod[oldCallees.length * 2];
        stamps = new int[oldCallees.length * 2];
        for (int i = 0; i < oldCallees.length; ++i) {
            CSMethod csCallee = oldCallees[i];
            if (oldStamps[i] >= siteStamp && csCallee != null) {
                int slot = find(csCallee, oldStamps[i]);
                callees[slot] = csCallee;
                stamps[slot] = oldStamps[i];
            }
        }
    }

    /**
     * @return the slots
     */
    int capacity() {
        return callees.length;
    }

    /**
     * @return whether no edge, shape or call site is held
     */
    boolean isClear() {
        return site == null && Arrays.stream(callees).noneMatch(c -> c != null)
                && Arrays.stream(shapes).noneMatch(s -> s != null);
    }
}
