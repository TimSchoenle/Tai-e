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

package pascal.taie.analysis.pta.pts;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.util.Indexer;
import pascal.taie.util.collection.HybridBitSet;
import pascal.taie.util.collection.SparseBitSet;

import java.util.function.Supplier;

/**
 * Provides static factory methods for {@link PointsToSet}.
 */
public class PointsToSetFactory {

    private final Supplier<PointsToSet> factory;

    private final Indexer<CSObj> objIndexer;

    public PointsToSetFactory(Indexer<CSObj> objIndexer) {
        this.objIndexer = objIndexer;
        factory = () -> new HybridBitPointsToSet(objIndexer, true);
    }

    /**
     * @return true if the set is a hybrid bit set in its large (bit set)
     * form, which iterates its objects in the order of their indexes
     */
    public boolean isLarge(PointsToSet pts) {
        return pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                && set.isLarge();
    }

    /**
     * Packs a large points-to set made by this factory into the words of
     * {@link SparseBitSet#toPacked()}, a compact snapshot for sets that wait
     * long before they are read.
     *
     * @return the packed words, or {@code null} when the set is small or not
     * made by this factory
     */
    public long @Nullable [] toPackedLarge(PointsToSet pts) {
        if (pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set) {
            return set.toPackedLarge(objIndexer);
        }
        return null;
    }

    /**
     * @return the length of the words of {@link #toPackedLarge}, computed
     * without making them, or 0 when that returns {@code null}
     */
    public int packedLargeLength(PointsToSet pts) {
        return pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                ? set.packedLargeLength(objIndexer)
                : 0;
    }

    /**
     * Restores the points-to set packed by {@link #toPackedLarge}: the result
     * equals a copy of the packed set, iteration order included.
     */
    public PointsToSet ofPackedLarge(long[] packed) {
        return new HybridBitPointsToSet(HybridBitSet.ofPackedLarge(objIndexer, packed));
    }

    /**
     * {@link #toPackedLarge} without a copy for a set stored packed (a set
     * shared through a {@link PointsToSetInterner} is): a snapshot that
     * shares its packed words.
     *
     * @return the snapshot, or {@code null} when {@link #toPackedLarge}
     * returns {@code null} or the set is not stored packed
     */
    public SparseBitSet.@Nullable PackedSnapshot packedLargeSnapshot(PointsToSet pts) {
        if (pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set) {
            return set.packedLargeSnapshot(objIndexer);
        }
        return null;
    }

    /**
     * @return the identity of the contents of a set stored packed (see
     * {@link HybridBitSet#packedLargeKey}), or {@code null} when
     * {@link #packedLargeSnapshot} returns {@code null}
     */
    public @Nullable Object packedLargeKey(PointsToSet pts) {
        return pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                ? set.packedLargeKey(objIndexer)
                : null;
    }

    /**
     * Restores the points-to set of a snapshot of
     * {@link #packedLargeSnapshot}: the result equals what
     * {@link #ofPackedLarge(long[])} makes of the words of
     * {@link #toPackedLarge} of the snapshotted set.
     */
    public PointsToSet ofPackedLarge(SparseBitSet.PackedSnapshot snapshot) {
        return new HybridBitPointsToSet(HybridBitSet.ofPackedLarge(objIndexer, snapshot));
    }

    /**
     * Tells, without restoring them, whether the words of
     * {@link #toPackedLarge} hold every object of {@code pts}; the words are
     * only read.
     *
     * @return {@code true} if they hold every object; {@code false} if they
     * do not, or if {@code pts} is not a set of this factory that the test
     * reads (see {@link HybridBitSet#isCoveredByPackedLarge})
     */
    public boolean packedLargeContainsAll(long[] packed, PointsToSet pts) {
        return pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                && set.isCoveredByPackedLarge(objIndexer, packed);
    }

    /**
     * {@link #packedLargeContainsAll(long[], PointsToSet)} for a snapshot of
     * {@link #packedLargeSnapshot}; the shared words are only read.
     */
    public boolean packedLargeContainsAll(SparseBitSet.PackedSnapshot snapshot, PointsToSet pts) {
        return pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                && set.isCoveredByPackedLarge(objIndexer, snapshot);
    }

    /**
     * Adds the objects of {@code pts} to the words of {@link #toPackedLarge}
     * in place, if each falls into a non-zero word of them (see
     * {@link HybridBitSet#orIntoPackedLarge}).
     *
     * @param packed the words of {@link #toPackedLarge}; the caller holds the
     *               only reference to them
     * @return {@code true} if the objects were added; {@code false} if
     * {@code packed} is unchanged: an object falls outside its non-zero
     * words, or {@code pts} is not a set of this factory that this reads
     */
    public boolean packedLargeAddAllInPlace(long[] packed, PointsToSet pts) {
        return pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                && set.orIntoPackedLarge(objIndexer, packed);
    }

    /**
     * @return the indexes of the objects of {@code pts}, sorted, if it is a
     * small set of this factory, for the packed operations below that take
     * them in place of the set; else {@code null}
     */
    public int @Nullable [] sortedSmallIndexes(PointsToSet pts) {
        return pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                ? set.sortedSmallIndexes(objIndexer)
                : null;
    }

    /**
     * @return {@code true} if {@code small} is a small set of this factory
     * that {@code addAll(other)} turns large, {@code other} being a set of
     * this factory too
     */
    public boolean addAllTurnsLarge(PointsToSet small, PointsToSet other) {
        return small instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                && other instanceof HybridBitPointsToSet otherHybrid
                && otherHybrid.set instanceof HybridBitSet<CSObj> otherSet
                && set.addAllTurnsLarge(otherSet);
    }

    /**
     * @return whether {@code pts}, a set of this factory, has more objects
     * than a small set can hold; a large set may have fewer
     */
    public boolean exceedsSmall(PointsToSet pts) {
        return pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                && set.size() > set.getThreshold();
    }

    /**
     * Whether {@link #addAllByWords} compares each result with that of
     * {@code addAll}; a test sets it.
     */
    static boolean verifyWords = Boolean.getBoolean("spd.wordmerge.verify");

    /**
     * {@code set.addAll(other)} by words where that is possible (see
     * {@link HybridBitSet#addAllByWords}); the result is the same.
     */
    public boolean addAllByWords(PointsToSet set, PointsToSet other) {
        // a set shared through an interner refuses the change in addAll
        if (set.isShared()
                || !(set instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> bits
                && other instanceof HybridBitPointsToSet otherHybrid
                && otherHybrid.set instanceof HybridBitSet<CSObj> otherBits)) {
            return set.addAll(other);
        }
        if (!verifyWords) {
            return bits.addAllByWords(otherBits);
        }
        HybridBitSet<CSObj> expected = bits.copy();
        int otherHash = otherBits.sequenceHash();
        boolean expectedChange = expected.addAll(otherBits);
        boolean changed = bits.addAllByWords(otherBits);
        if (changed != expectedChange || !bits.sameSequence(expected)
                || otherBits.sequenceHash() != otherHash) {
            throw new IllegalStateException("addAll by words gives another set");
        }
        return changed;
    }

    /**
     * {@link #packedLargeContainsAll(long[], PointsToSet)} for a small set
     * given by its {@link #sortedSmallIndexes}.
     */
    public boolean packedLargeContainsAll(long[] packed, int[] indexes) {
        return SparseBitSet.packedContains(packed, indexes);
    }

    /**
     * {@link #packedLargeContainsAll(SparseBitSet.PackedSnapshot, PointsToSet)}
     * for a small set given by its {@link #sortedSmallIndexes}.
     */
    public boolean packedLargeContainsAll(SparseBitSet.PackedSnapshot snapshot, int[] indexes) {
        return SparseBitSet.packedContains(snapshot, indexes);
    }

    /**
     * {@link #packedLargeAddAllInPlace(long[], PointsToSet)} for a small set
     * given by its {@link #sortedSmallIndexes}.
     */
    public boolean packedLargeAddAllInPlace(long[] packed, int[] indexes) {
        return SparseBitSet.packedOrInPlace(packed, indexes);
    }

    /**
     * {@link #packedLargeUnion(long[], PointsToSet)} for a small set given by
     * its {@link #sortedSmallIndexes}; {@code packed} is only read.
     */
    public long[] packedLargeUnion(long[] packed, int[] indexes) {
        return SparseBitSet.packedUnion(packed, indexes);
    }

    /**
     * {@link #packedLargeUnion(long[], int[])} for a snapshot of
     * {@link #packedLargeSnapshot}; the shared words are only read.
     */
    public long[] packedLargeUnion(SparseBitSet.PackedSnapshot snapshot, int[] indexes) {
        return SparseBitSet.packedUnion(snapshot, indexes);
    }

    /**
     * @param packed the words of {@link #toPackedLarge}; only read
     * @return new words of {@link #toPackedLarge} of the union of the set
     * {@code packed} holds and {@code pts}: {@link #ofPackedLarge(long[])}
     * of them equals {@code ofPackedLarge(packed)} after {@code addAll(pts)};
     * or {@code null} if {@code pts} is not a set of this factory that this
     * reads (see {@link HybridBitSet#unionWithPackedLarge})
     */
    public long @Nullable [] packedLargeUnion(long[] packed, PointsToSet pts) {
        return pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                ? set.unionWithPackedLarge(objIndexer, packed)
                : null;
    }

    /**
     * {@link #packedLargeUnion(long[], PointsToSet)} for a snapshot of
     * {@link #packedLargeSnapshot}; the shared words are only read.
     */
    public long @Nullable [] packedLargeUnion(SparseBitSet.PackedSnapshot snapshot, PointsToSet pts) {
        return pts instanceof HybridBitPointsToSet hybrid
                && hybrid.set instanceof HybridBitSet<CSObj> set
                ? set.unionWithPackedLarge(objIndexer, snapshot)
                : null;
    }

    public PointsToSet make() {
        return factory.get();
    }

    /**
     * Convenient method for making one-element points-to set.
     */
    public PointsToSet make(CSObj obj) {
        PointsToSet set = make();
        set.addObject(obj);
        return set;
    }
}
