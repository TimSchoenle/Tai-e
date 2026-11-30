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

import org.jspecify.annotations.NonNull;
import pascal.taie.util.Indexer;

import java.util.Collection;

/**
 * An {@link IndexerBitSet} that can share its bits with equal sets: a
 * {@link BitSetInterner} gives it the bits, and the first change after that
 * gives it a copy of its own. Shared bits are never written. The sets this
 * set makes ({@link #copy()}, {@link #addAllDiff}) are plain
 * {@link IndexerBitSet}s with bits of their own.
 *
 * @param <E> type of elements
 */
public final class CopyOnWriteIndexerBitSet<E> extends IndexerBitSet<E> {

    /**
     * Whether {@link #bitSet} may be the bits of other sets, too.
     */
    private boolean shared;

    /**
     * While {@link #shared}: whether the bits were those of another set
     * before, for the counters of {@link BitSetInterner}.
     */
    private boolean gotBitsOfAnother;

    public CopyOnWriteIndexerBitSet(Indexer<E> indexer, boolean isSparse) {
        super(indexer, isSparse);
    }

    /**
     * @return whether the bits of this set may be those of other sets, too.
     */
    boolean isShared() {
        return shared;
    }

    /**
     * @return the bits of this set, for reading only.
     */
    IBitSet bits() {
        return bitSet;
    }

    /**
     * Makes {@code bits}, which nothing may change from now on, the bits of
     * this set.
     *
     * @param ofAnother whether they were bits of another set before
     */
    void share(RegularBitSet bits, boolean ofAnother) {
        assert bits.equals(bitSet);
        bitSet = bits;
        shared = true;
        gotBitsOfAnother = ofAnother;
    }

    /**
     * @return whether the shared bits of this set were those of another set
     * before.
     */
    boolean gotBitsOfAnother() {
        return gotBitsOfAnother;
    }

    /**
     * @return a copy of {@code bits} without spare words, allocated at that
     * length at once ({@link RegularBitSet#copy()} allocates a first array
     * that it drops).
     */
    static RegularBitSet trimmedCopy(RegularBitSet bits) {
        RegularBitSet copy = new RegularBitSet(bits.length());
        copy.or(bits);
        return copy;
    }

    @Override
    IBitSet writableBits() {
        if (shared) {
            // only dense bits are shared
            bitSet = trimmedCopy((RegularBitSet) bitSet);
            shared = false;
        }
        return bitSet;
    }

    @Override
    public boolean add(E e) {
        writableBits();
        return super.add(e);
    }

    @Override
    public boolean addIndex(int index) {
        writableBits();
        return super.addIndex(index);
    }

    @Override
    public boolean remove(Object o) {
        writableBits();
        return super.remove(o);
    }

    @Override
    public boolean addAll(@NonNull Collection<? extends E> c) {
        writableBits();
        return super.addAll(c);
    }

    @Override
    public boolean removeAll(Collection<?> c) {
        writableBits();
        return super.removeAll(c);
    }

    @Override
    public boolean retainAll(@NonNull Collection<?> c) {
        writableBits();
        return super.retainAll(c);
    }

    @Override
    public void setTo(@NonNull Collection<E> c) {
        writableBits();
        super.setTo(c);
    }

    @Override
    public void clear() {
        writableBits();
        super.clear();
    }

    @Override
    public SetEx<E> addAllDiff(Collection<? extends E> c) {
        writableBits();
        return super.addAllDiff(c);
    }

    @Override
    public SetEx<E> addAllDiff(Collection<? extends E> c, SetEx<E> diff) {
        writableBits();
        return super.addAllDiff(c, diff);
    }
}
