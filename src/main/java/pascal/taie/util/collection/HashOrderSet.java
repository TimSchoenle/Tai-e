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

import java.io.IOException;
import java.io.InvalidObjectException;
import java.io.ObjectInputStream;
import java.io.ObjectOutputStream;
import java.io.Serial;
import java.io.Serializable;
import java.util.AbstractSet;
import java.util.HashSet;
import java.util.Iterator;
import java.util.Objects;
import java.util.function.Consumer;

/**
 * A set that behaves as a {@link HashSet} of the same initial capacity given
 * the same operations, iteration order included, with its keys in flat
 * arrays instead of one node object per element (see {@link HashOrderTable}).
 * Once a bucket would become a tree bin, the set copies its elements into a
 * real {@link HashSet} and uses it from then on.
 * <p>
 * The methods {@link HashSet} inherits ({@code addAll}, {@code removeAll},
 * {@code retainAll}, {@code equals}, {@code hashCode}, {@code toString}) are
 * inherited here from the same classes.
 *
 * @param <E> type of the elements
 */
final class HashOrderSet<E> extends AbstractSet<E> implements Serializable {

    @Serial
    private static final long serialVersionUID = 1L;

    /**
     * The elements; replaced by {@link #readObject}, which rebuilds them.
     */
    private transient Keys<E> elements;

    /**
     * The real set once a bucket would become a tree bin; {@code null}
     * before.
     */
    private transient HashSet<E> fallback;

    /**
     * As {@link HashSet#HashSet(int)}.
     */
    HashOrderSet(int initialCapacity) {
        elements = new Keys<>(initialCapacity);
    }

    @Override
    public int size() {
        return fallback != null ? fallback.size() : elements.size;
    }

    @Override
    public boolean isEmpty() {
        return size() == 0;
    }

    @Override
    public boolean contains(Object o) {
        if (fallback != null) {
            return fallback.contains(o);
        }
        return elements.find(o, HashOrderTable.hash(o)) >= 0;
    }

    @Override
    public boolean add(E e) {
        if (fallback != null) {
            return fallback.add(e);
        }
        int hash = HashOrderTable.hash(e);
        if (elements.find(e, hash) >= 0) {
            return false;
        }
        if (elements.insert(e, hash) >= 0) {
            return true;
        }
        HashSet<E> set = new HashSet<>(elements.tableLength());
        set.addAll(this);
        elements.release();
        fallback = set;
        return set.add(e);
    }

    @Override
    public boolean remove(Object o) {
        if (fallback != null) {
            return fallback.remove(o);
        }
        return elements.remove(o, HashOrderTable.hash(o)) >= 0;
    }

    @Override
    public void clear() {
        if (fallback != null) {
            fallback.clear();
        } else {
            elements.clearKeys();
        }
    }

    @Override
    public @NonNull Iterator<E> iterator() {
        if (fallback != null) {
            return fallback.iterator();
        }
        return elements.new ElementIterator();
    }

    /**
     * As {@link HashSet}, which inherits {@link Iterable#forEach}: each
     * element in iteration order, failing fast as the iterator.
     */
    @Override
    public void forEach(Consumer<? super E> action) {
        Objects.requireNonNull(action);
        if (fallback != null) {
            fallback.forEach(action);
            return;
        }
        for (Keys<E>.ElementIterator it = elements.new ElementIterator(); it.hasNext(); ) {
            action.accept(it.next());
        }
    }

    /**
     * @serialData the number of elements (int), then each element in
     * iteration order. {@link HashSet} also writes its capacity and load
     * factor; its {@code readObject} ignores the capacity, and the load
     * factor here is always 0.75.
     */
    @Serial
    private void writeObject(ObjectOutputStream s) throws IOException {
        s.defaultWriteObject();
        s.writeInt(size());
        for (E e : this) {
            s.writeObject(e);
        }
    }

    /**
     * As {@link HashSet}'s {@code readObject}: a set of the initial capacity
     * it gives the backing map for the size, then each element added in the
     * stream's order. The buckets (and so the iteration order) are those of
     * the {@link HashSet} it would build, with the hashes the elements have
     * now, which an identity hash does not keep across the stream.
     */
    @Serial
    private void readObject(ObjectInputStream s) throws IOException, ClassNotFoundException {
        s.defaultReadObject();
        int size = s.readInt();
        if (size < 0) {
            throw new InvalidObjectException("Illegal size: " + size);
        }
        elements = new Keys<>(HashOrderTable.hashSetReadCapacity(size));
        fallback = null;
        for (int i = 0; i < size; ++i) {
            @SuppressWarnings("unchecked")
            E e = (E) s.readObject();
            add(e);
        }
    }

    /**
     * @return whether the elements moved into a real {@link HashSet}.
     */
    boolean isFallback() {
        return fallback != null;
    }

    /**
     * @return the bytes of the arrays with the given object alignment
     * ({@code 0} once the elements are in a real {@link HashSet}).
     */
    long arrayBytes(int alignment) {
        return fallback != null ? 0 : elements.tableBytes(alignment);
    }

    private static final class Keys<E> extends HashOrderTable<E> {

        private Keys(int initialCapacity) {
            super(initialCapacity);
        }

        @Override
        void growSlots(int length) {
        }

        @Override
        void clearSlots(int used) {
        }

        @Override
        void removeSlot(int slot) {
            remove(keys[slot], hashOf(slot));
        }

        private final class ElementIterator extends SlotIterator implements Iterator<E> {

            @Override
            @SuppressWarnings("unchecked")
            public E next() {
                return (E) keys[nextSlot()];
            }
        }
    }
}
