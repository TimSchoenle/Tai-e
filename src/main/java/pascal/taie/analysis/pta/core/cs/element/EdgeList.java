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

import java.util.Arrays;
import java.util.ConcurrentModificationException;
import java.util.Iterator;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Spliterator;
import java.util.function.Consumer;

/**
 * Add-only list of the stored call edges to a {@link CSMethod}. There are
 * millions of these lists, and together they hold hundreds of millions of
 * elements, so the array grows by an eighth (an {@link java.util.ArrayList}
 * by a half) and the object has no field beyond the array and the size. As
 * the list is add-only, the size also counts the modifications. Iteration,
 * forEach and the spliterator fail fast exactly where those of an
 * {@link java.util.ArrayList} do.
 * <p>
 * A list whose elements are added with an {@link EdgeChunks} (option
 * {@code call-edge-chunks}) keeps each full block of
 * {@value EdgeChunks#CHUNK} elements as a chunk shared with other lists,
 * which is never written again, and the rest in its own array.
 */
final class EdgeList {

    private static final int INITIAL_CAPACITY = 4;

    /**
     * The elements, or with {@link #chunks} those after the chunks; never
     * an array that a chunk is.
     */
    private Object[] slots = new Object[INITIAL_CAPACITY];

    private int size;

    /**
     * The shared chunks by number, followed by free places: all full blocks
     * of the elements. Null until the first one, and for good in a list that
     * grew beyond one block before its elements came with chunks.
     */
    private Object @Nullable [][] chunks;

    /**
     * Adds {@code e}; a block it fills becomes a chunk of {@code sharing},
     * an unshared one if a list with chunks is given none.
     */
    void add(Object e, @Nullable EdgeChunks sharing) {
        Object[][] full = chunks;
        if (full == null) {
            add(e);
            if (sharing != null && size == EdgeChunks.CHUNK) {
                chunks = new Object[][] {sharing.slots(slots)};
            }
            return;
        }
        slots[size & EdgeChunks.MASK] = e;
        ++size;
        if ((size & EdgeChunks.MASK) == 0) {
            int k = (size >>> EdgeChunks.SHIFT) - 1;
            if (k == full.length) {
                full = Arrays.copyOf(full, grownCapacity(k));
                chunks = full;
            }
            full[k] = sharing != null ? sharing.slots(slots)
                    : Arrays.copyOf(slots, EdgeChunks.CHUNK);
        }
    }

    /**
     * Adds {@code e} to a list without chunks.
     */
    void add(Object e) {
        if (chunks != null) {
            add(e, null);
            return;
        }
        if (size == slots.length) {
            slots = Arrays.copyOf(slots, grownCapacity(size));
        }
        slots[size++] = e;
    }

    /**
     * @return the next capacity after {@code capacity}: an eighth more,
     * rounded up to a multiple of four references, 16 bytes, up to the
     * length that every VM allocates; above that, one more.
     */
    private static int grownCapacity(int capacity) {
        long grown = (capacity + Math.max(1L, capacity >> 3) + 3) & ~3L;
        return Math.max(capacity + 1, (int) Math.min(grown, Integer.MAX_VALUE - 8));
    }

    /**
     * @return the element at {@code index}.
     * @throws IndexOutOfBoundsException if {@code index} is negative or not
     *                                   below {@link #size()}
     */
    Object get(int index) {
        Objects.checkIndex(index, size);
        return at(index);
    }

    /**
     * @return the element at {@code index}, which is below {@link #size()}.
     */
    private Object at(int index) {
        Object[][] full = chunks;
        if (full == null) {
            return slots[index];
        }
        int k = index >>> EdgeChunks.SHIFT;
        return (k < size >>> EdgeChunks.SHIFT ? full[k] : slots)[index & EdgeChunks.MASK];
    }

    int size() {
        return size;
    }

    /**
     * @return the length of the array, for tests of the growth.
     */
    int capacity() {
        return slots.length;
    }

    Iterator<Object> iterator() {
        return new Itr();
    }

    /**
     * Gives the elements to {@code action}; an element added meanwhile ends
     * the loop after the current element with a
     * {@link ConcurrentModificationException}.
     */
    void forEach(Consumer<? super Object> action) {
        int expectedSize = size;
        for (int i = 0; size == expectedSize && i < expectedSize; ++i) {
            action.accept(at(i));
        }
        if (size != expectedSize) {
            throw new ConcurrentModificationException();
        }
    }

    Spliterator<Object> spliterator() {
        return new Split(0, -1);
    }

    private final class Itr implements Iterator<Object> {

        private final int expectedSize = size;

        private int cursor;

        @Override
        public boolean hasNext() {
            return cursor != size;
        }

        @Override
        public Object next() {
            if (size != expectedSize) {
                throw new ConcurrentModificationException();
            }
            if (cursor >= size) {
                throw new NoSuchElementException();
            }
            return at(cursor++);
        }
    }

    /**
     * Late-binding: until first used, the spliterator over the whole list
     * has no {@link #fence} and no {@link #expectedSize}.
     */
    private final class Split implements Spliterator<Object> {

        private int index;

        /** One past the last index; -1 until bound. */
        private int fence;

        /** The list's size when bound. */
        private int expectedSize;

        private Split(int index, int fence) {
            this.index = index;
            this.fence = fence;
        }

        private int bind() {
            if (fence < 0) {
                expectedSize = size;
                fence = size;
            }
            return fence;
        }

        @Override
        public boolean tryAdvance(Consumer<? super Object> action) {
            int end = bind();
            if (index >= end) {
                return false;
            }
            action.accept(at(index++));
            checkUnchanged(expectedSize);
            return true;
        }

        @Override
        public void forEachRemaining(Consumer<? super Object> action) {
            // as in an ArrayList, this does not bind an unbound spliterator
            int end = fence < 0 ? size : fence;
            int expected = fence < 0 ? size : expectedSize;
            int i = index;
            index = end;
            for (; i < end; ++i) {
                action.accept(at(i));
            }
            checkUnchanged(expected);
        }

        private void checkUnchanged(int expected) {
            if (size != expected) {
                throw new ConcurrentModificationException();
            }
        }

        @Override
        public @Nullable Spliterator<Object> trySplit() {
            int end = bind();
            int mid = (index + end) >>> 1;
            if (index >= mid) {
                return null;
            }
            Split prefix = new Split(index, mid);
            prefix.expectedSize = expectedSize;
            index = mid;
            return prefix;
        }

        @Override
        public long estimateSize() {
            return bind() - index;
        }

        @Override
        public int characteristics() {
            return Spliterator.ORDERED | Spliterator.SIZED | Spliterator.SUBSIZED;
        }
    }
}
