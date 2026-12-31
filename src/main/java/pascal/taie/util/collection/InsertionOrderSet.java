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

import java.util.AbstractSet;
import java.util.Arrays;
import java.util.ConcurrentModificationException;
import java.util.Iterator;
import java.util.NoSuchElementException;
import java.util.Objects;

/**
 * Add-only set that iterates in the order of the first adds, as a
 * {@link java.util.LinkedHashSet} does, without a node per element: the
 * elements stand in one array in that order, and past {@link #SMALL_LIMIT}
 * elements an open-addressing table of their positions finds them.
 * Membership follows {@code equals}/{@code hashCode}. Elements cannot be
 * removed and must be non-null.
 */
public final class InsertionOrderSet<E> extends AbstractSet<E> {

    /**
     * Largest size searched linearly, without a table.
     */
    static final int SMALL_LIMIT = 8;

    private static final Object[] NO_ELEMENTS = {};

    private static final int[] NO_TABLE = {};

    /**
     * The elements in the order of their adds, then nulls.
     */
    private Object[] elements = NO_ELEMENTS;

    private int size;

    /**
     * Per slot the position of an element plus one, or 0 if the slot is
     * free; the length is a power of two. Linear probing.
     */
    private int[] table = NO_TABLE;

    @Override
    public boolean add(E e) {
        Objects.requireNonNull(e, "InsertionOrderSet does not permit null");
        int slot = -1;
        if (table.length == 0) {
            if (containsSmall(e)) {
                return false;
            }
            if (size == SMALL_LIMIT) {
                rebuildTable(SMALL_LIMIT * 4);
                slot = findSlot(e);
            }
        } else {
            slot = findSlot(e);
            if (table[slot] != 0) {
                return false;
            }
            if ((size + 1) * 3L > table.length * 2L) {
                rebuildTable(Math.multiplyExact(table.length, 2));
                slot = findSlot(e);
            }
        }
        if (size == elements.length) {
            elements = Arrays.copyOf(elements,
                    Math.addExact(size, Math.max(1, size >> 1)));
        }
        elements[size++] = e;
        if (slot >= 0) {
            table[slot] = size;
        }
        return true;
    }

    private boolean containsSmall(Object o) {
        for (int i = 0; i < size; ++i) {
            if (elements[i].equals(o)) {
                return true;
            }
        }
        return false;
    }

    private void rebuildTable(int capacity) {
        table = new int[capacity];
        for (int i = 0; i < size; ++i) {
            table[findSlot(elements[i])] = i + 1;
        }
    }

    /**
     * @return the slot of the element equal to {@code o}, or the free slot
     * where its position would be stored.
     */
    private int findSlot(Object o) {
        int hash = o.hashCode();
        int mask = table.length - 1;
        int slot = (hash ^ (hash >>> 16)) & mask;
        while (table[slot] != 0 && !elements[table[slot] - 1].equals(o)) {
            slot = (slot + 1) & mask;
        }
        return slot;
    }

    @Override
    public boolean contains(Object o) {
        if (o == null) {
            return false;
        }
        return table.length == 0 ? containsSmall(o) : table[findSlot(o)] != 0;
    }

    @Override
    public int size() {
        return size;
    }

    /**
     * @return an iterator that fails once an element was added after its
     * creation.
     */
    @Override
    public Iterator<E> iterator() {
        int expectedSize = size;
        return new Iterator<>() {

            private int next;

            @Override
            public boolean hasNext() {
                return next < expectedSize;
            }

            @Override
            @SuppressWarnings("unchecked")
            public E next() {
                if (size != expectedSize) {
                    throw new ConcurrentModificationException();
                }
                if (next >= expectedSize) {
                    throw new NoSuchElementException();
                }
                return (E) elements[next++];
            }
        };
    }
}
