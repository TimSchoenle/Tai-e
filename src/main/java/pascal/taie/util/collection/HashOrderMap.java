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
import java.util.AbstractCollection;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.Arrays;
import java.util.Collection;
import java.util.HashMap;
import java.util.Iterator;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;
import java.util.function.BiFunction;
import java.util.function.Function;

/**
 * A map that behaves as a {@link HashMap} of the same initial capacity given
 * the same operations, iteration order included, with its keys and values in
 * flat arrays instead of one node object per entry (see
 * {@link HashOrderTable}). Once a bucket would become a tree bin, the map
 * copies its entries into a real {@link HashMap} and uses it from then on.
 * <p>
 * {@link #compute}, {@link #computeIfAbsent} and {@link #merge} are not
 * supported: {@link HashMap} adds their new key at the head of its bucket,
 * not at the end. The other methods {@link HashMap} overrides behave as
 * there through {@link AbstractMap} and the {@link Map} defaults.
 * <p>
 * An entry of {@link #entrySet()} reads and writes the map while its key
 * stays in its slot. Unlike a {@link HashMap} node it does not follow its
 * key into a real map after the move, and an entry kept across the removal
 * and the re-adding of its key may see the new mapping.
 *
 * @param <K> type of the keys
 * @param <V> type of the values
 */
final class HashOrderMap<K, V> extends AbstractMap<K, V> implements Serializable {

    @Serial
    private static final long serialVersionUID = 1L;

    /**
     * The entries; replaced by {@link #readObject}, which rebuilds them.
     */
    private transient Entries<K, V> entries;

    /**
     * The real map once a bucket would become a tree bin; {@code null}
     * before.
     */
    private transient HashMap<K, V> fallback;

    /**
     * As {@link HashMap#HashMap(int)}.
     */
    HashOrderMap(int initialCapacity) {
        entries = new Entries<>(initialCapacity);
    }

    @Override
    public int size() {
        return fallback != null ? fallback.size() : entries.size;
    }

    @Override
    public boolean isEmpty() {
        return size() == 0;
    }

    @Override
    public boolean containsKey(Object key) {
        if (fallback != null) {
            return fallback.containsKey(key);
        }
        return entries.find(key, HashOrderTable.hash(key)) >= 0;
    }

    @Override
    public V get(Object key) {
        if (fallback != null) {
            return fallback.get(key);
        }
        int slot = entries.find(key, HashOrderTable.hash(key));
        return slot >= 0 ? entries.value(slot) : null;
    }

    @Override
    public V put(K key, V value) {
        if (fallback != null) {
            return fallback.put(key, value);
        }
        int hash = HashOrderTable.hash(key);
        int slot = entries.find(key, hash);
        if (slot >= 0) {
            V old = entries.value(slot);
            entries.values[slot] = value;
            return old;
        }
        slot = entries.insert(key, hash);
        if (slot >= 0) {
            entries.values[slot] = value;
            return null;
        }
        HashMap<K, V> map = new HashMap<>(entries.tableLength());
        for (Entries<K, V>.Slots it = entries.new Slots(); it.hasNext(); ) {
            int s = it.nextSlot();
            map.put(entries.key(s), entries.value(s));
        }
        entries.release();
        fallback = map;
        return map.put(key, value);
    }

    /**
     * As {@link HashMap#putAll}: the pre-sizing for the size of {@code m},
     * then each entry of {@code m} in its order.
     */
    @Override
    public void putAll(Map<? extends K, ? extends V> m) {
        if (fallback != null) {
            fallback.putAll(m);
            return;
        }
        entries.presize(m.size());
        for (Entry<? extends K, ? extends V> e : m.entrySet()) {
            put(e.getKey(), e.getValue());
        }
    }

    @Override
    public V remove(Object key) {
        if (fallback != null) {
            return fallback.remove(key);
        }
        int slot = entries.remove(key, HashOrderTable.hash(key));
        return slot >= 0 ? entries.takeValue(slot) : null;
    }

    @Override
    public void clear() {
        if (fallback != null) {
            fallback.clear();
        } else {
            entries.clearKeys();
        }
    }

    @Override
    public V computeIfAbsent(K key, Function<? super K, ? extends V> mappingFunction) {
        throw new UnsupportedOperationException("HashMap adds this key at the head of its bucket");
    }

    @Override
    public V compute(K key, BiFunction<? super K, ? super V, ? extends V> remappingFunction) {
        throw new UnsupportedOperationException("HashMap adds this key at the head of its bucket");
    }

    @Override
    public V merge(K key, V value, BiFunction<? super V, ? super V, ? extends V> remappingFunction) {
        throw new UnsupportedOperationException("HashMap adds this key at the head of its bucket");
    }

    @Override
    public boolean containsValue(Object value) {
        if (fallback != null) {
            return fallback.containsValue(value);
        }
        for (Entries<K, V>.Slots it = entries.new Slots(); it.hasNext(); ) {
            Object v = entries.value(it.nextSlot());
            if (v == value || (value != null && value.equals(v))) {
                return true;
            }
        }
        return false;
    }

    /**
     * Each mapping in iteration order. Unlike {@link HashMap#forEach}, which
     * finishes the loop and then fails, a structural change by
     * {@code action} fails at the next mapping, as the iterators do.
     */
    @Override
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action);
        if (fallback != null) {
            fallback.forEach(action);
            return;
        }
        for (Entries<K, V>.Slots it = entries.new Slots(); it.hasNext(); ) {
            int slot = it.nextSlot();
            action.accept(entries.key(slot), entries.value(slot));
        }
    }

    /**
     * @serialData the number of mappings (int), then each key and its value
     * in iteration order. {@link HashMap} also writes its load factor,
     * threshold and table length; its {@code readObject} ignores the last
     * two, and the load factor here is always 0.75.
     */
    @Serial
    private void writeObject(ObjectOutputStream s) throws IOException {
        s.defaultWriteObject();
        s.writeInt(size());
        if (fallback != null) {
            for (Entry<K, V> e : fallback.entrySet()) {
                s.writeObject(e.getKey());
                s.writeObject(e.getValue());
            }
        } else {
            for (Entries<K, V>.Slots it = entries.new Slots(); it.hasNext(); ) {
                int slot = it.nextSlot();
                s.writeObject(entries.key(slot));
                s.writeObject(entries.value(slot));
            }
        }
    }

    /**
     * As {@link HashMap}'s {@code readObject}: no mappings give a map of the
     * default capacity; otherwise the table length it creates for their
     * number, then each mapping put in the stream's order. The buckets (and
     * so the iteration order) are those of the {@link HashMap} it would
     * build, with the hashes the keys have now, which an identity hash does
     * not keep across the stream.
     */
    @Serial
    private void readObject(ObjectInputStream s) throws IOException, ClassNotFoundException {
        s.defaultReadObject();
        int mappings = s.readInt();
        if (mappings < 0) {
            throw new InvalidObjectException("Illegal mappings count: " + mappings);
        }
        entries = mappings == 0 ? new Entries<>()
                : new Entries<>(HashOrderTable.hashMapReadCapacity(mappings));
        fallback = null;
        for (int i = 0; i < mappings; ++i) {
            @SuppressWarnings("unchecked")
            K key = (K) s.readObject();
            @SuppressWarnings("unchecked")
            V value = (V) s.readObject();
            put(key, value);
        }
    }

    @Override
    public @NonNull Set<Entry<K, V>> entrySet() {
        return new EntrySet();
    }

    @Override
    public @NonNull Set<K> keySet() {
        return new KeySet();
    }

    @Override
    public @NonNull Collection<V> values() {
        return new Values();
    }

    private final class KeyIterator extends HashOrderTable<K>.SlotIterator implements Iterator<K> {

        private KeyIterator() {
            entries.super();
        }

        @Override
        public K next() {
            return entries.key(nextSlot());
        }
    }

    private final class ValueIterator extends HashOrderTable<K>.SlotIterator implements Iterator<V> {

        private ValueIterator() {
            entries.super();
        }

        @Override
        public V next() {
            return entries.value(nextSlot());
        }
    }

    private final class EntryIterator extends HashOrderTable<K>.SlotIterator
            implements Iterator<Entry<K, V>> {

        private EntryIterator() {
            entries.super();
        }

        @Override
        public Entry<K, V> next() {
            int slot = nextSlot();
            return new SlotEntry(slot, entries.key(slot), entries.value(slot));
        }
    }

    private final class KeySet extends AbstractSet<K> {

        @Override
        public @NonNull Iterator<K> iterator() {
            return fallback != null ? fallback.keySet().iterator() : new KeyIterator();
        }

        @Override
        public int size() {
            return HashOrderMap.this.size();
        }

        @Override
        public boolean contains(Object o) {
            return containsKey(o);
        }

        @Override
        public void clear() {
            HashOrderMap.this.clear();
        }
    }

    private final class Values extends AbstractCollection<V> {

        @Override
        public @NonNull Iterator<V> iterator() {
            return fallback != null ? fallback.values().iterator() : new ValueIterator();
        }

        @Override
        public int size() {
            return HashOrderMap.this.size();
        }

        @Override
        public boolean contains(Object o) {
            return containsValue(o);
        }

        @Override
        public void clear() {
            HashOrderMap.this.clear();
        }
    }

    /**
     * @return whether the entries moved into a real {@link HashMap}.
     */
    boolean isFallback() {
        return fallback != null;
    }

    /**
     * @return the bytes of the arrays with the given object alignment
     * ({@code 0} once the entries are in a real {@link HashMap}).
     */
    long arrayBytes(int alignment) {
        return fallback != null ? 0 : entries.tableBytes(alignment)
                + HashOrderTable.arrayBytes(entries.values.length, alignment);
    }

    private final class EntrySet extends AbstractSet<Entry<K, V>> {

        @Override
        public @NonNull Iterator<Entry<K, V>> iterator() {
            if (fallback != null) {
                return fallback.entrySet().iterator();
            }
            return new EntryIterator();
        }

        @Override
        public int size() {
            return HashOrderMap.this.size();
        }

        @Override
        public void clear() {
            HashOrderMap.this.clear();
        }

        /**
         * As {@link HashMap}'s entry set: the key is present with an equal
         * value.
         */
        @Override
        public boolean contains(Object o) {
            if (!(o instanceof Entry<?, ?> e)) {
                return false;
            }
            Object key = e.getKey();
            return containsKey(key) && Objects.equals(get(key), e.getValue());
        }
    }

    /**
     * An entry of the map that reads and writes its slot while its key
     * stays there.
     */
    private final class SlotEntry implements Entry<K, V> {

        private final int slot;

        private final K key;

        private V value;

        private SlotEntry(int slot, K key, V value) {
            this.slot = slot;
            this.key = key;
            this.value = value;
        }

        private boolean live() {
            return fallback == null && entries.keys[slot] == key;
        }

        @Override
        public K getKey() {
            return key;
        }

        @Override
        public V getValue() {
            if (live()) {
                value = entries.value(slot);
            }
            return value;
        }

        @Override
        public V setValue(V newValue) {
            V old = getValue();
            value = newValue;
            if (live()) {
                entries.values[slot] = newValue;
            }
            return old;
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof Entry<?, ?> e
                    && Objects.equals(key, e.getKey())
                    && Objects.equals(getValue(), e.getValue());
        }

        @Override
        public int hashCode() {
            return Objects.hashCode(key) ^ Objects.hashCode(getValue());
        }

        @Override
        public String toString() {
            return key + "=" + getValue();
        }
    }

    private static final class Entries<K, V> extends HashOrderTable<K> {

        /**
         * Per slot, its value.
         */
        private Object[] values = new Object[0];

        private Entries() {
        }

        private Entries(int initialCapacity) {
            super(initialCapacity);
        }

        @SuppressWarnings("unchecked")
        private K key(int slot) {
            return (K) keys[slot];
        }

        @SuppressWarnings("unchecked")
        private V value(int slot) {
            return (V) values[slot];
        }

        /**
         * @return the value of the freed {@code slot}, which is cleared.
         */
        private V takeValue(int slot) {
            V value = value(slot);
            values[slot] = null;
            return value;
        }

        @Override
        void growSlots(int length) {
            values = Arrays.copyOf(values, length);
        }

        @Override
        void clearSlots(int used) {
            Arrays.fill(values, 0, used, null);
        }

        @Override
        void removeSlot(int slot) {
            remove(keys[slot], hashOf(slot));
            values[slot] = null;
        }

        @Override
        void release() {
            super.release();
            values = new Object[0];
        }

        /**
         * The slots in iteration order, for loops of the map itself.
         */
        private final class Slots extends SlotIterator {
        }
    }
}
