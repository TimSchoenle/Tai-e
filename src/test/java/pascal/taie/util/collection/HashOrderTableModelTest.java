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

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link HashOrderSet} and {@link HashOrderMap} against {@link HashSet} and
 * {@link HashMap} of the same initial capacity: random operations (adds,
 * re-adds, removals, iterator removals, bulk adds, clears) on keys whose hash
 * codes collide in the low bits, differ only in the high bits (the spread)
 * or are equal (tree bins), with the iteration order compared after every
 * step; and the hybrid forms against hybrids whose large form is the JDK
 * one.
 */
class HashOrderTableModelTest {

    /**
     * A key with a chosen hash code, equal by its id.
     */
    private record Key(int id, int hash) {

        @Override
        public boolean equals(Object o) {
            return o instanceof Key k && k.id == id;
        }

        @Override
        public int hashCode() {
            return hash;
        }
    }

    /**
     * Hash code shapes: spread over the low bits, only high bits (equal
     * buckets without the spread), few distinct codes (long buckets and
     * tree bins).
     */
    private static int hashOf(int id, int shape, Random random) {
        return switch (shape) {
            case 0 -> random.nextInt();
            case 1 -> random.nextInt(64) << 16;
            case 2 -> random.nextInt(3) * 64;
            default -> random.nextInt(32) << random.nextInt(8);
        };
    }

    private static Key[] keys(int n, int shape, long seed) {
        Random random = new Random(seed);
        Key[] keys = new Key[n];
        for (int i = 0; i < n; ++i) {
            keys[i] = new Key(i, hashOf(i, shape, random));
        }
        return keys;
    }

    @ParameterizedTest
    @ValueSource(ints = {0, 1, 2, 3, 16, 17, 100})
    void setIteratesAsHashSet(int initialCapacity) {
        for (int shape = 0; shape < 4; ++shape) {
            for (long seed = 0; seed < 6; ++seed) {
                Key[] keys = keys(300, shape, seed);
                Random random = new Random(seed * 31 + shape);
                Set<Key> real = new HashSet<>(initialCapacity);
                Set<Key> emulated = new HashOrderSet<>(initialCapacity);
                for (int step = 0; step < 1500; ++step) {
                    Key k = keys[random.nextInt(keys.length)];
                    int op = random.nextInt(100);
                    String what = "shape " + shape + " seed " + seed + " step " + step;
                    if (op < 60) {
                        assertEquals(real.add(k), emulated.add(k), what);
                    } else if (op < 85) {
                        assertEquals(real.remove(k), emulated.remove(k), what);
                    } else if (op < 92) {
                        removeEvery(real.iterator(), emulated.iterator(), random.nextInt(5) + 2);
                    } else if (op < 99) {
                        List<Key> bulk = new ArrayList<>();
                        for (int i = random.nextInt(40); i > 0; --i) {
                            bulk.add(keys[random.nextInt(keys.length)]);
                        }
                        assertEquals(real.addAll(bulk), emulated.addAll(bulk), what);
                    } else {
                        real.clear();
                        emulated.clear();
                    }
                    assertEquals(real.contains(k), emulated.contains(k), what);
                    assertEquals(new ArrayList<>(real), new ArrayList<>(emulated), what);
                }
            }
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {0, 1, 2, 3, 16, 17, 100})
    void mapIteratesAsHashMap(int initialCapacity) {
        for (int shape = 0; shape < 4; ++shape) {
            for (long seed = 0; seed < 6; ++seed) {
                Key[] keys = keys(300, shape, seed);
                Random random = new Random(seed * 37 + shape);
                Map<Key, Integer> real = new HashMap<>(initialCapacity);
                Map<Key, Integer> emulated = new HashOrderMap<>(initialCapacity);
                for (int step = 0; step < 1500; ++step) {
                    Key k = keys[random.nextInt(keys.length)];
                    Integer v = random.nextInt(4) == 0 ? null : random.nextInt(1000);
                    int op = random.nextInt(100);
                    String what = "shape " + shape + " seed " + seed + " step " + step;
                    if (op < 55) {
                        assertEquals(real.put(k, v), emulated.put(k, v), what);
                    } else if (op < 78) {
                        assertEquals(real.remove(k), emulated.remove(k), what);
                    } else if (op < 84) {
                        removeEvery(real.keySet().iterator(), emulated.keySet().iterator(),
                                random.nextInt(5) + 2);
                    } else if (op < 88) {
                        removeEvery(real.values().iterator(), emulated.values().iterator(),
                                random.nextInt(5) + 2);
                    } else if (op < 92) {
                        Iterator<Map.Entry<Key, Integer>> r = real.entrySet().iterator();
                        Iterator<Map.Entry<Key, Integer>> e = emulated.entrySet().iterator();
                        while (r.hasNext()) {
                            Map.Entry<Key, Integer> re = r.next();
                            Map.Entry<Key, Integer> ee = e.next();
                            assertEquals(re, ee, what);
                            if (re.getKey().id() % 3 == 0) {
                                assertEquals(re.setValue(step), ee.setValue(step), what);
                            }
                        }
                        assertFalse(e.hasNext(), what);
                    } else if (op < 99) {
                        Map<Key, Integer> bulk = new LinkedHashMap<>();
                        for (int i = random.nextInt(60); i > 0; --i) {
                            bulk.put(keys[random.nextInt(keys.length)], i);
                        }
                        real.putAll(bulk);
                        emulated.putAll(bulk);
                    } else {
                        real.clear();
                        emulated.clear();
                    }
                    assertEquals(real.get(k), emulated.get(k), what);
                    assertEquals(real.containsKey(k), emulated.containsKey(k), what);
                    assertEquals(real.containsValue(v), emulated.containsValue(v), what);
                    assertEquals(new ArrayList<>(real.entrySet()),
                            new ArrayList<>(emulated.entrySet()), what);
                    assertEquals(real, emulated, what);
                }
            }
        }
    }

    /**
     * Removes every {@code n}-th element through both iterators, which must
     * yield the same elements.
     */
    private static <T> void removeEvery(Iterator<T> real, Iterator<T> emulated, int n) {
        int i = 0;
        while (real.hasNext()) {
            assertTrue(emulated.hasNext());
            assertEquals(real.next(), emulated.next());
            if (++i % n == 0) {
                real.remove();
                emulated.remove();
            }
        }
        assertFalse(emulated.hasNext());
    }

    @ParameterizedTest
    @ValueSource(ints = {16, 64, 256})
    void bucketOfEightKeysMovesIntoTheRealSet(int initialCapacity) {
        Set<Key> real = new HashSet<>(initialCapacity);
        HashOrderSet<Key> emulated = new HashOrderSet<>(initialCapacity);
        Random random = new Random(initialCapacity);
        for (int i = 0; i < 40; ++i) {
            // the other keys have even hash codes under 2^16 (unchanged by
            // the spread), never in the bucket of 5
            Key k = new Key(i, i % 4 == 0 ? 5 : 2 * random.nextInt(1 << 15));
            real.add(k);
            emulated.add(k);
            assertEquals(new ArrayList<>(real), new ArrayList<>(emulated), "key " + i);
            // the ninth key of hash 5 (key 32) is the first one into a bucket of eight
            assertEquals(i >= 32, emulated.isFallback(), "key " + i);
        }
    }

    @Test
    void bucketOfEightEntriesMovesIntoTheRealMap() {
        Map<Key, Integer> real = new HashMap<>(64);
        HashOrderMap<Key, Integer> emulated = new HashOrderMap<>(64);
        for (int i = 0; i < 30; ++i) {
            Key k = new Key(i, i % 3 == 0 ? 7 << 20 : i);
            real.put(k, i);
            emulated.put(k, i);
            assertEquals(new ArrayList<>(real.entrySet()), new ArrayList<>(emulated.entrySet()));
        }
        assertTrue(emulated.isFallback());
    }

    @Test
    void addWhileIteratingFailsFast() {
        HashOrderSet<Key> set = new HashOrderSet<>(16);
        set.add(new Key(1, 1));
        set.add(new Key(2, 2));
        Iterator<Key> it = set.iterator();
        it.next();
        set.add(new Key(3, 3));
        assertThrows(java.util.ConcurrentModificationException.class, it::next);
    }

    /**
     * A hybrid set whose large form is a {@link HashSet}, as before.
     */
    private static final class JdkHybridSet<E> extends AbstractHybridSet<E> {

        @Override
        protected Set<E> newLargeSet(int initialCapacity) {
            return new HashSet<>(initialCapacity);
        }

        @Override
        protected SetEx<E> newSet() {
            return new JdkHybridSet<>();
        }
    }

    /**
     * A hybrid map whose large form is a {@link HashMap}, as before.
     */
    private static final class JdkHybridMap<K, V> extends AbstractHybridMap<K, V> {

        @Override
        protected Map<K, V> newLargeMap(int initialCapacity) {
            return new HashMap<>(initialCapacity);
        }
    }

    @Test
    void hybridFormsIterateAsWithJdkLargeForms() {
        for (int shape = 0; shape < 4; ++shape) {
            for (long seed = 0; seed < 8; ++seed) {
                Key[] keys = keys(120, shape, seed);
                Random random = new Random(seed * 41 + shape);
                Set<Key> realSet = new JdkHybridSet<>();
                Set<Key> set = new HybridHashSet<>();
                Map<Key, Integer> realMap = new JdkHybridMap<>();
                Map<Key, Integer> map = new HybridHashMap<>();
                for (int step = 0; step < 600; ++step) {
                    Key k = keys[random.nextInt(keys.length)];
                    int op = random.nextInt(100);
                    if (op < 65) {
                        assertEquals(realSet.add(k), set.add(k));
                        assertEquals(realMap.put(k, step), map.put(k, step));
                    } else if (op < 90) {
                        assertEquals(realSet.remove(k), set.remove(k));
                        assertEquals(realMap.remove(k), map.remove(k));
                    } else {
                        List<Key> bulk = new ArrayList<>();
                        Map<Key, Integer> bulkMap = new LinkedHashMap<>();
                        for (int i = random.nextInt(30); i > 0; --i) {
                            Key b = keys[random.nextInt(keys.length)];
                            bulk.add(b);
                            bulkMap.put(b, i);
                        }
                        assertEquals(realSet.addAll(bulk), set.addAll(bulk));
                        realMap.putAll(bulkMap);
                        map.putAll(bulkMap);
                    }
                    String what = "shape " + shape + " seed " + seed + " step " + step;
                    assertEquals(new ArrayList<>(realSet), new ArrayList<>(set), what);
                    assertEquals(new ArrayList<>(realMap.entrySet()),
                            new ArrayList<>(map.entrySet()), what);
                }
            }
        }
    }

    /**
     * Bytes per element, with {@code ObjectAlignmentInBytes=16} and
     * compressed oops, of the arrays of a {@link HashOrderSet} and a
     * {@link HashOrderMap} against a {@link HashMap}: a 32-byte node (24
     * bytes of header, hash, key, value and next, padded to 16) per entry
     * plus its table.
     */
    @Test
    void flatArraysTakeLessThanHashMapNodes() {
        for (int n : new int[]{13, 100, 1_000, 10_000, 100_000}) {
            HashOrderSet<Integer> set = new HashOrderSet<>(16);
            HashOrderMap<Integer, Integer> map = new HashOrderMap<>(16);
            Map<Integer, Integer> real = new HashMap<>(16);
            for (int i = 0; i < n; ++i) {
                set.add(i * 7919);
                map.put(i * 7919, i);
                real.put(i * 7919, i);
            }
            int capacity = 16;
            while (capacity - (capacity >>> 2) < n) {
                capacity <<= 1;
            }
            double node = (32.0 * n + HashOrderTable.arrayBytes(capacity, 16)) / n;
            double perSet = (double) set.arrayBytes(16) / n;
            double perMap = (double) map.arrayBytes(16) / n;
            System.out.printf("[wb4] %d entries: HashMap %.1f B, HashOrderSet %.1f B,"
                    + " HashOrderMap %.1f B per entry%n", n, node, perSet, perMap);
            assertEquals(new ArrayList<>(real.keySet()), new ArrayList<>(set));
            assertTrue(perMap < node, perMap + " vs " + node);
            assertTrue(perSet < node * 0.7, perSet + " vs " + node);
        }
    }
}
