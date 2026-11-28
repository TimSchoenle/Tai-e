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

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.ObjectInputStream;
import java.io.ObjectOutputStream;
import java.io.Serializable;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link HashOrderSet} and {@link HashOrderMap} through Java serialization
 * (as the world cache writes a {@code ClassHierarchyImpl}) against
 * {@link HashSet} and {@link HashMap} written to the same stream: keys whose
 * hash code changes across the trip (the identity hash of a new object),
 * after many removals and past the move into the real set or map. After the
 * trip both must iterate alike, find the same keys, and stay alike under
 * further operations (so the table length and threshold are those of the
 * JDK's {@code readObject}).
 */
class HashOrderSerializationTest {

    /**
     * A key with the identity hash code and identity equality of
     * {@link Object}, as a {@code JClass}: its copy after the trip has
     * another hash code.
     */
    private static final class IdKey implements Serializable {

        private final int id;

        private IdKey(int id) {
            this.id = id;
        }

        @Override
        public String toString() {
            return "k" + id;
        }
    }

    /**
     * A key with a chosen hash code, equal by its id.
     */
    private record Key(int id, int hash) implements Serializable {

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
     * Key kinds: identity hashes; three hash codes in one bucket (the move
     * into the real set or map before the trip and again while reading).
     */
    private static Object[] keys(int n, int kind) {
        Object[] keys = new Object[n];
        for (int i = 0; i < n; ++i) {
            keys[i] = kind == 0 ? new IdKey(i) : new Key(i, (i % 3) * 64);
        }
        return keys;
    }

    private static Object[] roundTrip(Object... objects)
            throws IOException, ClassNotFoundException {
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (ObjectOutputStream out = new ObjectOutputStream(bytes)) {
            out.writeObject(objects);
        }
        try (ObjectInputStream in = new ObjectInputStream(
                new ByteArrayInputStream(bytes.toByteArray()))) {
            return (Object[]) in.readObject();
        }
    }

    /**
     * Sizes, removed share and key kind of each case: empty, small, at a
     * resize, large with three quarters removed, and past the move.
     */
    private static final int[][] CASES = {
            {0, 0, 0}, {1, 0, 0}, {5, 0, 0}, {13, 0, 0}, {100, 0, 0},
            {2_000, 0, 0}, {2_000, 75, 0}, {300, 50, 0}, {60, 0, 1}, {60, 40, 1},
    };

    @ParameterizedTest
    @ValueSource(ints = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9})
    @SuppressWarnings("unchecked")
    void setReadsBackAsHashSet(int caseIndex) throws Exception {
        int[] c = CASES[caseIndex];
        Object[] keys = keys(c[0], c[2]);
        Random random = new Random(caseIndex);
        Set<Object> real = new HashSet<>(16);
        HashOrderSet<Object> emulated = new HashOrderSet<>(16);
        boolean[] live = new boolean[keys.length];
        for (int i = 0; i < keys.length; ++i) {
            real.add(keys[i]);
            emulated.add(keys[i]);
            live[i] = true;
        }
        for (int i = 0; i < keys.length; ++i) {
            if (random.nextInt(100) < c[1]) {
                real.remove(keys[i]);
                emulated.remove(keys[i]);
                live[i] = false;
            }
        }
        assertEquals(new ArrayList<>(real), new ArrayList<>(emulated));
        Object[] back = roundTrip(real, emulated, keys);
        Set<Object> realBack = (Set<Object>) back[0];
        Set<Object> emulatedBack = (Set<Object>) back[1];
        Object[] keysBack = (Object[]) back[2];
        assertEquals(new ArrayList<>(realBack), new ArrayList<>(emulatedBack));
        for (int i = 0; i < keysBack.length; ++i) {
            assertEquals(live[i], emulatedBack.contains(keysBack[i]), "key " + i);
            assertEquals(live[i], realBack.contains(keysBack[i]), "key " + i);
        }
        assertEquals(realBack.size(), emulatedBack.size());
        for (int step = 0; step < 400 && keysBack.length > 0; ++step) {
            Object k = keysBack[random.nextInt(keysBack.length)];
            int op = random.nextInt(100);
            if (op < 55) {
                assertEquals(realBack.add(k), emulatedBack.add(k));
            } else if (op < 90) {
                assertEquals(realBack.remove(k), emulatedBack.remove(k));
            } else {
                List<Object> bulk = new ArrayList<>();
                for (int i = random.nextInt(20); i > 0; --i) {
                    bulk.add(keysBack[random.nextInt(keysBack.length)]);
                }
                assertEquals(realBack.addAll(bulk), emulatedBack.addAll(bulk));
            }
            assertEquals(new ArrayList<>(realBack), new ArrayList<>(emulatedBack), "step " + step);
        }
        // new keys whose hashes pass the table length: the order shows it
        for (int i = 0; i < 40; ++i) {
            Key k = new Key(1_000 + i, i * 37);
            assertEquals(realBack.add(k), emulatedBack.add(k));
            assertEquals(new ArrayList<>(realBack), new ArrayList<>(emulatedBack), "new key " + i);
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9})
    @SuppressWarnings("unchecked")
    void mapReadsBackAsHashMap(int caseIndex) throws Exception {
        int[] c = CASES[caseIndex];
        Object[] keys = keys(c[0], c[2]);
        Random random = new Random(caseIndex);
        Map<Object, Integer> real = new HashMap<>(16);
        HashOrderMap<Object, Integer> emulated = new HashOrderMap<>(16);
        boolean[] live = new boolean[keys.length];
        for (int i = 0; i < keys.length; ++i) {
            real.put(keys[i], i);
            emulated.put(keys[i], i);
            live[i] = true;
        }
        for (int i = 0; i < keys.length; ++i) {
            if (random.nextInt(100) < c[1]) {
                real.remove(keys[i]);
                emulated.remove(keys[i]);
                live[i] = false;
            }
        }
        assertEquals(new ArrayList<>(real.entrySet()), new ArrayList<>(emulated.entrySet()));
        Object[] back = roundTrip(real, emulated, keys);
        Map<Object, Integer> realBack = (Map<Object, Integer>) back[0];
        Map<Object, Integer> emulatedBack = (Map<Object, Integer>) back[1];
        Object[] keysBack = (Object[]) back[2];
        assertEquals(new ArrayList<>(realBack.entrySet()),
                new ArrayList<>(emulatedBack.entrySet()));
        for (int i = 0; i < keysBack.length; ++i) {
            assertEquals(live[i] ? Integer.valueOf(i) : null, emulatedBack.get(keysBack[i]),
                    "key " + i);
            assertEquals(realBack.get(keysBack[i]), emulatedBack.get(keysBack[i]), "key " + i);
        }
        assertEquals(realBack.size(), emulatedBack.size());
        // a small putAll first: its pre-sizing tells an unset threshold
        // (no mappings read) from a set one
        Map<Object, Integer> first = new LinkedHashMap<>();
        first.put(new Key(-1, 1), -1);
        realBack.putAll(first);
        emulatedBack.putAll(first);
        for (int step = 0; step < 400 && keysBack.length > 0; ++step) {
            Object k = keysBack[random.nextInt(keysBack.length)];
            int op = random.nextInt(100);
            if (op < 55) {
                assertEquals(realBack.put(k, step), emulatedBack.put(k, step));
            } else if (op < 90) {
                assertEquals(realBack.remove(k), emulatedBack.remove(k));
            } else {
                Map<Object, Integer> bulk = new LinkedHashMap<>();
                for (int i = random.nextInt(20); i > 0; --i) {
                    bulk.put(keysBack[random.nextInt(keysBack.length)], i);
                }
                realBack.putAll(bulk);
                emulatedBack.putAll(bulk);
            }
            assertEquals(new ArrayList<>(realBack.entrySet()),
                    new ArrayList<>(emulatedBack.entrySet()), "step " + step);
        }
        // new keys whose hashes pass the table length: the order shows it
        for (int i = 0; i < 40; ++i) {
            Key k = new Key(1_000 + i, i * 37);
            assertEquals(realBack.put(k, i), emulatedBack.put(k, i));
            assertEquals(new ArrayList<>(realBack.entrySet()),
                    new ArrayList<>(emulatedBack.entrySet()), "new key " + i);
        }
    }

    /**
     * The world cache case: hybrid sets and maps in their large form with
     * identity-hashed keys find every key after the trip.
     */
    @Test
    @SuppressWarnings("unchecked")
    void hybridFormsFindIdentityKeysAfterTheTrip() throws Exception {
        Object[] keys = keys(500, 0);
        Set<Object> set = new HybridHashSet<>();
        Map<Object, Integer> map = new HybridHashMap<>();
        for (int i = 0; i < keys.length; ++i) {
            set.add(keys[i]);
            map.put(keys[i], i);
        }
        for (int i = 0; i < keys.length; i += 3) {
            set.remove(keys[i]);
            map.remove(keys[i]);
        }
        Object[] back = roundTrip(set, map, keys);
        Set<Object> setBack = (Set<Object>) back[0];
        Map<Object, Integer> mapBack = (Map<Object, Integer>) back[1];
        Object[] keysBack = (Object[]) back[2];
        assertEquals(set.size(), setBack.size());
        assertEquals(map.size(), mapBack.size());
        for (int i = 0; i < keysBack.length; ++i) {
            boolean live = i % 3 != 0;
            assertEquals(live, setBack.contains(keysBack[i]), "key " + i);
            assertEquals(live ? Integer.valueOf(i) : null, mapBack.get(keysBack[i]), "key " + i);
        }
        assertTrue(setBack.containsAll(mapBack.keySet()));
    }

    @Test
    void forEachVisitsInIterationOrder() {
        HashOrderSet<Object> set = new HashOrderSet<>(16);
        HashOrderMap<Object, Integer> map = new HashOrderMap<>(16);
        for (Object k : keys(200, 0)) {
            set.add(k);
            map.put(k, k.hashCode());
        }
        assertTrue(!set.isFallback() && !map.isFallback());
        assertForEachInOrder(set, map);
        for (Object k : keys(60, 1)) {
            set.add(k);
            map.put(k, k.hashCode());
        }
        assertTrue(set.isFallback() && map.isFallback());
        assertForEachInOrder(set, map);
    }

    private static void assertForEachInOrder(Set<Object> set, Map<Object, Integer> map) {
        List<Object> visited = new ArrayList<>();
        set.forEach(visited::add);
        assertEquals(new ArrayList<>(set), visited);
        List<Map.Entry<Object, Integer>> entries = new ArrayList<>();
        map.forEach((k, v) -> entries.add(Map.entry(k, v)));
        assertEquals(new ArrayList<>(map.entrySet()), entries);
    }
}
