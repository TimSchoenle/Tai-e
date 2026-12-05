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
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.EnumSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.util.Indexer;
import pascal.taie.util.SerializationUtils;

import java.io.Serializable;
import java.lang.management.ManagementFactory;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Deque;
import java.util.EnumSet;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.function.Supplier;
import java.util.stream.Collectors;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Sets whose bits a {@link BitSetInterner} shares give the same results as
 * sets that share nothing (a plain {@link IndexerBitSet}, the class the
 * exception analysis used before, and {@link BitSet}), and a change of one
 * reaches no other.
 */
public class CopyOnWriteIndexerBitSetTest {

    private static final IntIndexer INDEXER = new IntIndexer();

    private static Object sink;

    /**
     * The operations that change a set: each brings {@code set}, which holds
     * {1, 70, 200}, to other content.
     */
    private enum Change {
        ADD {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.add(2));
            }
        },
        ADD_NEW_WORD {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.add(5000));
            }
        },
        ADD_INDEX {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.addIndex(2));
            }
        },
        REMOVE {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.remove(70));
            }
        },
        ITERATOR_REMOVE {
            @Override
            void apply(GenericBitSet<Integer> set) {
                Iterator<Integer> it = set.iterator();
                assertEquals(1, it.next());
                it.remove();
                // the iterator goes on over the rest of the set
                assertEquals(70, it.next());
                assertEquals(200, it.next());
                assertFalse(it.hasNext());
            }
        },
        REMOVE_IF {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.removeIf(i -> i >= 70));
            }
        },
        ADD_ALL {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.addAll(plain(3, 70)));
            }
        },
        ADD_ALL_OF_A_LIST {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.addAll(List.of(3, 70)));
            }
        },
        ADD_ELEMENTS {
            @Override
            void apply(GenericBitSet<Integer> set) {
                // elements outside of [from, to) are not added
                set.addElements(new Object[]{9, 3, 70, 9}, 1, 3);
            }
        },
        ADD_ALL_OF_A_SMALL_HYBRID {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.addAll(Sets.newHybridSet(List.of(3, 70, 130))));
                assertTrue(set.containsAll(List.of(3, 130)));
            }
        },
        REMOVE_ALL {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.removeAll(plain(1, 2)));
            }
        },
        REMOVE_ALL_OF_A_LIST {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.removeAll(List.of(1, 2)));
            }
        },
        REMOVE_ALL_OF_ITSELF {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.removeAll(set));
            }
        },
        RETAIN_ALL {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.retainAll(plain(1)));
            }
        },
        RETAIN_ALL_OF_A_LIST {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertTrue(set.retainAll(List.of(1)));
            }
        },
        SET_TO {
            @Override
            void apply(GenericBitSet<Integer> set) {
                set.setTo(plain(4, 71));
            }
        },
        SET_TO_A_LIST {
            @Override
            void apply(GenericBitSet<Integer> set) {
                set.setTo(List.of(4, 71));
            }
        },
        CLEAR {
            @Override
            void apply(GenericBitSet<Integer> set) {
                set.clear();
            }
        },
        ADD_ALL_DIFF {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertEquals(List.of(5), new ArrayList<>(set.addAllDiff(plain(5, 70))));
            }
        },
        ADD_ALL_DIFF_OF_A_LIST {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertEquals(List.of(5), new ArrayList<>(set.addAllDiff(List.of(5, 70))));
            }
        },
        ADD_ALL_DIFF_INTO {
            @Override
            void apply(GenericBitSet<Integer> set) {
                SetEx<Integer> diff = set.addAllDiff(plain(5, 70), plain(9));
                assertEquals(List.of(5), new ArrayList<>(diff));
            }
        },
        BE_THE_DIFF {
            @Override
            void apply(GenericBitSet<Integer> set) {
                SetEx<Integer> diff = plain(1).addAllDiff(plain(1, 6), set);
                assertSame(set, diff);
                assertEquals(List.of(6), new ArrayList<>(diff));
            }
        },
        BE_THE_KNOWN_MEMO {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertEquals(0, plain(7, 70).updateMemoAndCountByIndex(set, plain(), i -> false));
            }
        },
        BE_THE_PASS_MEMO {
            @Override
            void apply(GenericBitSet<Integer> set) {
                assertEquals(2, plain(7, 70).updateMemoAndCountByIndex(plain(), set, i -> true));
            }
        };

        abstract void apply(GenericBitSet<Integer> set);
    }

    @ParameterizedTest
    @EnumSource(Change.class)
    void aChangeReachesNoOtherSet(Change change) {
        BitSetInterner interner = new BitSetInterner();
        CopyOnWriteIndexerBitSet<Integer> changed = cow(1, 70, 200);
        CopyOnWriteIndexerBitSet<Integer> other = cow(1, 70, 200);
        interner.intern(other);
        interner.intern(changed);
        assertSame(other.bits(), changed.bits());
        IndexerBitSet<Integer> expected = plain(1, 70, 200);
        change.apply(expected);
        assertNotEqualContent(expected);
        change.apply(changed);
        assertEquals(new ArrayList<>(expected), new ArrayList<>(changed));
        assertEquals(List.of(1, 70, 200), new ArrayList<>(other));
        assertFalse(changed.isShared(), "the changed set still counts as shared");
        // the table still holds the unchanged bits
        CopyOnWriteIndexerBitSet<Integer> later = cow(1, 70, 200);
        interner.intern(later);
        assertSame(other.bits(), later.bits());
    }

    /**
     * {@code addElements} adds the elements of every batch, and only those; an
     * empty range leaves the bits shared.
     */
    @ParameterizedTest
    @CsvSource({"0,1", "0,97", "32,1", "32,97", "33,1", "33,97", "65,1", "65,97"})
    void theElementsOfEveryBatchAreAdded(int count, int step) {
        Object[] elements = new Object[count + 2];
        Arrays.fill(elements, 9);
        for (int i = 0; i < count; ++i) {
            elements[i + 1] = 300 + i * step;
        }
        for (boolean sparse : new boolean[]{false, true}) {
            BitSetInterner interner = new BitSetInterner();
            CopyOnWriteIndexerBitSet<Integer> other = cow(1, 70);
            CopyOnWriteIndexerBitSet<Integer> set = new CopyOnWriteIndexerBitSet<>(INDEXER, sparse);
            set.addAll(List.of(1, 70));
            interner.intern(other);
            interner.intern(set);
            assertEquals(!sparse, set.isShared());
            IBitSet bits = set.bits();
            set.addElements(elements, 1, count + 1);
            List<Integer> expected = new ArrayList<>(List.of(1, 70));
            IntStream.range(0, count).forEach(i -> expected.add(300 + i * step));
            assertEquals(expected, new ArrayList<>(set));
            assertEquals(List.of(1, 70), new ArrayList<>(other));
            assertEquals(count == 0 && !sparse, set.isShared());
            assertEquals(count == 0 || sparse, set.bits() == bits);
        }
    }

    private static void assertNotEqualContent(Set<Integer> set) {
        assertFalse(List.of(1, 70, 200).equals(new ArrayList<>(set)), "the operation changes nothing");
    }

    /**
     * Random operations on sets that are interned now and then, each done on
     * a plain set and (the content) on a {@link BitSet}, too; after every
     * operation all sets are compared, so a write that reaches another set
     * is seen at once.
     */
    @ParameterizedTest
    @ValueSource(ints = {1, 2, 3, 4})
    void randomSharingMatchesThePlainSets(int seed) {
        Random random = new Random(seed);
        BitSetInterner interner = new BitSetInterner();
        int n = 6;
        List<CopyOnWriteIndexerBitSet<Integer>> sets = new ArrayList<>();
        List<IndexerBitSet<Integer>> plain = new ArrayList<>();
        List<BitSet> model = new ArrayList<>();
        for (int i = 0; i < n; ++i) {
            sets.add(cow());
            plain.add(plain());
            model.add(new BitSet());
        }
        for (int round = 0; round < 20_000; ++round) {
            int a = random.nextInt(n);
            int b = random.nextInt(n);
            int c = random.nextInt(n);
            // few elements, so that equal content is frequent
            int e = random.nextInt(4) * 63 + random.nextInt(2);
            GenericBitSet<Integer> set = sets.get(a);
            GenericBitSet<Integer> ref = plain.get(a);
            BitSet bits = model.get(a);
            BitSet argument = (BitSet) model.get(b).clone();
            switch (random.nextInt(13)) {
                case 0, 1 -> {
                    assertEquals(ref.add(e), set.add(e));
                    bits.set(e);
                }
                case 2 -> {
                    assertEquals(ref.remove(e), set.remove(e));
                    bits.clear(e);
                }
                case 3 -> {
                    assertEquals(ref.addAll(plain.get(b)), set.addAll(sets.get(b)));
                    bits.or(argument);
                }
                case 4 -> {
                    assertEquals(ref.removeAll(plain.get(b)), set.removeAll(sets.get(b)));
                    bits.andNot(argument);
                }
                case 5 -> {
                    assertEquals(ref.retainAll(plain.get(b)), set.retainAll(sets.get(b)));
                    bits.and(argument);
                }
                case 6 -> {
                    ref.setTo(plain.get(b));
                    set.setTo(sets.get(b));
                    bits.clear();
                    bits.or(argument);
                }
                case 7 -> {
                    assertEquals(new ArrayList<>(ref.addAllDiff(plain.get(b))),
                            new ArrayList<>(set.addAllDiff(sets.get(b))));
                    bits.or(argument);
                }
                case 8 -> {
                    if (c != a && c != b) {
                        // the third set receives the diff
                        BitSet diff = (BitSet) argument.clone();
                        diff.andNot(bits);
                        ref.addAllDiff(plain.get(b), plain.get(c));
                        set.addAllDiff(sets.get(b), sets.get(c));
                        if (a == b) {
                            diff.clear();
                        }
                        bits.or(argument);
                        model.set(c, diff);
                    }
                }
                case 9 -> {
                    Iterator<Integer> expected = ref.iterator();
                    Iterator<Integer> actual = set.iterator();
                    while (expected.hasNext()) {
                        int element = expected.next();
                        assertEquals(element, actual.next());
                        if (random.nextInt(3) == 0) {
                            expected.remove();
                            actual.remove();
                            bits.clear(element);
                        }
                    }
                    assertFalse(actual.hasNext());
                }
                case 10 -> {
                    if (a != b && a != c && b != c) {
                        int odd = random.nextInt(2);
                        assertEquals(ref.updateMemoAndCountByIndex(plain.get(b), plain.get(c),
                                        i -> i % 2 == odd),
                                set.updateMemoAndCountByIndex(sets.get(b), sets.get(c),
                                        i -> i % 2 == odd));
                        for (int i : ref) {
                            if (!model.get(b).get(i)) {
                                model.get(b).set(i);
                                if (i % 2 == odd) {
                                    model.get(c).set(i);
                                }
                            }
                        }
                    }
                }
                case 11 -> {
                    SetEx<Integer> copy = set.copy();
                    assertEquals(ref, copy);
                    copy.add(e + 1000);
                }
                default -> {
                    if (random.nextInt(50) == 0) {
                        ref.clear();
                        set.clear();
                        bits.clear();
                    }
                }
            }
            for (int i = 0; i < n; ++i) {
                if (random.nextInt(3) == 0) {
                    interner.intern(sets.get(i));
                }
                CopyOnWriteIndexerBitSet<Integer> actual = sets.get(i);
                IndexerBitSet<Integer> expected = plain.get(i);
                List<Integer> elements = new ArrayList<>(actual);
                assertEquals(model.get(i).stream().boxed().toList(), elements);
                assertEquals(new ArrayList<>(expected), elements);
                assertEquals(expected.hashCode(), actual.hashCode());
                assertEquals(expected.size(), actual.size());
                assertEquals(expected.isEmpty(), actual.isEmpty());
                assertEquals(expected.containsAll(plain.get(a)), actual.containsAll(sets.get(a)));
                assertEquals(expected.hasOverlapWith(plain.get(a)),
                        actual.hasOverlapWith(sets.get(a)));
                assertEquals(expected.indexLength(), actual.indexLength());
                assertEquals(expected.packedBytes(), actual.packedBytes());
            }
        }
        assertTrue(interner.hits() > 1000, "too little sharing: " + interner);
    }

    @Test
    void equalSetsShareTrimmedBitsAndAreCounted() {
        BitSetInterner interner = new BitSetInterner();
        CopyOnWriteIndexerBitSet<Integer> first = cow();
        for (int i = 0; i < 64 * 5; ++i) {
            first.add(i);
        }
        assertEquals(8 * 64, first.bits().size(), "the set has spare words");
        interner.intern(first);
        assertEquals(5 * 64, first.bits().size(), "the interned bits have spare words");
        CopyOnWriteIndexerBitSet<Integer> second = cow();
        second.addAll(first);
        assertNotSame(first.bits(), second.bits());
        interner.intern(second);
        assertSame(first.bits(), second.bits());
        assertEquals(1, interner.hits());
        assertEquals(1, interner.misses());
        interner.intern(second);
        assertEquals(1, interner.hits(), "an unchanged set counted again");
        assertEquals(1, interner.misses(), "an unchanged set counted again");
        assertEquals("2 interns: 1 hits (80 bytes), 1 misses, 0 replaced; copies on write:"
                + " 0 after a hit (0 bytes), 0 after a miss (0 bytes);"
                + " live saving at most 80 bytes; table 1/16384 slots with 80 bytes",
                interner.toString());
        IBitSet shared = first.bits();
        // the set that got the bits leaves them, then the one they came from
        interner.beforeChange(second);
        second.add(400);
        assertEquals(1, interner.hitCopies());
        interner.beforeChange(second);
        second.add(401);
        assertEquals(1, interner.hitCopies(), "an unshared set counted as a copy");
        interner.beforeChange(first);
        first.add(400);
        // the trimmed copy of five words doubles for the seventh
        assertEquals(10 * 64, second.bits().size());
        assertEquals(5 * 64, shared.size());
        interner.release();
        assertEquals("2 interns: 1 hits (80 bytes), 1 misses, 0 replaced; copies on write:"
                + " 1 after a hit (80 bytes), 1 after a miss (80 bytes);"
                + " live saving at most 0 bytes; table 0/16384 slots with 0 bytes",
                interner.toString());
        IBitSet own = first.bits();
        interner.intern(first);
        assertSame(own, first.bits());
        assertFalse(first.isShared(), "interned after the release");
        assertEquals(2, interner.hits() + interner.misses());
    }

    /**
     * Copying shared bits allocates the copy and nothing that it drops.
     */
    @Test
    void aCopyOnWriteAllocatesTheWordsOnce() {
        com.sun.management.ThreadMXBean bean =
                (com.sun.management.ThreadMXBean) ManagementFactory.getThreadMXBean();
        RegularBitSet bits = (RegularBitSet) IBitSet.of(1, 70);
        long expected = 0;
        long actual = 0;
        for (int warm = 0; warm < 3; ++warm) {
            expected = bytesPerCall(bean, () -> new RegularBitSet(128));
            actual = bytesPerCall(bean, () -> CopyOnWriteIndexerBitSet.trimmedCopy(bits));
        }
        assertEquals(expected, actual);
        // the copy a set makes when it leaves shared bits
        CopyOnWriteIndexerBitSet<Integer> set = cow(1, 70);
        for (int warm = 0; warm < 3; ++warm) {
            actual = bytesPerCall(bean, () -> {
                set.share(bits, true);
                return set.writableBits();
            });
        }
        assertEquals(expected, actual, "a copy on write allocates more than the copy");
        assertEquals(bits, CopyOnWriteIndexerBitSet.trimmedCopy(bits));
        RegularBitSet empty = CopyOnWriteIndexerBitSet.trimmedCopy(new RegularBitSet());
        assertTrue(empty.isEmpty());
        assertTrue(empty.set(3));
        assertTrue(empty.get(3));
    }

    @Test
    void setsOfEqualHashCodeGetDifferentBuckets() {
        RegularBitSet one = (RegularBitSet) IBitSet.of(1);
        RegularBitSet thirtyThree = (RegularBitSet) IBitSet.of(33);
        RegularBitSet sixtyFour = (RegularBitSet) IBitSet.of(64);
        assertEquals(one.hashCode(), thirtyThree.hashCode(), "they collided before");
        assertEquals(3, IntStream.of(BitSetInterner.bucketOf(one),
                BitSetInterner.bucketOf(thirtyThree),
                BitSetInterner.bucketOf(sixtyFour)).distinct().count());
        BitSetInterner interner = new BitSetInterner();
        for (int i = 0; i < 10; ++i) {
            interner.intern(cow(1));
            interner.intern(cow(33));
        }
        assertEquals(2, interner.misses());
        assertEquals(18, interner.hits());
        assertEquals(0, interner.replaced());
    }

    /**
     * The hash is that of a mix written out here, over the words of a
     * {@link BitSet}, and does not depend on the spare words; it depends on
     * the index of each word.
     */
    @Test
    void theHashIsThatOfTheWords() {
        Random random = new Random(64);
        for (int round = 0; round < 5000; ++round) {
            RegularBitSet bits = new RegularBitSet();
            BitSet model = new BitSet();
            for (int run = random.nextInt(6); run > 0; --run) {
                int from = random.nextInt(600);
                int to = from + 1 + random.nextInt(random.nextBoolean() ? 3 : 200);
                model.set(from, to);
                for (int i = from; i < to; ++i) {
                    bits.set(i);
                }
            }
            long expected = 0;
            long[] words = model.toLongArray();
            for (int i = 0; i < words.length; ++i) {
                if (words[i] != 0) {
                    long x = (expected ^ words[i]) * 0x9E3779B97F4A7C15L;
                    x = (x ^ (x >>> 29) ^ i) * 0xBF58476D1CE4E5B9L;
                    expected = x ^ (x >>> 32);
                }
            }
            assertEquals(expected, BitSetInterner.hash(bits));
            assertEquals(expected, BitSetInterner.hash(CopyOnWriteIndexerBitSet.trimmedCopy(bits)));
        }
        // one word at different indexes: without the index in the mix all
        // of these would have one hash
        assertEquals(200, IntStream.range(0, 200)
                .mapToLong(i -> BitSetInterner.hash((RegularBitSet) IBitSet.of(64 * i + 5)))
                .distinct().count());
    }

    /**
     * The word reader of {@link RegularBitSet} gives the words of the
     * content.
     */
    @Test
    void theWordReaderGivesTheWords() {
        Random random = new Random(7);
        RegularBitSet bits = new RegularBitSet();
        BitSet model = new BitSet();
        for (int round = 0; round < 500; ++round) {
            int bit = random.nextInt(700);
            if (random.nextInt(3) == 0) {
                bits.clear(bit);
                model.clear(bit);
            } else {
                bits.set(bit);
                model.set(bit);
            }
            long[] words = model.toLongArray();
            for (int i = 0; i < bits.size() / Long.SIZE; ++i) {
                assertEquals(i < words.length ? words[i] : 0, bits.word(i));
            }
        }
    }

    /**
     * Two bit sets of one bucket both stay; a third replaces the one used
     * longest ago.
     */
    @Test
    void aBucketKeepsTheTwoBitsUsedLast() {
        int bucket = BitSetInterner.bucketOf((RegularBitSet) IBitSet.of(1));
        List<Integer> same = new ArrayList<>();
        for (int i = 2; same.size() < 2; ++i) {
            assertTrue(i < 10_000_000, "no bit sets of one bucket found");
            if (BitSetInterner.bucketOf((RegularBitSet) IBitSet.of(i % 500, 500 + i / 500))
                    == bucket) {
                same.add(i);
            }
        }
        Supplier<CopyOnWriteIndexerBitSet<Integer>> a = () -> cow(1);
        Supplier<CopyOnWriteIndexerBitSet<Integer>> b =
                () -> cow(same.get(0) % 500, 500 + same.get(0) / 500);
        Supplier<CopyOnWriteIndexerBitSet<Integer>> c =
                () -> cow(same.get(1) % 500, 500 + same.get(1) / 500);
        BitSetInterner interner = new BitSetInterner();
        for (int i = 0; i < 10; ++i) {
            interner.intern(a.get());
            interner.intern(b.get());
        }
        assertEquals(18, interner.hits(), "alternating bits of one bucket do not hit");
        // a is now the one used last
        interner.intern(a.get());
        CopyOnWriteIndexerBitSet<Integer> third = c.get();
        interner.intern(third);
        assertEquals(c.get(), third);
        assertEquals(1, interner.replaced());
        interner.intern(a.get());
        assertEquals(20, interner.hits(), "the bits used last were replaced");
        interner.intern(b.get());
        assertEquals(20, interner.hits());
        assertEquals(2, interner.replaced());
        assertTrue(interner.toString().contains("table 2/16384 slots"), interner.toString());
    }

    /**
     * Every method of a set is either an operation of {@link Change} or was
     * reviewed as one that changes no set: a new method fails here until it
     * is put into one of the two.
     */
    @Test
    void everyMethodIsAReviewedReadOrATestedChange() {
        Map<String, Set<Change>> changes = Map.ofEntries(
                Map.entry("add(Object)", EnumSet.of(Change.ADD, Change.ADD_NEW_WORD)),
                Map.entry("addIndex(int)", EnumSet.of(Change.ADD_INDEX)),
                Map.entry("remove(Object)", EnumSet.of(Change.REMOVE)),
                Map.entry("iterator()", EnumSet.of(Change.ITERATOR_REMOVE)),
                Map.entry("removeIf(Predicate)", EnumSet.of(Change.REMOVE_IF)),
                Map.entry("addAll(Collection)",
                        EnumSet.of(Change.ADD_ALL, Change.ADD_ALL_OF_A_LIST,
                                Change.ADD_ALL_OF_A_SMALL_HYBRID)),
                Map.entry("addElements(Object[],int,int)", EnumSet.of(Change.ADD_ELEMENTS)),
                Map.entry("removeAll(Collection)", EnumSet.of(Change.REMOVE_ALL,
                        Change.REMOVE_ALL_OF_A_LIST, Change.REMOVE_ALL_OF_ITSELF)),
                Map.entry("retainAll(Collection)",
                        EnumSet.of(Change.RETAIN_ALL, Change.RETAIN_ALL_OF_A_LIST)),
                Map.entry("setTo(Collection)", EnumSet.of(Change.SET_TO, Change.SET_TO_A_LIST)),
                Map.entry("clear()", EnumSet.of(Change.CLEAR)),
                Map.entry("addAllDiff(Collection)",
                        EnumSet.of(Change.ADD_ALL_DIFF, Change.ADD_ALL_DIFF_OF_A_LIST)),
                Map.entry("addAllDiff(Collection,SetEx)",
                        EnumSet.of(Change.ADD_ALL_DIFF_INTO, Change.BE_THE_DIFF)),
                Map.entry("updateMemoAndCountByIndex(GenericBitSet,GenericBitSet,IntPredicate)",
                        EnumSet.of(Change.BE_THE_KNOWN_MEMO, Change.BE_THE_PASS_MEMO)));
        // writableBits is the guard itself
        Set<String> reads = Set.of("writableBits()",
                "contains(Object)", "containsAll(Collection)", "containsIndex(int)",
                "isEmpty()", "size()", "hashCode()", "equals(Object)", "toString()",
                "sameBits(GenericBitSet)", "isSparseWith(GenericBitSet)", "isSparse()",
                "unionSummary(GenericBitSet)", "addSummary(Collection)", "packedBytes()",
                "addShape(long[])", "addedBy(GenericBitSet)", "intersection(GenericBitSet)",
                "copy()", "newSet()", "forEachIntersection(GenericBitSet,Consumer)",
                "countIntersection(GenericBitSet)",
                "countIntersection(GenericBitSet,int[],int)", "elementOfIndex(int)",
                "indexLength()", "hasOverlapWith(Set)", "getContext()", "getIndex(Object)",
                "getElement(int)", "toArray()", "toArray(Object[])", "toArray(IntFunction)",
                "stream()", "parallelStream()", "spliterator()", "forEach(Consumer)");
        Set<String> methods = Sets.newOrderedSet();
        Deque<Class<?>> todo = new ArrayDeque<>(List.of(GenericBitSet.class, SetEx.class));
        while (!todo.isEmpty()) {
            Class<?> type = todo.poll();
            for (Method method : type.getDeclaredMethods()) {
                int modifiers = method.getModifiers();
                if (!Modifier.isPrivate(modifiers) && !Modifier.isStatic(modifiers)
                        && !method.isSynthetic()) {
                    methods.add(method.getName() + Arrays.stream(method.getParameterTypes())
                            .map(Class::getSimpleName)
                            .collect(Collectors.joining(",", "(", ")")));
                }
            }
            if (type.getSuperclass() != null && type.getSuperclass() != Object.class) {
                todo.add(type.getSuperclass());
            }
            todo.addAll(List.of(type.getInterfaces()));
        }
        Set<String> reviewed = Sets.newOrderedSet();
        reviewed.addAll(changes.keySet());
        reviewed.addAll(reads);
        assertEquals(reviewed, methods);
        Set<Change> tested = EnumSet.noneOf(Change.class);
        changes.values().forEach(tested::addAll);
        assertEquals(EnumSet.allOf(Change.class), tested);
    }

    @Test
    void plainAndSparseSetsAreLeftAlone() {
        BitSetInterner interner = new BitSetInterner();
        IndexerBitSet<Integer> plain = plain(1);
        interner.intern(plain);
        CopyOnWriteIndexerBitSet<Integer> sparse = new CopyOnWriteIndexerBitSet<>(INDEXER, true);
        sparse.add(1);
        IBitSet bits = sparse.bits();
        interner.intern(sparse);
        assertFalse(sparse.isShared());
        assertSame(bits, sparse.bits());
        assertEquals(0, interner.hits() + interner.misses());
    }

    @Test
    void derivedSetsHaveBitsOfTheirOwn() {
        BitSetInterner interner = new BitSetInterner();
        CopyOnWriteIndexerBitSet<Integer> set = cow(1, 70);
        interner.intern(set);
        SetEx<Integer> copy = set.copy();
        assertSame(IndexerBitSet.class, copy.getClass());
        copy.add(2);
        IndexerBitSet<Integer> target = plain(9);
        target.setTo(set);
        target.add(3);
        SetEx<Integer> diff = plain(1).addAllDiff(set);
        diff.add(4);
        assertEquals(List.of(1, 70), new ArrayList<>(set));
        assertTrue(set.isShared(), "reading ended the sharing");
    }

    @Test
    void aMemoThatIsTheInputOrTheOtherMemoIsStillRefused() {
        BitSetInterner interner = new BitSetInterner();
        CopyOnWriteIndexerBitSet<Integer> set = cow(1, 70);
        interner.intern(set);
        assertThrows(IllegalArgumentException.class,
                () -> set.updateMemoAndCountByIndex(set, plain(), i -> true));
        interner.intern(set);
        assertThrows(IllegalArgumentException.class,
                () -> set.updateMemoAndCountByIndex(plain(), set, i -> true));
        interner.intern(set);
        assertThrows(IllegalArgumentException.class,
                () -> plain(1).updateMemoAndCountByIndex(set, set, i -> true));
        assertEquals(List.of(1, 70), new ArrayList<>(set));
    }

    @Test
    void aSerializedCopyKeepsTheSharingRule() {
        BitSetInterner interner = new BitSetInterner();
        CopyOnWriteIndexerBitSet<Integer> first = cow(1, 70);
        CopyOnWriteIndexerBitSet<Integer> second = cow(1, 70);
        interner.intern(first);
        interner.intern(second);
        ArrayList<CopyOnWriteIndexerBitSet<Integer>> copies =
                SerializationUtils.serializedCopy(new ArrayList<>(List.of(first, second)));
        copies.get(0).add(2);
        assertEquals(List.of(1, 2, 70), new ArrayList<>(copies.get(0)));
        assertEquals(List.of(1, 70), new ArrayList<>(copies.get(1)));
    }

    /**
     * The flag of a set must not make the set object bigger.
     */
    @Test
    void theSetObjectIsAsBigAsThePlainOne() {
        com.sun.management.ThreadMXBean bean =
                (com.sun.management.ThreadMXBean) ManagementFactory.getThreadMXBean();
        long plain = 0;
        long cow = 0;
        for (int warm = 0; warm < 3; ++warm) {
            plain = bytesPerCall(bean, () -> new IndexerBitSet<>(INDEXER, false));
            cow = bytesPerCall(bean, () -> new CopyOnWriteIndexerBitSet<>(INDEXER, false));
        }
        assertNotNull(sink);
        assertTrue(plain > 0);
        assertEquals(plain, cow);
    }

    private static long bytesPerCall(com.sun.management.ThreadMXBean bean, Supplier<?> made) {
        int reps = 10_000;
        long before = bean.getCurrentThreadAllocatedBytes();
        for (int i = 0; i < reps; ++i) {
            sink = made.get();
        }
        return (bean.getCurrentThreadAllocatedBytes() - before) / reps;
    }

    private static CopyOnWriteIndexerBitSet<Integer> cow(int... elements) {
        CopyOnWriteIndexerBitSet<Integer> set = new CopyOnWriteIndexerBitSet<>(INDEXER, false);
        for (int e : elements) {
            set.add(e);
        }
        return set;
    }

    private static IndexerBitSet<Integer> plain(int... elements) {
        IndexerBitSet<Integer> set = new IndexerBitSet<>(INDEXER, false);
        for (int e : elements) {
            set.add(e);
        }
        return set;
    }

    /**
     * Numbers each integer by itself; all its instances are equal.
     */
    private static final class IntIndexer implements Indexer<Integer>, Serializable {

        @Override
        public int getIndex(Integer o) {
            return o;
        }

        @Override
        public Integer getObject(int index) {
            return index;
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof IntIndexer;
        }

        @Override
        public int hashCode() {
            return 31;
        }
    }
}
