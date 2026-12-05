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

import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Checks the links of the layout of {@link SparseBitSet#toPacked()}: every
 * producer writes the same ones, and the walks that follow them answer what
 * a set of the same bits answers, for header counts around the multiples of
 * the stride.
 */
class SparseBitSetPackedLinkTest {

    private static final int STRIDE = 16;

    private static final int FAR_STRIDE = 256;

    private static final int[] GAPS = {1, 3, 60, 400};

    private static final int BLOCK_BITS = 1 << (SparseBitSet.SHIFT2 + SparseBitSet.SHIFT3);

    private static final int[] BLOCK_COUNTS = {
            0, 1, 2, 15, 16, 17, 18, 31, 32, 33, 47, 48, 49, 100, 129, 300,
            255, 256, 257, 511, 512, 513, 800};

    @Test
    void everyStrideHeaderLinksToTheNext() {
        Random random = new Random(1);
        for (int blocks : BLOCK_COUNTS) {
            for (int gap : new int[]{1, 3, 5, 60, 400}) {
                SparseBitSet set = randomSet(random, blocks, gap);
                assertLinks(blocks, set.toPacked());
                SparseBitSet packed = set.copy();
                packed.pack();
                assertArrayEquals(set.toPacked(), packed.toPacked(), "blocks " + blocks);
                assertEquals(set, SparseBitSet.ofPacked(set.toPacked()), "blocks " + blocks);
            }
        }
    }

    @Test
    void fullBlocksLinkTheFarthest() {
        // every block holds eight words: the longest links there are
        SparseBitSet set = new SparseBitSet();
        for (int bit = 0; bit < 40 * BLOCK_BITS; bit += 64) {
            set.set(bit);
        }
        long[] words = set.toPacked();
        assertLinks(40, words);
        assertEquals(STRIDE * 9, link(words[0]));
        assertEquals(set, SparseBitSet.ofPacked(words));
    }

    /**
     * Blocks whose last bit was cleared stay in the set but have no header:
     * the links do not count them.
     */
    @Test
    void emptiedBlocksAreNotCounted() {
        int blocks = 80;
        for (int every : new int[]{2, 3, 7}) {
            for (int kept = 0; kept < every; ++kept) {
                SparseBitSet emptied = new SparseBitSet();
                SparseBitSet expected = new SparseBitSet();
                int headers = 0;
                for (int block = 0; block < blocks; ++block) {
                    emptied.set(block * BLOCK_BITS);
                    if (block % every == kept) {
                        expected.set(block * BLOCK_BITS);
                        ++headers;
                    }
                }
                for (int block = 0; block < blocks; ++block) {
                    if (block % every != kept) {
                        emptied.clear(block * BLOCK_BITS);
                    }
                }
                String at = "every " + every + " kept " + kept;
                long[] words = emptied.toPacked();
                assertArrayEquals(expected.toPacked(), words, at);
                assertLinks(headers, words);
            }
        }
    }

    @Test
    void unionWritesTheLinksOfTheUnion() {
        int[] seen = new int[GAPS.length];
        for (int seed = 0; seed < 300; ++seed) {
            Random random = random(seed);
            int gap = GAPS[seed % GAPS.length];
            ++seen[seed % GAPS.length];
            SparseBitSet a = randomSet(random, blockCount(random), gap);
            SparseBitSet b = randomSet(random, blockCount(random), gap);
            SparseBitSet both = a.copy();
            both.or(b);
            long[] expected = both.toPacked();
            SparseBitSet bPacked = b.copy();
            bPacked.pack();
            SparseBitSet aPacked = a.copy();
            aPacked.pack();
            SparseBitSet.PackedSnapshot snapshot = aPacked.packedSnapshot();
            assertTrue(snapshot != null);
            String at = "seed " + seed;
            assertArrayEquals(expected, SparseBitSet.packedUnion(a.toPacked(), b), at);
            assertArrayEquals(expected, SparseBitSet.packedUnion(a.toPacked(), bPacked), at);
            assertArrayEquals(expected, SparseBitSet.packedUnion(a.toPacked(),
                    shuffled(random, bits(b))), at);
            assertArrayEquals(expected, SparseBitSet.packedUnion(snapshot, b), at);
            assertArrayEquals(expected, SparseBitSet.packedUnion(snapshot,
                    shuffled(random, bits(b))), at);
        }
        assertArrayEquals(new int[]{75, 75, 75, 75}, seen);
    }

    @Test
    void singleBitsAreFoundAtEveryHeader() {
        Random random = new Random(2);
        for (int blocks : BLOCK_COUNTS) {
            SparseBitSet set = randomSet(random, blocks, 3);
            long[] words = set.toPacked();
            int end = (3 * blocks + 2) * BLOCK_BITS;
            // each block, present or not, below, between and after the headers
            for (int first = 0; first < end; first += BLOCK_BITS) {
                int held = set.nextSetBit(first);
                if (held >= 0) {
                    assertTrue(SparseBitSet.packedContains(words, new int[]{held}));
                }
                int bit = first + random.nextInt(BLOCK_BITS);
                assertEquals(set.get(bit), SparseBitSet.packedContains(words, new int[]{bit}),
                        "blocks " + blocks + " bit " + bit);
            }
        }
    }

    @Test
    void walksFromAnyHeaderAnswerAsTheSets() {
        int contained = 0;
        int inPlace = 0;
        for (int seed = 0; seed < 600; ++seed) {
            Random random = random(seed);
            SparseBitSet set = randomSet(random, blockCount(random), gap(random));
            // a walk of a few blocks starts and lands at any header number,
            // one of half the set's bits goes on from most of them
            SparseBitSet other = new SparseBitSet();
            int[] held = bits(set);
            int few = held.length == 0 ? 0 : 1 + random.nextInt(6);
            int n = random.nextInt(4) == 0 ? held.length / 2 : few;
            for (int i = 0; i < n; ++i) {
                other.set(held[random.nextInt(held.length)]);
            }
            int kind = random.nextInt(3);
            if (kind == 1) {
                other.set(random.nextInt(400 * BLOCK_BITS));
            } else if (kind == 2 && held.length != 0) {
                // a bit of a non-zero word
                other.set(held[random.nextInt(held.length)] / 64 * 64 + random.nextInt(64));
            }
            boolean expected = set.contains(other);
            contained += expected ? 1 : 0;
            SparseBitSet otherPacked = other.copy();
            otherPacked.pack();
            long[] words = set.toPacked();
            String at = "seed " + seed;
            assertEquals(expected, SparseBitSet.packedContains(words, other), at);
            assertEquals(expected, SparseBitSet.packedContains(words, otherPacked), at);
            assertEquals(expected, SparseBitSet.packedContains(words,
                    shuffled(random, bits(other))), at);

            SparseBitSet union = set.copy();
            union.or(other);
            boolean fits = union.packedLength() == words.length;
            inPlace += fits ? 1 : 0;
            long[] byBits = words.clone();
            assertEquals(fits, SparseBitSet.packedOrInPlace(byBits,
                    shuffled(random, bits(other))), at);
            assertArrayEquals(fits ? union.toPacked() : words, byBits, at);
            long[] bySet = words.clone();
            assertEquals(fits, SparseBitSet.packedOrInPlace(bySet, other), at);
            assertArrayEquals(fits ? union.toPacked() : words, bySet, at);
        }
        assertTrue(contained > 100 && contained < 600, "contained: " + contained);
        assertTrue(inPlace > 100 && inPlace < 600, "in place: " + inPlace);
    }

    /**
     * Sets of 7 or 8 words a block and operands of half their bits, half
     * their blocks or every 20th block: long walks, resumed many times, with
     * the longest links. Compared with {@link BitSet}, and with arrays built
     * from its bits.
     */
    @Test
    void longWalksOverFullBlocksAnswerAsTheModel() {
        int contained = 0;
        int inPlace = 0;
        for (int seed = 0; seed < 180; ++seed) {
            Random random = random(seed);
            BitSet model = fullBlocks(random, 1 + blockCount(random), gap(random));
            BitSet other = new BitSet();
            int part = seed % 3;
            for (int block = 0; block * BLOCK_BITS < model.length(); ++block) {
                boolean taken = part == 0 || (part == 1 ? random.nextBoolean() : block % 20 == 0);
                for (int bit = model.nextSetBit(block * BLOCK_BITS);
                     taken && bit >= 0 && bit / BLOCK_BITS == block;
                     bit = model.nextSetBit(bit + 1)) {
                    if (part != 0 || random.nextBoolean()) {
                        other.set(bit);
                    }
                }
            }
            int[] held = model.stream().toArray();
            int kind = random.nextInt(3);
            if (kind == 1) {
                other.set(random.nextInt(model.length() + BLOCK_BITS));
            } else if (kind == 2) {
                // a bit of a non-zero word
                other.set(held[random.nextInt(held.length)] / 64 * 64 + random.nextInt(64));
            }
            BitSet missing = (BitSet) other.clone();
            missing.andNot(model);
            boolean expected = missing.isEmpty();
            contained += expected ? 1 : 0;
            BitSet union = (BitSet) model.clone();
            union.or(other);
            int[] otherBits = other.stream().toArray();
            int[] unionBits = union.stream().toArray();
            long[] before = linked(linkFree(held));
            long[] after = linked(linkFree(unionBits));
            boolean fits = before.length == after.length;
            inPlace += fits ? 1 : 0;

            String at = "seed " + seed;
            SparseBitSet set = set(held);
            SparseBitSet operand = set(otherBits);
            SparseBitSet operandPacked = operand.copy();
            operandPacked.pack();
            long[] words = set.toPacked();
            assertArrayEquals(before, words, at);
            assertEquals(Arrays.hashCode(linkFree(held)), SparseBitSet.toPackedHash(words), at);
            assertEquals(expected, SparseBitSet.packedContains(words, operand), at);
            assertEquals(expected, SparseBitSet.packedContains(words, operandPacked), at);
            assertEquals(expected, SparseBitSet.packedContains(words,
                    shuffled(random, otherBits)), at);

            assertArrayEquals(after, SparseBitSet.packedUnion(words, operand), at);
            assertArrayEquals(after, SparseBitSet.packedUnion(words, operandPacked), at);
            assertArrayEquals(after, SparseBitSet.packedUnion(words,
                    shuffled(random, otherBits)), at);
            assertArrayEquals(before, words, at + ": only read");

            for (SparseBitSet o : List.of(operand, operandPacked)) {
                long[] bySet = words.clone();
                assertEquals(fits, SparseBitSet.packedOrInPlace(bySet, o), at);
                assertArrayEquals(fits ? after : before, bySet, at);
            }
            long[] byBits = words.clone();
            assertEquals(fits, SparseBitSet.packedOrInPlace(byBits,
                    shuffled(random, otherBits)), at);
            assertArrayEquals(fits ? after : before, byBits, at);
            assertEquals(Arrays.hashCode(linkFree(fits ? unionBits : held)),
                    SparseBitSet.toPackedHash(byBits), at);
        }
        assertTrue(contained > 40 && contained < 140, "contained: " + contained);
        assertTrue(inPlace > 80 && inPlace < 180, "in place: " + inPlace);
    }

    /**
     * Header 1 is overwritten with a block index above the sought ones, so a
     * walk that visits it stops there: only a walk that takes the links of
     * headers 0 and 16 finds blocks 16 and 32.
     */
    @Test
    void walksTakeTheLinks() {
        SparseBitSet set = new SparseBitSet();
        for (int bit = 0; bit < 40 * BLOCK_BITS; bit += 64) {
            set.set(bit);
        }
        long[] words = set.toPacked();
        int blockLength = 1 + SparseBitSet.WORDS_PER_BLOCK;
        assertEquals(1L, words[blockLength] >>> Integer.SIZE);
        words[blockLength] = (1000L << Integer.SIZE) | (words[blockLength] & 0xFFFFFFFFL);
        // the walk without a link stops at the overwritten header
        assertEquals(false, SparseBitSet.packedContains(words, new int[]{BLOCK_BITS}));
        for (int block : new int[]{16, 32}) {
            String at = "block " + block;
            int bit = block * BLOCK_BITS;
            SparseBitSet one = new SparseBitSet();
            one.set(bit);
            assertTrue(SparseBitSet.packedContains(words, new int[]{bit}), at);
            assertTrue(SparseBitSet.packedContains(words, one), at);

            // bits 1 and 2 of the first word of the block
            int word = block * blockLength + 1;
            long[] byBits = words.clone();
            assertTrue(SparseBitSet.packedOrInPlace(byBits, new int[]{bit + 1}), at);
            long[] expected = words.clone();
            expected[word] |= 1L << 1;
            assertArrayEquals(expected, byBits, at);
            SparseBitSet other = new SparseBitSet();
            other.set(bit + 2);
            long[] bySet = words.clone();
            assertTrue(SparseBitSet.packedOrInPlace(bySet, other), at);
            expected = words.clone();
            expected[word] |= 1L << 2;
            assertArrayEquals(expected, bySet, at);
        }
    }

    @Test
    void fullBlocksLinkTheFarthestFar() {
        for (int blocks : new int[]{255, 256, 257, 512, 513, 4096, 4097}) {
            SparseBitSet set = fullSet(blocks);
            long[] words = set.toPacked();
            assertLinks(blocks, words);
            assertEquals(blocks > FAR_STRIDE ? FAR_STRIDE * 9 : 0, farLink(words[0]));
            int[] held = bits(set);
            assertArrayEquals(linked(linkFree(held)), words);
            assertEquals(Arrays.hashCode(linkFree(held)), SparseBitSet.toPackedHash(words));
            assertEquals(set, SparseBitSet.ofPacked(words));
        }
    }

    /**
     * Header 32, where every walk along the links alone must pass, holds a
     * block index above the sought ones: only a walk that takes the far link
     * of header 0 goes on.
     */
    @Test
    void walksTakeTheFarLinks() {
        long[] words = fullSet(600).toPacked();
        overwriteBlock(words, 32);
        for (int block : new int[]{256, 257, 300, 511}) {
            String at = "block " + block;
            int bit = block * BLOCK_BITS;
            SparseBitSet other = new SparseBitSet();
            other.set(bit);
            other.set(bit + 1);
            assertEquals(false, SparseBitSet.packedContains(words, other), at);
            assertTrue(SparseBitSet.packedContains(words, new int[]{bit}), at);
            long[] inPlace = words.clone();
            assertTrue(SparseBitSet.packedOrInPlace(inPlace, other), at);
            assertTrue(SparseBitSet.packedContains(inPlace, other), at);
            assertArrayEquals(inPlace, SparseBitSet.packedUnion(words, other), at);
        }
        // not past a far link to a later block
        assertTrue(SparseBitSet.packedContains(fullSet(600).toPacked(),
                new int[]{255 * BLOCK_BITS}));
    }

    /**
     * The headers after the first one found hold a block index above the
     * sought ones: only a reader that takes the links of the headers it
     * passed finds the second one.
     */
    @Test
    void readerResumesAtTheLinksItPassed() {
        long[] words = fullSet(600).toPacked();
        overwriteBlock(words, 21);
        assertReads(words, 20, 32);
        assertReads(words, 20, 40);
        // nor may it walk along the links to the second one
        overwriteBlock(words, 48);
        assertReads(words, 20, 256);
        assertReads(words, 20, 300);
        // from a linked header itself, and from the one before it
        long[] linked = fullSet(600).toPacked();
        overwriteBlock(linked, 17);
        assertReads(linked, 16, 32);
        assertReads(linked, 15, 40);
        assertReads(linked, 16, 300);
    }

    /**
     * Block 15 of full blocks lies 135 words after the linked header before
     * it. A reader that keeps less of that distance takes a word of a block
     * for that header: here each word reads as a link to a low block.
     */
    @Test
    void readerKeepsTheWholeDistanceToTheLink() {
        SparseBitSet set = new SparseBitSet();
        for (int word = 0; word < 100 * SparseBitSet.WORDS_PER_BLOCK; ++word) {
            for (int b = 8; b < 16; ++b) {
                set.set(word * 64 + b);
            }
        }
        long[] words = set.toPacked();
        int[] bits = {15 * BLOCK_BITS + 8, 40 * BLOCK_BITS + 8};
        assertTrue(SparseBitSet.packedContains(words, set(bits)));
        SparseBitSet packed = set(bits);
        packed.pack();
        assertTrue(SparseBitSet.packedContains(words, packed));
        assertTrue(SparseBitSet.packedContains(words, bits));
    }

    /**
     * Against {@link BitSet}: single bits, sets and packed sets, unions and
     * changes in place, for header counts around the far links.
     */
    @Test
    void longArraysAnswerAsTheModel() {
        int contained = 0;
        int grown = 0;
        // of each gap, and of each kind of set
        int[] seen = new int[4];
        int[] counts = {15, 16, 17, 255, 256, 257, 271, 272, 273, 511, 512, 513, 1100, 4096};
        for (int seed = 0; seed < 280; ++seed) {
            Random random = random(seed);
            int round = seed / counts.length;
            int blocks = counts[seed % counts.length];
            int gap = round % 2 == 0 ? 1 : 3;
            boolean full = round / 2 % 2 == 0;
            ++seen[gap / 2];
            ++seen[full ? 2 : 3];
            BitSet model = full
                    ? fullBlocks(random, blocks, gap)
                    : modelOf(randomSet(random, blocks, gap));
            int[] held = model.stream().toArray();
            BitSet other = new BitSet();
            int tested = new int[]{1, 2, 8, 40, 600}[random.nextInt(5)];
            for (int i = 0; i < tested; ++i) {
                other.set(held[random.nextInt(held.length)]);
            }
            switch (random.nextInt(4)) {
                case 0 -> other.set(random.nextInt(model.length() + BLOCK_BITS));
                case 1 -> other.set(held[random.nextInt(held.length)] / 64 * 64
                        + random.nextInt(64));
                // after the last block: the stride may become complete
                case 2 -> other.set((model.length() / BLOCK_BITS + 1) * BLOCK_BITS);
                default -> {
                    // a subset
                }
            }
            BitSet missing = (BitSet) other.clone();
            missing.andNot(model);
            contained += missing.isEmpty() ? 1 : 0;
            BitSet union = (BitSet) model.clone();
            union.or(other);
            long[] before = linked(linkFree(held));
            long[] after = linked(linkFree(union.stream().toArray()));
            boolean fits = before.length == after.length;
            grown += fits ? 0 : 1;

            String at = "seed " + seed;
            int[] otherBits = other.stream().toArray();
            SparseBitSet operand = set(otherBits);
            SparseBitSet operandPacked = operand.copy();
            operandPacked.pack();
            SparseBitSet stored = set(held);
            long[] words = stored.toPacked();
            assertArrayEquals(before, words, at);
            stored.pack();
            assertArrayEquals(before, stored.toPacked(), at);
            assertArrayEquals(after,
                    SparseBitSet.packedUnion(stored.packedSnapshot(), operand), at);
            for (SparseBitSet o : List.of(operand, operandPacked)) {
                assertEquals(missing.isEmpty(), SparseBitSet.packedContains(words, o), at);
                long[] made = SparseBitSet.packedUnion(words, o);
                assertArrayEquals(after, made, at);
                assertEquals(Arrays.hashCode(linkFree(union.stream().toArray())),
                        SparseBitSet.toPackedHash(made), at);
                long[] inPlace = words.clone();
                assertEquals(fits, SparseBitSet.packedOrInPlace(inPlace, o), at);
                assertArrayEquals(fits ? after : before, inPlace, at);
            }
            assertEquals(missing.isEmpty(), SparseBitSet.packedContains(words,
                    shuffled(random, otherBits)), at);
            assertArrayEquals(after, SparseBitSet.packedUnion(words,
                    shuffled(random, otherBits)), at);
            assertArrayEquals(before, words, at + ": only read");
        }
        assertArrayEquals(new int[]{140, 140, 140, 140}, seen);
        assertTrue(contained > 40 && contained < 260, "contained: " + contained);
        assertTrue(grown > 60 && grown < 260, "grown: " + grown);
    }

    /** An array grown union by union, each block once, in random order. */
    @Test
    void unionsOfUnionsKeepTheLinks() {
        for (int blocks : new int[]{257, 513, 700}) {
            Random random = new Random(blocks);
            int[] order = new int[blocks];
            for (int i = 0; i < blocks; ++i) {
                order[i] = i * BLOCK_BITS + 64 * random.nextInt(8);
            }
            order = shuffled(random, order);
            long[] words = {};
            BitSet model = new BitSet();
            for (int bit : order) {
                words = SparseBitSet.packedUnion(words, new int[]{bit});
                model.set(bit);
                assertArrayEquals(linked(linkFree(model.stream().toArray())), words,
                        "blocks " + model.cardinality());
            }
        }
    }

    private static BitSet modelOf(SparseBitSet set) {
        BitSet model = new BitSet();
        for (int bit : bits(set)) {
            model.set(bit);
        }
        return model;
    }

    /** One bit in each word of {@code blocks} blocks. */
    private static SparseBitSet fullSet(int blocks) {
        SparseBitSet set = new SparseBitSet();
        for (int bit = 0; bit < blocks * BLOCK_BITS; bit += 64) {
            set.set(bit);
        }
        return set;
    }

    /** Gives a block of a {@link #fullSet} a block index above all others. */
    private static void overwriteBlock(long[] words, int block) {
        int header = block * (1 + SparseBitSet.WORDS_PER_BLOCK);
        assertEquals(block, (int) (words[header] >>> Integer.SIZE));
        words[header] = (1000L << Integer.SIZE) | (words[header] & 0xFFFFFFFFL);
    }

    private static void assertReads(long[] words, int first, int second) {
        String at = "blocks " + first + ", " + second;
        int[] bits = {first * BLOCK_BITS, second * BLOCK_BITS};
        assertTrue(SparseBitSet.packedContains(words, set(bits)), at);
        SparseBitSet packed = set(bits);
        packed.pack();
        assertTrue(SparseBitSet.packedContains(words, packed), at);
        assertTrue(SparseBitSet.packedContains(words, bits), at);
    }

    /** 33 blocks up to the highest block index there is. */
    @Test
    void linksReachTheHighestBlock() {
        int lastBlock = Integer.MAX_VALUE >>> (SparseBitSet.SHIFT2 + SparseBitSet.SHIFT3);
        int firstBlock = lastBlock - 32;
        int[] bits = new int[33];
        SparseBitSet even = new SparseBitSet();
        SparseBitSet odd = new SparseBitSet();
        SparseBitSet all = new SparseBitSet();
        for (int i = 0; i < bits.length; ++i) {
            // in the last block the highest index a set takes
            bits[i] = (firstBlock + i) * BLOCK_BITS + BLOCK_BITS - 2;
            (i % 2 == 0 ? even : odd).set(bits[i]);
            all.set(bits[i]);
        }
        assertEquals(Integer.MAX_VALUE - 1, bits[32]);
        long[] words = all.toPacked();
        assertLinks(33, words);
        assertEquals(lastBlock, (int) (words[words.length - 2] >>> Integer.SIZE));
        assertArrayEquals(words, SparseBitSet.ofPacked(words).toPacked());
        assertArrayEquals(words, SparseBitSet.packedUnion(even.toPacked(), odd));
        assertArrayEquals(words, SparseBitSet.packedUnion(odd.toPacked(), even));
        SparseBitSet allPacked = all.copy();
        allPacked.pack();
        assertArrayEquals(words, allPacked.toPacked());
        assertEquals(Arrays.hashCode(linkFree(bits)), SparseBitSet.toPackedHash(words));
        assertTrue(SparseBitSet.packedContains(words, all));
        assertTrue(SparseBitSet.packedContains(words, allPacked));
        assertTrue(SparseBitSet.packedContains(words, bits.clone()));
        // the bit below each one lies in the same word
        BitSet grown = new BitSet();
        int[] below = new int[bits.length];
        for (int i = 0; i < bits.length; ++i) {
            below[i] = bits[i] - 1;
            grown.set(below[i] - firstBlock * BLOCK_BITS);
            grown.set(bits[i] - firstBlock * BLOCK_BITS);
        }
        int[] grownBits = grown.stream().map(bit -> bit + firstBlock * BLOCK_BITS).toArray();
        long[] expected = linked(linkFree(grownBits));
        long[] byBits = words.clone();
        assertTrue(SparseBitSet.packedOrInPlace(byBits, below.clone()));
        assertArrayEquals(expected, byBits);
        assertEquals(Arrays.hashCode(linkFree(grownBits)), SparseBitSet.toPackedHash(byBits));
        long[] bySet = words.clone();
        assertTrue(SparseBitSet.packedOrInPlace(bySet, set(below)));
        assertArrayEquals(expected, bySet);
        for (int bit : bits) {
            String at = "bit " + bit;
            assertTrue(SparseBitSet.packedContains(words, new int[]{bit}), at);
            assertEquals(false, SparseBitSet.packedContains(words, new int[]{bit - 1}), at);
        }
    }

    /** 513 blocks up to the highest block index there is: two far links. */
    @Test
    void farLinksReachTheHighestBlock() {
        int lastBlock = Integer.MAX_VALUE >>> (SparseBitSet.SHIFT2 + SparseBitSet.SHIFT3);
        int[] bits = new int[513];
        SparseBitSet even = new SparseBitSet();
        SparseBitSet odd = new SparseBitSet();
        for (int i = 0; i < bits.length; ++i) {
            bits[i] = (lastBlock - 512 + i) * BLOCK_BITS + BLOCK_BITS - 2;
            (i % 2 == 0 ? even : odd).set(bits[i]);
        }
        long[] words = set(bits).toPacked();
        assertLinks(513, words);
        assertEquals(512, farLink(words[0]));
        assertEquals(512, farLink(words[512]));
        assertArrayEquals(linked(linkFree(bits)), words);
        assertEquals(Arrays.hashCode(linkFree(bits)), SparseBitSet.toPackedHash(words));
        assertArrayEquals(words, SparseBitSet.packedUnion(even.toPacked(), odd));
        assertArrayEquals(words, SparseBitSet.packedUnion(odd.toPacked(), even));
        for (int i : new int[]{0, 1, 255, 256, 257, 511, 512}) {
            assertTrue(SparseBitSet.packedContains(words, new int[]{bits[i]}), "block " + i);
            assertTrue(SparseBitSet.packedContains(words, new int[]{bits[0], bits[i]}));
            assertEquals(false, SparseBitSet.packedContains(words, new int[]{bits[i] - 1}));
            assertTrue(SparseBitSet.packedOrInPlace(words.clone(), new int[]{bits[i] - 1}));
        }
    }

    /** Against an array built from the bits, which has no links. */
    @Test
    void hashLeavesOutTheLinks() {
        int differ = 0;
        for (int seed = 0; seed < 600; ++seed) {
            Random random = random(seed);
            SparseBitSet set = randomSet(random, blockCount(random), 3);
            long[] words = set.toPacked();
            long[] linkFree = linkFree(bits(set));
            String at = "seed " + seed;
            assertEquals(Arrays.hashCode(linkFree), SparseBitSet.toPackedHash(words), at);
            if (Arrays.hashCode(words) != Arrays.hashCode(linkFree)) {
                ++differ;
            }
            // the words of a union, then merged into in place
            SparseBitSet other = randomSet(random, blockCount(random), 3);
            long[] union = SparseBitSet.packedUnion(words, other);
            set.or(other);
            int[] held = bits(set);
            assertEquals(Arrays.hashCode(linkFree(held)), SparseBitSet.toPackedHash(union), at);
            if (held.length != 0) {
                int bit = held[random.nextInt(held.length)] / 64 * 64 + random.nextInt(64);
                assertTrue(SparseBitSet.packedOrInPlace(union, new int[]{bit}), at);
                set.set(bit);
                assertEquals(Arrays.hashCode(linkFree(bits(set))),
                        SparseBitSet.toPackedHash(union), at);
            }
        }
        // the links do change the plain hash
        assertTrue(differ > 200, "differ: " + differ);
    }

    private static long[] linkFree(int[] sortedBits) {
        List<Long> packed = new ArrayList<>();
        int i = 0;
        while (i < sortedBits.length) {
            int block = sortedBits[i] / BLOCK_BITS;
            long[] words = new long[SparseBitSet.WORDS_PER_BLOCK];
            for (; i < sortedBits.length && sortedBits[i] / BLOCK_BITS == block; ++i) {
                words[sortedBits[i] % BLOCK_BITS / 64] |= 1L << (sortedBits[i] % 64);
            }
            int header = packed.size();
            packed.add(0L);
            long mask = 0;
            for (int w = 0; w < words.length; ++w) {
                if (words[w] != 0) {
                    mask |= 1L << w;
                    packed.add(words[w]);
                }
            }
            packed.set(header, ((long) block << Integer.SIZE) | mask);
        }
        return packed.stream().mapToLong(Long::longValue).toArray();
    }

    /** The words of {@link #linkFree} with their links. */
    private static long[] linked(long[] linkFree) {
        List<Integer> headers = new ArrayList<>();
        for (int at = 0; at < linkFree.length; at += 1 + Long.bitCount(linkFree[at] & 0xFF)) {
            headers.add(at);
        }
        long[] words = linkFree.clone();
        for (int h = 0; h + STRIDE < headers.size(); h += STRIDE) {
            int at = headers.get(h);
            words[at] |= (long) (headers.get(h + STRIDE) - at) << 8;
            if (h % FAR_STRIDE == 0 && h + FAR_STRIDE < headers.size()) {
                words[at] |= (long) (headers.get(h + FAR_STRIDE) - at) << 16;
            }
        }
        return words;
    }

    /** Bits of blocks {@code 1..gap} apart, each with 7 or 8 non-zero words. */
    private static BitSet fullBlocks(Random random, int blocks, int gap) {
        BitSet bits = new BitSet();
        int block = -1;
        for (int i = 0; i < blocks; ++i) {
            block += 1 + random.nextInt(gap);
            int empty = random.nextInt(2 * SparseBitSet.WORDS_PER_BLOCK);
            for (int w = 0; w < SparseBitSet.WORDS_PER_BLOCK; ++w) {
                for (int b = 0; w != empty && b < 2; ++b) {
                    bits.set(block * BLOCK_BITS + w * 64 + random.nextInt(64));
                }
            }
        }
        return bits;
    }

    private static SparseBitSet set(int[] bits) {
        SparseBitSet set = new SparseBitSet();
        for (int bit : bits) {
            set.set(bit);
        }
        return set;
    }

    /** A copy of {@code bits} in random order. */
    private static int[] shuffled(Random random, int[] bits) {
        int[] result = bits.clone();
        for (int i = result.length - 1; i > 0; --i) {
            int j = random.nextInt(i + 1);
            int swapped = result[i];
            result[i] = result[j];
            result[j] = swapped;
        }
        return result;
    }

    /** The first draws of the plain seeds 0, 1, 2... are nearly the same. */
    private static Random random(int seed) {
        return new Random(seed * 0x9E3779B97F4A7C15L);
    }

    private static int gap(Random random) {
        return GAPS[random.nextInt(GAPS.length)];
    }

    private static void assertLinks(int blocks, long[] words) {
        List<Integer> headers = new ArrayList<>();
        for (int at = 0; at < words.length; at += 1 + Long.bitCount(words[at] & 0xFF)) {
            headers.add(at);
        }
        assertEquals(blocks, headers.size());
        for (int h = 0; h < blocks; ++h) {
            int at = headers.get(h);
            int expected = h % STRIDE == 0 && h + STRIDE < blocks
                    ? headers.get(h + STRIDE) - at
                    : 0;
            assertEquals(expected, link(words[at]), "header " + h + " of " + blocks);
            int expectedFar = h % FAR_STRIDE == 0 && h + FAR_STRIDE < blocks
                    ? headers.get(h + FAR_STRIDE) - at
                    : 0;
            assertEquals(expectedFar, farLink(words[at]), "header " + h + " of " + blocks);
        }
    }

    private static int link(long header) {
        return (int) header >>> 8 & 0xFF;
    }

    private static int farLink(long header) {
        return (int) header >>> 16;
    }

    private static int blockCount(Random random) {
        return BLOCK_COUNTS[random.nextInt(BLOCK_COUNTS.length)];
    }

    /** A set of exactly {@code blocks} blocks, {@code 1..gap} apart. */
    private static SparseBitSet randomSet(Random random, int blocks, int gap) {
        SparseBitSet set = new SparseBitSet();
        int block = -1;
        for (int i = 0; i < blocks; ++i) {
            block += 1 + random.nextInt(gap);
            int n = 1 + random.nextInt(6);
            for (int b = 0; b < n; ++b) {
                set.set(block * BLOCK_BITS + random.nextInt(BLOCK_BITS));
            }
        }
        return set;
    }

    private static int[] bits(SparseBitSet set) {
        int[] bits = new int[set.cardinality()];
        int i = 0;
        for (int bit = set.nextSetBit(0); bit >= 0; bit = set.nextSetBit(bit + 1)) {
            bits[i++] = bit;
        }
        return bits;
    }
}
