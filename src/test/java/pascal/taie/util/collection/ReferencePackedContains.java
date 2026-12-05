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

/**
 * The containment test as {@link SparseBitSet#packedContains} made it word by
 * word, kept for comparison. The tested set is given by its words of
 * {@link SparseBitSet#toPacked()}, which holds the non-zero words the walk of
 * the set's blocks visited, in the same order.
 */
final class ReferencePackedContains {

    private static final int TO_PACKED = -1;

    private final long[] words;

    private final int blocks;

    private int at;

    private ReferencePackedContains(long[] words, int blocks) {
        this.words = words;
        this.blocks = blocks;
    }

    /** Against words of {@link SparseBitSet#toPacked()}. */
    static boolean toPackedContains(long[] toPacked, long[] tested) {
        return new ReferencePackedContains(toPacked, TO_PACKED).covers(tested);
    }

    /** Against the same words moved to the layout of {@link SparseBitSet#pack()}. */
    static boolean packContains(long[] toPacked, long[] tested) {
        int headers = 0;
        for (int i = 0; i < toPacked.length; i += SparseBitSet.toPackedBlockLength(toPacked[i])) {
            ++headers;
        }
        long[] words = new long[toPacked.length];
        int header = 0;
        int rank = 0;
        for (int i = 0; i < toPacked.length; ++header) {
            int n = SparseBitSet.toPackedBlockLength(toPacked[i]) - 1;
            words[header] = (toPacked[i] & 0xFFFFFFFF000000FFL) | ((long) rank << 8);
            System.arraycopy(toPacked, i + 1, words, headers + rank, n);
            rank += n;
            i += 1 + n;
        }
        return new ReferencePackedContains(words, headers).covers(tested);
    }

    private boolean covers(long[] tested) {
        int i = 0;
        while (i < tested.length) {
            long header = tested[i++];
            int firstWord = (int) (header >>> 32) << 3;
            for (int w3 = 0; w3 < 8; ++w3) {
                if ((header & (1L << w3)) != 0 && (tested[i++] & ~word(firstWord + w3)) != 0) {
                    return false;
                }
            }
        }
        return true;
    }

    private long word(int wordIndex) {
        int blockIndex = wordIndex >> 3;
        int end = blocks == TO_PACKED ? words.length : blocks;
        while (at < end && (int) (words[at] >>> 32) < blockIndex) {
            if (blocks != TO_PACKED) {
                ++at;
                continue;
            }
            int link = (int) words[at] >>> 8 & 0xFF;
            at += link != 0 && (int) (words[at + link] >>> 32) <= blockIndex
                    ? link : SparseBitSet.toPackedBlockLength(words[at]);
        }
        if (at == end || (int) (words[at] >>> 32) != blockIndex) {
            return 0L;
        }
        int mask = (int) words[at] & 0xFF;
        int bit = 1 << (wordIndex & 7);
        if ((mask & bit) == 0) {
            return 0L;
        }
        int first = blocks == TO_PACKED ? at + 1 : blocks + ((int) words[at] >>> 8);
        return words[first + Integer.bitCount(mask & (bit - 1))];
    }
}
