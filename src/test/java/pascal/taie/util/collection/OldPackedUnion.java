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

import java.util.Arrays;

/**
 * The union and the in-place or of packed words as {@link SparseBitSet} did
 * them when its block cursor filled and copied the words of every block of
 * both sides: the reference of {@link SparseBitSetPackedUnionTest}. Both
 * sides are in the layout of {@link SparseBitSet#toPacked()}: the cursor's
 * walks of a set in blocks, of single bits and of the layout of
 * {@link SparseBitSet#pack()} are not copied, so such a side is given by its
 * {@code toPacked()} words. The far links, which are newer, are written in
 * the same pass as the links.
 */
final class OldPackedUnion {

    private static final int LENGTH3 = 8;

    private static final int PACKED_STRIDE = 16;

    private static final int PACKED_FAR_STRIDE = 256;

    private OldPackedUnion() {
    }

    static boolean orInPlace(long[] packed, long[] otherPacked) {
        BlockCursor other = new BlockCursor(otherPacked);
        int at = 0;
        while (other.next()) {
            at = toPackedHeader(packed, at, other.blockIndex);
            if (at == packed.length
                    || (int) (packed[at] >>> Integer.SIZE) != other.blockIndex
                    || (other.mask & ~packedMask(packed[at])) != 0) {
                return false;
            }
        }
        other.reset();
        at = 0;
        while (other.next()) {
            at = toPackedHeader(packed, at, other.blockIndex);
            int mask = packedMask(packed[at]);
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                int bit = 1 << w3;
                if ((other.mask & bit) != 0) {
                    packed[at + 1 + Integer.bitCount(mask & (bit - 1))] |= other.words[w3];
                }
            }
        }
        return true;
    }

    static long[] union(long[] aPacked, long[] bPacked) {
        BlockCursor a = new BlockCursor(aPacked);
        BlockCursor b = new BlockCursor(bPacked);
        int length = 0;
        boolean hasA = a.next();
        boolean hasB = b.next();
        while (hasA || hasB) {
            int blockA = hasA ? a.blockIndex : Integer.MAX_VALUE;
            int blockB = hasB ? b.blockIndex : Integer.MAX_VALUE;
            int mask = 0;
            if (blockA <= blockB) {
                mask |= a.mask;
                hasA = a.next();
            }
            if (blockB <= blockA) {
                mask |= b.mask;
                hasB = b.next();
            }
            length += 1 + Integer.bitCount(mask);
        }
        long[] result = new long[length];
        a.reset();
        b.reset();
        int at = 0;
        int linkFrom = 0;
        int farFrom = 0;
        int blocks = 0;
        hasA = a.next();
        hasB = b.next();
        while (hasA || hasB) {
            linkFrom = linkTo(result, linkFrom, blocks, at);
            if (blocks % PACKED_FAR_STRIDE == 0) {
                result[farFrom] |= (long) (at - farFrom) << 16;
                farFrom = at;
            }
            ++blocks;
            int blockA = hasA ? a.blockIndex : Integer.MAX_VALUE;
            int blockB = hasB ? b.blockIndex : Integer.MAX_VALUE;
            boolean takeA = blockA <= blockB;
            boolean takeB = blockB <= blockA;
            int mask = (takeA ? a.mask : 0) | (takeB ? b.mask : 0);
            result[at++] = ((long) Math.min(blockA, blockB) << Integer.SIZE) | mask;
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                if ((mask & (1 << w3)) != 0) {
                    result[at++] = (takeA ? a.words[w3] : 0L) | (takeB ? b.words[w3] : 0L);
                }
            }
            if (takeA) {
                hasA = a.next();
            }
            if (takeB) {
                hasB = b.next();
            }
        }
        return result;
    }

    private static int packedMask(long header) {
        return (int) header & ((1 << LENGTH3) - 1);
    }

    private static int packedLink(long header) {
        return (int) header >>> LENGTH3 & 0xFF;
    }

    private static int toPackedHeader(long[] packed, int at, int blockIndex) {
        int i = at;
        while (i < packed.length) {
            long header = packed[i];
            if ((int) (header >>> Integer.SIZE) >= blockIndex) {
                break;
            }
            int link = packedLink(header);
            i += link != 0 && (int) (packed[i + link] >>> Integer.SIZE) <= blockIndex
                    ? link
                    : 1 + Integer.bitCount(packedMask(header));
        }
        return i;
    }

    private static int linkTo(long[] packed, int from, int block, int at) {
        if ((block & (PACKED_STRIDE - 1)) != 0) {
            return from;
        }
        if (block != 0) {
            packed[from] |= (long) (at - from) << LENGTH3;
        }
        return at;
    }

    private static final class BlockCursor {

        private final long[] packedWords;

        private final long[] words = new long[LENGTH3];

        private int blockIndex;

        private int mask;

        private int at;

        private BlockCursor(long[] packedWords) {
            this.packedWords = packedWords;
        }

        private void reset() {
            at = 0;
        }

        private boolean next() {
            Arrays.fill(words, 0L);
            if (at >= packedWords.length) {
                return false;
            }
            long header = packedWords[at++];
            blockIndex = (int) (header >>> Integer.SIZE);
            mask = packedMask(header);
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                if ((mask & (1 << w3)) != 0) {
                    words[w3] = packedWords[at++];
                }
            }
            return true;
        }
    }
}
