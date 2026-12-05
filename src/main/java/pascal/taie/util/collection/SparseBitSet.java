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

import org.jspecify.annotations.Nullable;

import java.io.IOException;
import java.io.ObjectInputStream;
import java.io.ObjectOutputStream;
import java.io.Serial;
import java.io.Serializable;
import java.util.Arrays;
import java.util.function.IntConsumer;
import java.util.function.IntPredicate;

/**
 * Sparse bit set. This implementation groups bits into blocks, and it could
 * avoid allocating words to represent continuous zero bits when possible.
 * This design saves memory and improves efficiency of set iterations.
 * <p>
 * This implementation uses core design and some code from
 * https://github.com/brettwooldridge/SparseBitSet
 * We rewrite most code to support the operations that we need
 * and improve the readability.
 */
public class SparseBitSet extends AbstractBitSet
        implements Serializable {

    // TODO: unify level1/2/3 and table/area/block
    // Currently:
    // w1/level1 = table
    // w2/level2 = area
    // w3/level3 = block

    //==============================================================================
    //  The critical parameters. These are set up so that the compiler may
    //  pre-compute all the values as compile-time constants.
    //==============================================================================

    /**
     * The number of bits in a positive integer, and the size of permitted index
     * of a bit in the bit set.
     */
    private static final int INDEX_SIZE = Integer.SIZE - 1;

    /**
     * LEVEL3 is the number of bits of the level3 address: a block holds
     * 2^LEVEL3 words (8 words, 512 bits). Small blocks keep sets small when
     * many blocks hold only a few bits; the price is a larger area array, so a
     * set with a single block in an area costs more than with large blocks.
     */
    private static final int LEVEL3 = 3;

    /**
     * LEVEL2 is the number of bits of the level2 address: an area spans
     * 2^LEVEL2 blocks, and its array holds those up to its highest present
     * block (see {@link #areaLength(int)}). LEVEL2 + LEVEL3 fixes the span of
     * one area (1024 words) and with it the size of the level1 table.
     */
    private static final int LEVEL2 = 7;

    /**
     * LEVEL1 is the number of bits of the level1 address.
     */
    private static final int LEVEL1 = INDEX_SIZE - LEVEL2 - LEVEL3 - ADDRESS_BITS_PER_WORD;

    /**
     * MAX_LENGTH1 is the maximum number of entries in the level1 set array.
     */
    private static final int MAX_LENGTH1 = 1 << LEVEL1;

    /**
     * LENGTH2 is the number of blocks a level2 area spans, the greatest
     * length of its array.
     */
    private static final int LENGTH2 = 1 << LEVEL2;

    /**
     * LENGTH3 is the number of entries in the any level3 block.
     */
    private static final int LENGTH3 = 1 << LEVEL3;

    /**
     * Words per level3 block, for sizing estimates outside this class.
     */
    public static final int WORDS_PER_BLOCK = LENGTH3;

    /**
     * Blocks a level2 area spans, for sizing estimates outside this class
     * (the array of an area is {@link #areaLength(int)} long).
     */
    public static final int BLOCKS_PER_AREA = LENGTH2;

    /**
     * The word mask in a header of {@link #packed}: one bit per word of a block.
     */
    private static final int PACKED_MASK = (1 << LENGTH3) - 1;

    /**
     * The largest rank a header of {@link #packed} can hold, in the bits
     * above the word mask of its low half.
     */
    private static final int MAX_PACKED_RANK = (1 << (Integer.SIZE - LENGTH3)) - 1;

    /**
     * In the layout of {@link #toPacked()}, the number of headers between
     * two that hold a link, a power of two. A link spans at most
     * {@code PACKED_STRIDE * (1 + LENGTH3)} words, which fit into the
     * {@link #PACKED_LINK_SIZE} bits above the word mask.
     */
    private static final int PACKED_STRIDE = 16;

    /**
     * The bits a link takes in a header of the layout of {@link #toPacked()}.
     */
    private static final int PACKED_LINK_SIZE = 8;

    /**
     * In the layout of {@link #toPacked()}, the number of links between two
     * headers that hold a far link: such a link spans
     * {@code PACKED_FAR_LINKS * PACKED_STRIDE} headers, and so at most
     * {@code PACKED_FAR_LINKS * PACKED_STRIDE * (1 + LENGTH3)} words, which
     * fit into the bits above the link.
     */
    private static final int PACKED_FAR_LINKS = 16;

    /**
     * The bits {@link #toPackedCursor} gives the distance of a header to the
     * last one with a link before it, at most
     * {@code PACKED_STRIDE * (1 + LENGTH3)} words.
     */
    private static final int PACKED_NEAR_SIZE = 12;

    /**
     * The bits of both links in a header of the layout of
     * {@link #toPacked()}: its low half without the word mask.
     */
    private static final long PACKED_LINKS = 0xFFFFFFFFL & ~PACKED_MASK;

    /**
     * The shift to create the word index. (I.e., move it to the right end)
     */
    static final int SHIFT3 = ADDRESS_BITS_PER_WORD;

    /**
     * MASK3 is the mask to extract the LEVEL3 address from a word index
     * (after shifting by SHIFT3).
     */
    private static final int MASK3 = LENGTH3 - 1;

    /**
     * SHIFT2 is the shift to bring the level2 address (from the word index) to
     * the right end (i.e., after shifting by SHIFT3).
     */
    static final int SHIFT2 = LEVEL3;

    /**
     * MASK2 is the mask to extract the LEVEL2 address from a word index
     * (after shifting by SHIFT3 and SHIFT2).
     */
    private static final int MASK2 = LENGTH2 - 1;

    /**
     * SHIFT1 is the shift to bring the level1 address (from the word index) to
     * the right end (i.e., after shifting by SHIFT3).
     */
    static final int SHIFT1 = LEVEL2 + LEVEL3;

    /**
     * UNIT is the greatest number of bits that can be held in one level1 entry.
     * That is, bits per word by words per level3 block by blocks per level2 area.
     */
    private static final int UNIT = LENGTH2 * LENGTH3 * BITS_PER_WORD;

    /**
     * BITS_PER_WORD_SIZE is maximum index of a bit in a ADDRESS_BITS_PER_WORD word.
     */
    private static final int WORD_SIZE = BITS_PER_WORD - 1;

    /**
     * LENGTH3_SIZE is maximum index of a LEVEL3 page.
     */
    private static final int LENGTH3_SIZE = LENGTH3 - 1;

    /**
     * LENGTH2_SIZE is maximum index of a LEVEL2 page.
     */
    private static final int LENGTH2_SIZE = LENGTH2 - 1;

    // ------------------------------------------------------------------------
    // instance fields
    // ------------------------------------------------------------------------
    /**
     * The storage for this SparseBitSet. The <i>i</i>th bit is stored in a word
     * represented by a long value, and is at bit position <code>i % 64</code>
     * within that word (where bit position 0 refers to the least significant bit
     * and 63 refers to the most significant bit).
     * <p>
     * The words are organized into blocks, and the blocks are accessed by two
     * additional levels of array indexing.
     */
    private transient long[][][] table;

    /**
     * For the current size of the bits array, this is the maximum possible
     * length of the bit set, i.e., the index of the last possible bit, plus one.
     * Note: this not the value returned by <i>length</i>().
     *
     * @see #resize(int)
     * @see #length()
     */
    private transient int bitsLength;

    private transient State state;

    /**
     * The words of this set while it is packed (see {@link #pack()}), or
     * {@code null}; {@link #table} is {@code null} while this set is packed.
     * The array starts with one header per block that holds a non-zero
     * word, in ascending block order: {@code (blockIndex << 32) |
     * (rank << 8) | wordMask}, where bit {@code w3} of the mask is set when
     * word {@code w3} of the block is non-zero and {@code rank} is the number
     * of non-zero words of the blocks before it. The non-zero words follow
     * the headers, in ascending order.
     */
    private transient long @Nullable [] packed;

    /**
     * The number of block headers at the start of {@link #packed}.
     */
    private transient int packedBlocks;

    public SparseBitSet() {
        this(1);
    }

    public SparseBitSet(int nbits) {
        if (nbits < 0) {
            throw new NegativeArraySizeException("nbits < 0: " + nbits);
        }
        resize(nbits - 1);
        state = new State();
        updateState();
    }

    @Override
    public boolean set(int bitIndex) {
        if ((bitIndex + 1) < 1) {
            throw new IndexOutOfBoundsException("bitIndex=" + bitIndex);
        }
        unpack();
        if (bitIndex >= bitsLength) {
            resize(bitIndex);
        }

        final int w = wordIndex(bitIndex);
        final int w1 = level1Index(w);
        final int w2 = level2Index(w);
        long[] a3 = getBlock(table, w1, w2);
        if (a3 == null) {
            a3 = getOrCreateBlock(w1, w2);
            // the block receives the bit below, so it does not stay all zero
            recordNewBlock();
        }
        int w3 = level3Index(w);
        long oldWord = a3[w3];
        long newWord = oldWord | (1L << bitIndex);
        if (oldWord != newWord) {
            a3[w3] = newWord;
            recordWord(w, oldWord, newWord);
            return true;
        }
        return false;
    }

    @Override
    public boolean clear(int bitIndex) {
        if ((bitIndex + 1) < 1) {
            throw new IndexOutOfBoundsException("bitIndex=" + bitIndex);
        }
        if (bitIndex >= bitsLength) {
            return false;
        }
        unpack();
        final int w = wordIndex(bitIndex);
        long[] a3;
        if ((a3 = getBlock(table, level1Index(w), level2Index(w))) == null) {
            return false;
        }
        int w3 = level3Index(w);
        long oldWord = a3[w3];
        long newWord = oldWord & ~(1L << bitIndex); //  Clear the indicated bit
        if (oldWord != newWord) {
            // In the interests of speed, no check is made here on whether the
            // level3 block goes to all zero. This may be found and corrected
            // in some later operation.
            a3[w3] = newWord;
            invalidateState();
            return true;
        }
        return false;
    }

    @Override
    public boolean get(int bitIndex) {
        if ((bitIndex + 1) < 1) {
            throw new IndexOutOfBoundsException("bitIndex=" + bitIndex);
        }
        final int w = wordIndex(bitIndex);
        if (packed != null) {
            return bitIndex < bitsLength && (packedWord(w) & (1L << bitIndex)) != 0;
        }
        long[] a3;
        return bitIndex < bitsLength
                && (a3 = getBlock(table, level1Index(w), level2Index(w))) != null
                && ((a3[level3Index(w)] & (1L << bitIndex)) != 0);
    }

    @Override
    public void flip(int bitIndex) {
        if ((bitIndex + 1) < 1) {
            throw new IndexOutOfBoundsException("bitIndex=" + bitIndex);
        }
        unpack();
        if (bitIndex >= bitsLength) {
            resize(bitIndex);
        }
        final int w = wordIndex(bitIndex);
        final int w1 = level1Index(w);
        final int w2 = level2Index(w);
        long[] a3 = getOrCreateBlock(w1, w2);
        a3[level3Index(w)] ^= (1L << bitIndex); // Flip the designated bit
        invalidateState();
    }

    @Override
    public int nextSetBit(int fromIndex) {
        // The index value of this method is permitted to be Integer.MAX_VALUE,
        // as this is needed to make the loop defined above work: just in case the
        // bit labelled Integer.MAX_VALUE-1 is set. This case is not optimised:
        // but eventually -1 will be returned, as this will be included with
        // any search that goes off the end of the level1 array.
        if (fromIndex < 0) {
            throw new IndexOutOfBoundsException("fromIndex < 0: " + fromIndex);
        }
        if (packed != null) {
            return packedNextSetBit(fromIndex);
        }
        // This is the word from which the search begins.
        int w = wordIndex(fromIndex);
        int w1 = level1Index(w);
        int w2 = level2Index(w);
        int w3 = level3Index(w);

        long word = 0L;
        final int tableLength = table.length;

        long[][] a2;
        long[] a3;
        // first check whether bitIndex itself (or the bits next to bitIndex
        // in the same word) has been set
        if (w1 < tableLength && ((a2 = table[w1]) == null
                || w2 >= a2.length
                || (a3 = a2[w2]) == null
                || ((word = a3[w3] & (~0L << fromIndex)) == 0L))) {
            // bitIndex is not set, start a search since bitIndex + 1
            ++w;
            w1 = level1Index(w);
            w2 = level2Index(w);
            w3 = level3Index(w);
            outer:
            for (; w1 != tableLength; ++w1) {
                if ((a2 = table[w1]) != null) {
                    for (final int areaLength = a2.length; w2 < areaLength; ++w2) {
                        if ((a3 = a2[w2]) != null) {
                            for (; w3 != LENGTH3; ++w3) {
                                if ((word = a3[w3]) != 0) {
                                    break outer;
                                }
                            }
                        }
                        w3 = 0; // reset w3
                    }
                }
                w2 = w3 = 0; // reset w2 and w3
            }
        }
        return (w1 >= tableLength ? -1
                : bitIndex(w1, w2, w3) + Long.numberOfTrailingZeros(word));
    }

    @Override
    public int nextClearBit(int fromIndex) {
        // The index of this method is permitted to be Integer.MAX_VALUE,
        // as this is needed to make this method work together with the method
        // nextSetBit()--as might happen if a search for the next clear bit is
        // started after finding a set bit labelled Integer.MAX_VALUE-1. This
        // case is not optimised, the code will eventually return -1 (since
        // the Integer.MAX_VALUE-th bit does "exist," and is 0).

        if (fromIndex < 0) {
            throw new IndexOutOfBoundsException("fromIndex < 0: " + fromIndex);
        }
        // This is the word from which the search begins.
        int w = wordIndex(fromIndex);
        int w1 = level1Index(w);
        int w2 = level2Index(w);
        int w3 = level3Index(w);

        long nword = (~0L << fromIndex);
        unpack();
        final int tableLength = table.length;

        long[][] a2;
        long[] a3;
        // first check whether bitIndex itself (or the bits next to bitIndex
        // in the same word) is clear (not set).
        if (w1 < tableLength && (a2 = table[w1]) != null
                && w2 < a2.length
                && (a3 = a2[w2]) != null
                && ((nword = ~a3[w3] & (~0L << fromIndex))) == 0L) {
            // bitIndex is clear (not set), start a search since bitIndex + 1
            ++w;
            w1 = level1Index(w);
            w2 = level2Index(w);
            w3 = level3Index(w);
            nword = ~0L;
            outer:
            for (; w1 != tableLength; ++w1) {
                if ((a2 = table[w1]) == null) {
                    break;
                }
                for (; w2 != LENGTH2; ++w2) {
                    // a block past the end of the area is absent
                    if (w2 >= a2.length || (a3 = a2[w2]) == null) {
                        break outer;
                    }
                    for (; w3 != LENGTH3; ++w3) {
                        if ((nword = ~a3[w3]) != 0) {
                            break outer;
                        }
                    }
                    w3 = 0;
                }
                w2 = w3 = 0;
            }
        }
        final int result = bitIndex(w1, w2, w3) + Long.numberOfTrailingZeros(nword);
        return (result == Integer.MAX_VALUE ? -1 : result);
    }

    @Override
    public int previousSetBit(int fromIndex) {
        if (fromIndex < 0) {
            if (fromIndex == -1) {
                return -1;
            }
            throw new IndexOutOfBoundsException("fromIndex < 0: " + fromIndex);
        }

        unpack();
        final long[][][] table = this.table;
        final int tableSize = table.length - 1;

        /*  This is the word from which the search begins. */
        final int w = wordIndex(fromIndex);
        int w1 = level1Index(w);
        int w2, w3, w4;
        if (w1 > tableSize) {
            // If the fromIndex is out of scope of table, then start from
            // the very end of the table.
            w1 = tableSize;
            w2 = LENGTH2_SIZE;
            w3 = LENGTH3_SIZE;
            w4 = WORD_SIZE;
        } else {
            w2 = level2Index(w);
            w3 = level3Index(w);
            w4 = fromIndex % BITS_PER_WORD;
        }
        long word;
        long[][] a2;
        long[] a3;
        for (; w1 >= 0; --w1) {
            if ((a2 = table[w1]) != null) {
                for (; w2 >= 0; --w2) {
                    if (w2 < a2.length && (a3 = a2[w2]) != null) {
                        for (; w3 >= 0; --w3) {
                            if ((word = a3[w3]) != 0) {
                                for (int offset = w4; offset >= 0; --offset) {
                                    if ((word & (1L << offset)) != 0) {
                                        return bitIndex(w1, w2, w3) + offset;
                                    }
                                }
                            }
                            w4 = WORD_SIZE;
                        }
                    }
                    w3 = LENGTH3_SIZE;
                    w4 = WORD_SIZE;
                }
            }
            w2 = LENGTH2_SIZE;
            w3 = LENGTH3_SIZE;
            w4 = WORD_SIZE;
        }
        return -1;
    }

    @Override
    public int previousClearBit(int fromIndex) {
        if (fromIndex < 0) {
            if (fromIndex == -1) {
                return -1;
            }
            throw new IndexOutOfBoundsException("fromIndex < 0: " + fromIndex);
        }

        unpack();
        final long[][][] table = this.table;
        final int tableSize = table.length - 1;

        int w = wordIndex(fromIndex);
        int w1 = level1Index(w);
        if (w1 > tableSize) {
            return fromIndex;
        }
        int w2 = level2Index(w);
        int w3 = level3Index(w);
        int w4 = fromIndex % BITS_PER_WORD;

        long word;
        long[][] a2;
        long[] a3;

        for (; w1 >= 0; --w1) {
            if ((a2 = table[w1]) == null) {
                return bitIndex(w1, w2, w3) + w4;
            }
            for (; w2 >= 0; --w2) {
                if (w2 >= a2.length || (a3 = a2[w2]) == null) {
                    return bitIndex(w1, w2, w3) + w4;
                }
                for (; w3 >= 0; --w3) {
                    if ((word = a3[w3]) == 0) {
                        return bitIndex(w1, w2, w3) + w4;
                    }
                    for (int offset = w4; offset >= 0; --offset) {
                        if ((word & (1L << offset)) == 0) {
                            return bitIndex(w1, w2, w3) + offset;
                        }
                    }
                    w4 = WORD_SIZE;
                }
                w3 = LENGTH3_SIZE;
            }
            w2 = LENGTH2_SIZE;
        }
        return -1;
    }

    @Override
    public boolean intersects(IBitSet set) {
        if (this.isEmpty() || set.isEmpty()) {
            return false;
        }
        if (this == set) {
            return true;
        }
        if (!(set instanceof SparseBitSet other)) {
            return super.intersects(set);
        }
        return iterateBlocks(this, other, new IntersectsAction(this));
    }

    private static class IntersectsAction extends BlockAction<Boolean> {

        private boolean intersects = false;

        private IntersectsAction(SparseBitSet self) {
            super(self);
        }

        @Override
        boolean accept(int w1, int w2, long[] selfBlock, long[] iteratedBlock) {
            boolean isZero = true;
            if (selfBlock != null) {
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    long selfWord = selfBlock[w3];
                    if (selfWord != 0) {
                        long iteratedWord = iteratedBlock[w3];
                        if ((selfWord & iteratedWord) != 0) {
                            intersects = true;
                            return false;
                        }
                        isZero = false;
                    }
                }
            }
            return isZero;
        }

        @Override
        boolean canBreak() {
            // already found intersection, can break the iteration.
            return intersects;
        }

        @Override
        Boolean getResult() {
            return intersects;
        }
    }

    @Override
    public boolean contains(IBitSet set) {
        if (this == set) {
            return true;
        }
        if (!(set instanceof SparseBitSet other)) {
            return super.contains(set);
        }
        if (packed != null || other.packed != null) {
            return containsWords(other);
        }
        return iterateBlocks(this, other, new ContainsAction(this));
    }

    private static class ContainsAction extends BlockAction<Boolean> {

        private boolean contains = true;

        private ContainsAction(SparseBitSet self) {
            super(self);
        }

        @Override
        boolean accept(int w1, int w2, long[] selfBlock, long[] iteratedBlock) {
            boolean isZero = true;
            if (selfBlock != null) {
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    long selfWord = selfBlock[w3];
                    if (selfWord != 0) {
                        isZero = false;
                    }
                    long iteratedWord = iteratedBlock[w3];
                    if ((selfWord | iteratedWord) != selfWord) {
                        contains = false;
                    }
                }
            } else {
                contains = !isNonZeroBlock(iteratedBlock);
            }
            return isZero;
        }

        @Override
        boolean canBreak() {
            // already found not-contain bits, can break the iteration
            return !contains;
        }

        @Override
        Boolean getResult() {
            return contains;
        }
    }

    /**
     * Performs a logical <b>AND</b> of this target bit set with the
     * argument bit set. This operation cannot skip zero blocks in the
     * other set, thus we cannot implement it via {@link #iterateBlocks}.
     *
     * @param set a bit set
     * @return {@code true} if this bit set changed as a result of the call
     */
    @Override
    public boolean and(IBitSet set) {
        if (this == set) {
            return false;
        }
        if (!(set instanceof SparseBitSet other)) {
            throw new UnsupportedOperationException(
                    String.format("%s does not support AND with %s",
                            this.getClass(), set.getClass()));
        }
        // Unlike other set operations, AND requires iteration on
        // non-null blocks of both this and other sets.
        boolean changed = false;
        unpack();
        other.unpack();
        long[][][] thisTable = this.table;
        long[][][] otherTable = other.table;
        int w1InCommon = Math.min(thisTable.length, otherTable.length);
        // process common part
        for (int w1 = 0; w1 < w1InCommon; ++w1) {
            long[][] otherArea = otherTable[w1];
            long[][] thisArea = thisTable[w1];
            if (otherArea != null) {
                if (thisArea != null) {
                    // both areas are present
                    boolean isZeroArea = true;
                    for (int w2 = 0; w2 < thisArea.length; ++w2) {
                        long[] thisBlock = thisArea[w2];
                        long[] otherBlock = w2 < otherArea.length ? otherArea[w2] : null;
                        if (otherBlock != null) {
                            if (thisBlock != null) {
                                // both blocks are present
                                boolean isZeroBlock = true;
                                // perform AND on each words
                                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                                    long oldWord = thisBlock[w3];
                                    long newWord = oldWord & otherBlock[w3];
                                    if (oldWord != newWord) {
                                        thisBlock[w3] = newWord;
                                        changed = true;
                                    }
                                    if (newWord != 0) {
                                        isZeroBlock = false;
                                    }
                                }
                                if (isZeroBlock) {
                                    thisArea[w2] = null;
                                } else {
                                    isZeroArea = false;
                                }
                            }
                        } else if (isNonZeroBlock(thisBlock)) {
                            // otherBlock is null and thisBlock is not zero,
                            // then clear thisBlock and mark changed
                            thisArea[w2] = null;
                            changed = true;
                        }
                    }
                    if (isZeroArea) {
                        // iterate all thisBlocks and found they are all zero,
                        // then clear thisArea
                        thisTable[w1] = null;
                    }
                }
            } else if (isNonZeroArea(thisArea)) {
                // otherArea is null and thisArea is not zero,
                // then clear thisArea and mark changed
                thisTable[w1] = null;
                changed = true;
            }
        }
        // process extra part of this table
        if (w1InCommon < thisTable.length) {
            if (!changed) { // check whether extra areas are zero
                for (int w1 = w1InCommon; w1 < thisTable.length; ++w1) {
                    if (isNonZeroArea(thisTable[w1])) {
                        changed = true;
                        break;
                    }
                }
            }
            clearTable(w1InCommon);
        }
        if (changed) {
            invalidateState();
        }
        return changed;
    }

    private static boolean isNonZeroArea(long[][] area) {
        if (area != null) {
            for (long[] block : area) {
                if (isNonZeroBlock(block)) {
                    return true;
                }
            }
        }
        return false;
    }

    private static boolean isNonZeroBlock(long[] block) {
        if (block != null) {
            for (long word : block) {
                if (word != 0) {
                    return true;
                }
            }
        }
        return false;
    }

    @Override
    public boolean andNot(IBitSet set) {
        if (this == set) {
            boolean changed = !isEmpty();
            clear();
            return changed;
        }
        if (!(set instanceof SparseBitSet other)) {
            return super.andNot(set);
        }
        return iterateBlocks(this, other, new AndNotAction(this));
    }

    private static class AndNotAction extends ChangeAction {

        private AndNotAction(SparseBitSet self) {
            super(self);
        }

        @Override
        boolean accept(int w1, int w2, long[] selfBlock, long[] iteratedBlock) {
            boolean isZero = true;
            boolean changed = false;
            if (selfBlock != null) {
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    long selfWord = selfBlock[w3];
                    if (selfWord != 0) {
                        long newWord = selfWord & ~iteratedBlock[w3];
                        if (newWord != selfWord) {
                            selfBlock[w3] = newWord;
                            changed = true;
                        }
                        if (newWord != 0) {
                            isZero = false;
                        }
                    }
                }
            }
            this.changed |= changed;
            return isZero;
        }
    }

    @Override
    public boolean or(IBitSet set) {
        if (this == set) {
            return false;
        }
        if (!(set instanceof SparseBitSet other)) {
            return super.or(set);
        }
        unpack();
        if (other.packed != null) {
            return orPacked(other.packed, other.packedBlocks, null);
        }
        return orTable(other.table, null);
    }

    /**
     * {@inheritDoc}
     * <p>
     * With sparse memo sets this works on words: per word of this set, only
     * the bits that are not yet known are tested, and the accepted bits
     * are counted with {@link Long#bitCount}.
     */
    @Override
    public int updateMemoAndCount(IBitSet known, IBitSet pass, IntPredicate test) {
        if (!(known instanceof SparseBitSet k && pass instanceof SparseBitSet p)) {
            return super.updateMemoAndCount(known, pass, test);
        }
        checkMemoSets(known, pass);
        k.unpack();
        p.unpack();
        int count = 0;
        long[] words = packed;
        if (words != null) {
            // a packed set (a shared one) is read in place; its headers are
            // in ascending block order, the order of the blocks below
            int blocks = packedBlocks;
            for (int h = 0; h < blocks; ++h) {
                long header = words[h];
                int blockIndex = (int) (header >>> Integer.SIZE);
                count += updateMemoAndCountBlock(words, blocks + packedRank(header),
                        packedMask(header), blockIndex >> LEVEL2, blockIndex & MASK2, k, p, test);
            }
            return count;
        }
        long[][][] selfTable = table;
        for (int w1 = 0; w1 < selfTable.length; ++w1) {
            long[][] area = selfTable[w1];
            if (area == null) {
                continue;
            }
            for (int w2 = 0; w2 < area.length; ++w2) {
                long[] block = area[w2];
                if (block != null) {
                    count += updateMemoAndCountBlock(block, 0, PACKED_MASK, w1, w2, k, p, test);
                }
            }
        }
        return count;
    }

    /**
     * {@link #updateMemoAndCount} for the block {@code (w1, w2)} of a set:
     * its words are {@code words[at..]}, one per set bit of {@code mask}, in
     * ascending word order (a block with blocks: {@code at} 0 and every bit
     * of the mask set).
     *
     * @return the number of bits of the block that are in {@code p}
     */
    private static int updateMemoAndCountBlock(long[] words, int at, int mask, int w1, int w2,
                                               SparseBitSet k, SparseBitSet p, IntPredicate test) {
        long[] knownBlock = getBlock(k.table, w1, w2);
        long[] passBlock = getBlock(p.table, w1, w2);
        int count = 0;
        int next = at;
        for (int w3 = 0; w3 < LENGTH3; ++w3) {
            if ((mask & (1 << w3)) == 0) {
                continue;
            }
            long word = words[next++];
            if (word == 0) {
                continue;
            }
            long unknown = knownBlock == null ? word : word & ~knownBlock[w3];
            if (unknown != 0) {
                // tested before they are marked known: a throwing
                // test leaves the bits of this word unknown
                long accepted = testBits(unknown, bitIndex(w1, w2, w3), test);
                if (knownBlock == null) {
                    knownBlock = k.getOrCreateBlock(w1, w2);
                }
                knownBlock[w3] |= unknown;
                k.invalidateState();
                if (accepted != 0) {
                    if (passBlock == null) {
                        passBlock = p.getOrCreateBlock(w1, w2);
                    }
                    passBlock[w3] |= accepted;
                    p.invalidateState();
                }
            }
            if (passBlock != null) {
                count += Long.bitCount(word & passBlock[w3]);
            }
        }
        return count;
    }

    /**
     * @return the bits of {@code word} whose indexes (from {@code base})
     * the predicate accepts, testing them in ascending order.
     */
    private static long testBits(long word, int base, IntPredicate test) {
        long accepted = 0;
        for (long rest = word; rest != 0; rest &= rest - 1) {
            int bit = Long.numberOfTrailingZeros(rest);
            if (test.test(base + bit)) {
                accepted |= 1L << bit;
            }
        }
        return accepted;
    }

    /**
     * {@inheritDoc}
     * <p>
     * With a sparse argument this visits only the blocks present in both
     * sets and the words of their intersection.
     */
    @Override
    public void forEachAnd(IBitSet set, IntConsumer action) {
        if (!(set instanceof SparseBitSet other)) {
            super.forEachAnd(set, action);
            return;
        }
        if (packed != null) {
            forEachAndPacked(other, action);
            return;
        }
        if (other.packed != null) {
            other.forEachAndPacked(this, action);
            return;
        }
        long[][][] selfTable = table;
        long[][][] otherTable = other.table;
        int areas = Math.min(selfTable.length, otherTable.length);
        for (int w1 = 0; w1 < areas; ++w1) {
            long[][] area = selfTable[w1];
            long[][] otherArea = otherTable[w1];
            if (area == null || otherArea == null) {
                continue;
            }
            for (int w2 = 0, blocks = Math.min(area.length, otherArea.length); w2 < blocks; ++w2) {
                long[] block = area[w2];
                long[] otherBlock = otherArea[w2];
                if (block == null || otherBlock == null) {
                    continue;
                }
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    int base = bitIndex(w1, w2, w3);
                    for (long rest = block[w3] & otherBlock[w3]; rest != 0; rest &= rest - 1) {
                        action.accept(base + Long.numberOfTrailingZeros(rest));
                    }
                }
            }
        }
    }

    /**
     * {@link #forEachAnd} of this packed set, read in place: per non-zero
     * word, in ascending order, the bits it shares with the word of
     * {@code other} (packed or not), read by an {@link OperandCursor}.
     */
    private void forEachAndPacked(SparseBitSet other, IntConsumer action) {
        long[] words = packed;
        int blocks = packedBlocks;
        OperandCursor operand = new OperandCursor(other);
        for (int h = 0; h < blocks; ++h) {
            long header = words[h];
            int blockIndex = (int) (header >>> Integer.SIZE);
            int mask = packedMask(header);
            int at = blocks + packedRank(header);
            for (int shared = mask & operand.seek(blockIndex); shared != 0; shared &= shared - 1) {
                int w3 = Integer.numberOfTrailingZeros(shared);
                int base = ((blockIndex << SHIFT2) + w3) << SHIFT3;
                long word = words[at + rankBelow(mask, w3)] & operand.word(w3);
                for (long rest = word; rest != 0; rest &= rest - 1) {
                    action.accept(base + Long.numberOfTrailingZeros(rest));
                }
            }
        }
    }

    /**
     * {@inheritDoc}
     * <p>
     * With a sparse argument this visits only the blocks present in both
     * sets and counts the words of their intersection with
     * {@link Long#bitCount}. A packed set is read in place: if this set is
     * packed, its words are visited; if only the argument is, the blocks of
     * this set are, so a small set counts its bits in a large packed one
     * by its own blocks.
     */
    @Override
    public int andCardinality(IBitSet set) {
        if (!(set instanceof SparseBitSet other)) {
            return super.andCardinality(set);
        }
        if (packed != null) {
            return andCardinalityPacked(other);
        }
        long[][][] selfTable = table;
        long[][][] otherTable = other.packed != null ? null : other.table;
        int areas = otherTable == null ? selfTable.length
                : Math.min(selfTable.length, otherTable.length);
        // the packed argument is read by the blocks of this set, which
        // ascend
        OperandCursor operand = otherTable == null ? new OperandCursor(other) : null;
        int count = 0;
        for (int w1 = 0; w1 < areas; ++w1) {
            long[][] area = selfTable[w1];
            if (area == null) {
                continue;
            }
            long[][] otherArea = otherTable == null ? null : otherTable[w1];
            if (otherTable != null && otherArea == null) {
                continue;
            }
            // areas end at their highest block (a block past the end of an
            // area is absent), so an unpacked argument bounds the walk too
            int blocks = otherArea == null ? area.length
                    : Math.min(area.length, otherArea.length);
            for (int w2 = 0; w2 < blocks; ++w2) {
                long[] block = area[w2];
                if (block == null) {
                    continue;
                }
                if (operand != null) {
                    // the argument is packed
                    int otherMask = operand.seek((w1 << LEVEL2) + w2);
                    for (int rest = otherMask; rest != 0; rest &= rest - 1) {
                        int w3 = Integer.numberOfTrailingZeros(rest);
                        count += Long.bitCount(block[w3] & operand.word(w3));
                    }
                    continue;
                }
                long[] otherBlock = otherArea[w2];
                if (otherBlock == null) {
                    continue;
                }
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    count += Long.bitCount(block[w3] & otherBlock[w3]);
                }
            }
        }
        return count;
    }

    /**
     * {@link #andCardinality} of this packed set, read in place: per
     * non-zero word, the bits it shares with the word of {@code other}
     * (packed or not), read by an {@link OperandCursor}.
     */
    private int andCardinalityPacked(SparseBitSet other) {
        long[] words = packed;
        int blocks = packedBlocks;
        OperandCursor operand = new OperandCursor(other);
        int count = 0;
        for (int h = 0; h < blocks; ++h) {
            long header = words[h];
            int mask = packedMask(header);
            int at = blocks + packedRank(header);
            int shared = mask & operand.seek((int) (header >>> Integer.SIZE));
            for (; shared != 0; shared &= shared - 1) {
                int w3 = Integer.numberOfTrailingZeros(shared);
                count += Long.bitCount(words[at + rankBelow(mask, w3)] & operand.word(w3));
            }
        }
        return count;
    }

    /**
     * {@inheritDoc}
     * <p>
     * One walk, as {@link #andCardinality(IBitSet)} with a sparse argument
     * reads it: the packed set (either one) by its headers and the other
     * set by an {@link OperandCursor}, or two unpacked sets area by area.
     */
    @Override
    public int andCardinality(IBitSet set, int[] indexes, int limit) {
        if (limit == 0) {
            // nothing to store: the walks of the count alone
            return andCardinality(set);
        }
        if (!(set instanceof SparseBitSet other)) {
            return super.andCardinality(set, indexes, limit);
        }
        if (packed == null && other.packed != null) {
            // the bits of an intersection are the same from either side
            return other.andCardinality(this, indexes, limit);
        }
        // made also for two unpacked sets, which do not use it: its place
        // decides when its class is loaded, and a load from a jar draws an
        // identity hash code, which can shift the codes drawn later
        OperandCursor operand = new OperandCursor(other);
        int count = 0;
        int stored = 0;
        long[] words = packed;
        if (words != null) {
            int blocks = packedBlocks;
            for (int h = 0; h < blocks; ++h) {
                long header = words[h];
                int blockIndex = (int) (header >>> Integer.SIZE);
                int mask = packedMask(header);
                int at = blocks + packedRank(header);
                for (int shared = mask & operand.seek(blockIndex); shared != 0; shared &= shared - 1) {
                    int w3 = Integer.numberOfTrailingZeros(shared);
                    long word = words[at + rankBelow(mask, w3)] & operand.word(w3);
                    count += Long.bitCount(word);
                    if (stored < limit) {
                        stored = storeBits(word, ((blockIndex << SHIFT2) + w3) << SHIFT3,
                                indexes, stored, limit);
                    }
                }
            }
            return count;
        }
        return andCardinalityUnpacked(other.table, indexes, limit);
    }

    /**
     * {@link #andCardinality(IBitSet, int[], int)} of this unpacked set and
     * the unpacked set of {@code otherTable}: the words of a block are read
     * only if both sets have it.
     */
    private int andCardinalityUnpacked(long[][][] otherTable, int[] indexes, int limit) {
        long[][][] selfTable = table;
        int areas = Math.min(selfTable.length, otherTable.length);
        int count = 0;
        int stored = 0;
        for (int w1 = 0; w1 < areas; ++w1) {
            long[][] area = selfTable[w1];
            long[][] otherArea = otherTable[w1];
            if (area == null || otherArea == null) {
                continue;
            }
            // a block past the end of either area is absent
            int blocks = Math.min(area.length, otherArea.length);
            for (int w2 = 0; w2 < blocks; ++w2) {
                long[] block = area[w2];
                if (block == null) {
                    continue;
                }
                long[] otherBlock = otherArea[w2];
                if (otherBlock == null) {
                    continue;
                }
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    long word = block[w3] & otherBlock[w3];
                    if (word != 0) {
                        count += Long.bitCount(word);
                        if (stored < limit) {
                            stored = storeBits(word, bitIndex(w1, w2, w3), indexes, stored, limit);
                        }
                    }
                }
            }
        }
        return count;
    }

    /**
     * Stores the bits of {@code word}, ascending, at {@code indexes[stored]}
     * and after, up to {@code limit} stored in all.
     *
     * @param base the bit index of the first bit of the word
     * @return the number stored in all
     */
    private static int storeBits(long word, int base, int[] indexes, int stored, int limit) {
        int n = stored;
        for (long rest = word; rest != 0 && n < limit; rest &= rest - 1) {
            indexes[n++] = base + Long.numberOfTrailingZeros(rest);
        }
        return n;
    }

    /**
     * @return the number of words of {@code mask} below word {@code w3}:
     * the position of word {@code w3} among the words of a packed block.
     */
    private static int rankBelow(int mask, int w3) {
        return Integer.bitCount(mask & ((1 << w3) - 1));
    }

    @Override
    public IBitSet orDiff(IBitSet set) {
        if (this == set) {
            return new SparseBitSet();
        }
        if (!(set instanceof SparseBitSet other)) {
            return super.orDiff(set);
        }
        unpack();
        SparseBitSet diff = new SparseBitSet();
        if (other.packed != null
                ? orPacked(other.packed, other.packedBlocks, diff)
                : orTable(other.table, diff)) {
            // orTable writes the blocks of diff directly
            diff.invalidateState();
        }
        return diff;
    }

    /**
     * Ors the blocks of {@code source} into this set, area by area: each area
     * of this set (and of {@code diff}) is fetched or created once, a block of
     * {@code source} whose words are all zero is skipped without touching this
     * set, and a block is allocated only when it receives a non-zero word.
     * The state of this set is updated from each changed word; the caller
     * invalidates the state of {@code diff}.
     *
     * @param source the table of the set to or into this set
     * @param diff   if not {@code null}, a fresh set that receives the bits
     *               this call adds to this set
     * @return {@code true} if this set changed
     */
    private boolean orTable(long[][][] source, @Nullable SparseBitSet diff) {
        boolean changed = false;
        for (int w1 = 0; w1 < source.length; ++w1) {
            long[][] sourceArea = source[w1];
            if (sourceArea == null) {
                continue;
            }
            long[][] selfArea = w1 < table.length ? table[w1] : null;
            long[][] diffArea = null;
            for (int w2 = 0; w2 < sourceArea.length; ++w2) {
                long[] sourceBlock = sourceArea[w2];
                if (sourceBlock == null) {
                    continue;
                }
                long[] selfBlock = selfArea != null && w2 < selfArea.length ? selfArea[w2] : null;
                if (selfBlock == null) {
                    if (!isNonZeroBlock(sourceBlock)) {
                        continue;
                    }
                    if (selfArea == null || w2 >= selfArea.length) {
                        selfArea = getOrCreateArea(w1, w2);
                    }
                    selfBlock = sourceBlock.clone();
                    selfArea[w2] = selfBlock;
                    recordNewBlock(w1, w2, selfBlock);
                    changed = true;
                    if (diff != null) {
                        if (diffArea == null || w2 >= diffArea.length) {
                            diffArea = diff.getOrCreateArea(w1, w2);
                        }
                        diffArea[w2] = sourceBlock.clone();
                    }
                    continue;
                }
                long[] diffBlock = null;
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    long sourceWord = sourceBlock[w3];
                    long selfWord = selfBlock[w3];
                    long newWord = selfWord | sourceWord;
                    if (newWord != selfWord) {
                        selfBlock[w3] = newWord;
                        recordWord(wordIndex(w1, w2, w3), selfWord, newWord);
                        changed = true;
                        if (diff != null) {
                            if (diffBlock == null) {
                                if (diffArea == null || w2 >= diffArea.length) {
                                    diffArea = diff.getOrCreateArea(w1, w2);
                                }
                                diffBlock = diffArea[w2] = new long[LENGTH3];
                            }
                            diffBlock[w3] = sourceWord & ~selfWord;
                        }
                    }
                }
            }
        }
        return changed;
    }

    /**
     * {@link #orTable} with the words of a packed set ({@link #packed} and
     * its header count) as the source, read in place; makes the same
     * changes, state updates and difference.
     */
    private boolean orPacked(long[] source, int blocks, @Nullable SparseBitSet diff) {
        boolean changed = false;
        for (int h = 0; h < blocks; ++h) {
            long header = source[h];
            int blockIndex = (int) (header >>> Integer.SIZE);
            int w1 = blockIndex >> LEVEL2;
            int w2 = blockIndex & MASK2;
            int mask = packedMask(header);
            int at = blocks + packedRank(header);
            long[] selfBlock = getBlock(table, w1, w2);
            if (selfBlock == null) {
                selfBlock = getOrCreateBlock(w1, w2);
                long[] diffBlock = diff != null ? diff.getOrCreateBlock(w1, w2) : null;
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    if ((mask & (1 << w3)) != 0) {
                        selfBlock[w3] = source[at];
                        if (diffBlock != null) {
                            diffBlock[w3] = source[at];
                        }
                        ++at;
                    }
                }
                recordNewBlock(w1, w2, selfBlock);
                changed = true;
                continue;
            }
            long[] diffBlock = null;
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                if ((mask & (1 << w3)) == 0) {
                    continue;
                }
                long sourceWord = source[at++];
                long selfWord = selfBlock[w3];
                long newWord = selfWord | sourceWord;
                if (newWord != selfWord) {
                    selfBlock[w3] = newWord;
                    recordWord(wordIndex(w1, w2, w3), selfWord, newWord);
                    changed = true;
                    if (diff != null) {
                        if (diffBlock == null) {
                            diffBlock = diff.getOrCreateBlock(w1, w2);
                        }
                        diffBlock[w3] = sourceWord & ~selfWord;
                    }
                }
            }
        }
        return changed;
    }

    /**
     * Reads what {@code or(source)} would make of this set without changing
     * it: one pass over the words of {@code source}, starting from the
     * state of this set.
     *
     * @return the {@link #hashCode()} of the union in the low 32 bits and
     * its {@link #cardinality()} in the high 32 bits; see
     * {@link #unionHash(long)} and {@link #unionCardinality(long)}
     */
    public long orSummary(SparseBitSet source) {
        updateState();
        long rawHash = state.rawHash;
        int cardinality = state.cardinality;
        long[] sourceWords = source.packed;
        boolean selfPacked = packed != null;
        // the header of this packed set at or after the block of the walk
        int selfHeader = 0;
        if (sourceWords != null) {
            int blocks = source.packedBlocks;
            for (int h = 0; h < blocks; ++h) {
                long header = sourceWords[h];
                int blockIndex = (int) (header >>> Integer.SIZE);
                int firstWord = blockIndex << SHIFT2;
                int mask = packedMask(header);
                int at = blocks + packedRank(header);
                long[] selfBlock = null;
                int selfMask = 0;
                if (selfPacked) {
                    selfHeader = packedSeek(selfHeader, blockIndex);
                    selfMask = packedMaskAt(selfHeader, blockIndex);
                } else {
                    selfBlock = getBlock(table, blockIndex >> LEVEL2, blockIndex & MASK2);
                }
                int selfFirst = selfMask == 0 ? 0 : packedFirst(selfHeader);
                for (int rest = mask; rest != 0; rest &= rest - 1) {
                    int w3 = Integer.numberOfTrailingZeros(rest);
                    long sourceWord = sourceWords[at++];
                    int index = firstWord + w3;
                    long selfWord = selfBlock != null ? selfBlock[w3]
                            : packedBlockWord(selfMask, selfFirst, w3);
                    long newWord = selfWord | sourceWord;
                    if (newWord != selfWord) {
                        long weight = index + 1;
                        rawHash ^= (selfWord * weight) ^ (newWord * weight);
                        cardinality += Long.bitCount(newWord) - Long.bitCount(selfWord);
                    }
                }
            }
            return ((long) cardinality << Integer.SIZE) | (State.fold(rawHash) & 0xFFFFFFFFL);
        }
        long[][][] sourceTable = source.table;
        long[][][] selfTable = table;
        for (int w1 = 0; w1 < sourceTable.length; ++w1) {
            long[][] sourceArea = sourceTable[w1];
            if (sourceArea == null) {
                continue;
            }
            long[][] selfArea = selfTable != null && w1 < selfTable.length ? selfTable[w1] : null;
            for (int w2 = 0; w2 < sourceArea.length; ++w2) {
                long[] sourceBlock = sourceArea[w2];
                if (sourceBlock == null) {
                    continue;
                }
                long[] selfBlock = selfArea != null && w2 < selfArea.length ? selfArea[w2] : null;
                int selfMask = 0;
                if (selfPacked) {
                    int blockIndex = (w1 << LEVEL2) + w2;
                    selfHeader = packedSeek(selfHeader, blockIndex);
                    selfMask = packedMaskAt(selfHeader, blockIndex);
                }
                int selfFirst = selfMask == 0 ? 0 : packedFirst(selfHeader);
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    long sourceWord = sourceBlock[w3];
                    long selfWord = selfBlock != null ? selfBlock[w3]
                            : selfPacked && sourceWord != 0
                            ? packedBlockWord(selfMask, selfFirst, w3) : 0L;
                    long newWord = selfWord | sourceWord;
                    if (newWord != selfWord) {
                        long weight = wordIndex(w1, w2, w3) + 1;
                        rawHash ^= (selfWord * weight) ^ (newWord * weight);
                        cardinality += Long.bitCount(newWord) - Long.bitCount(selfWord);
                    }
                }
            }
        }
        return ((long) cardinality << Integer.SIZE) | (State.fold(rawHash) & 0xFFFFFFFFL);
    }

    /**
     * Reads what {@link #set(int) set} of each of {@code bitIndexes} would
     * make of this set without changing it: one pass over the given bits,
     * starting from the state of this set. An index may repeat or name a bit
     * this set holds already.
     *
     * @return the {@link #hashCode()} of the result in the low 32 bits and
     * its {@link #cardinality()} in the high 32 bits, as {@link #orSummary}
     * @throws IndexOutOfBoundsException if an index is negative or
     *                                   {@link Integer#MAX_VALUE}, which
     *                                   {@link #set(int)} refuses too
     */
    public long setSummary(int[] bitIndexes) {
        updateState();
        long rawHash = state.rawHash;
        int cardinality = state.cardinality;
        for (int i = 0; i < bitIndexes.length; ++i) {
            int bitIndex = bitIndexes[i];
            if ((bitIndex + 1) < 1) {
                throw new IndexOutOfBoundsException("bitIndex=" + bitIndex);
            }
            int index = wordIndex(bitIndex);
            long selfWord = wordAt(index);
            // the word as the bits before this one in the same word left it
            for (int j = 0; j < i; ++j) {
                if (wordIndex(bitIndexes[j]) == index) {
                    selfWord |= 1L << bitIndexes[j];
                }
            }
            long newWord = selfWord | (1L << bitIndex);
            if (newWord != selfWord) {
                long weight = index + 1;
                rawHash ^= (selfWord * weight) ^ (newWord * weight);
                ++cardinality;
            }
        }
        return ((long) cardinality << Integer.SIZE) | (State.fold(rawHash) & 0xFFFFFFFFL);
    }

    /**
     * @return the hash code of the union in a result of {@link #orSummary}.
     */
    public static int unionHash(long summary) {
        return (int) summary;
    }

    /**
     * @return the cardinality of the union in a result of {@link #orSummary}.
     */
    public static int unionCardinality(long summary) {
        return (int) (summary >>> Integer.SIZE);
    }

    /**
     * @return a new set of the bits of this set that {@code other} does not
     * hold; neither set changes.
     */
    public SparseBitSet minus(SparseBitSet other) {
        long[] words = packed;
        SparseBitSet result = new SparseBitSet(new State());
        // its table and areas are created and grown by getOrCreateArea, so
        // the result has the table and area lengths of a set built bit by bit
        boolean otherPacked = other.packed != null;
        // the header of other at or after the block of the walk, if packed
        int otherHeader = 0;
        if (words != null) {
            // both sets are read in place
            for (int h = 0; h < packedBlocks; ++h) {
                long header = words[h];
                int blockIndex = (int) (header >>> Integer.SIZE);
                int mask = packedMask(header);
                int at = packedBlocks + packedRank(header);
                long[] otherBlock = null;
                int otherMask = 0;
                if (otherPacked) {
                    otherHeader = other.packedSeek(otherHeader, blockIndex);
                    otherMask = other.packedMaskAt(otherHeader, blockIndex);
                } else {
                    otherBlock = getBlock(other.table, blockIndex >> LEVEL2, blockIndex & MASK2);
                }
                int otherFirst = otherMask == 0 ? 0 : other.packedFirst(otherHeader);
                long[] resultBlock = null;
                for (int rest = mask; rest != 0; rest &= rest - 1) {
                    int w3 = Integer.numberOfTrailingZeros(rest);
                    long word = words[at++] & ~(otherBlock != null ? otherBlock[w3]
                            : other.packedBlockWord(otherMask, otherFirst, w3));
                    if (word != 0) {
                        if (resultBlock == null) {
                            int w2 = blockIndex & MASK2;
                            resultBlock = result.getOrCreateArea(blockIndex >> LEVEL2, w2)[w2]
                                    = new long[LENGTH3];
                        }
                        resultBlock[w3] = word;
                    }
                }
            }
        } else {
            // other is read in place, packed or not
            for (int w1 = 0; w1 < table.length; ++w1) {
                long[][] area = table[w1];
                if (area == null) {
                    continue;
                }
                long[][] resultArea = null;
                for (int w2 = 0; w2 < area.length; ++w2) {
                    long[] block = area[w2];
                    if (block == null) {
                        continue;
                    }
                    long[] otherBlock = otherPacked ? null : getBlock(other.table, w1, w2);
                    int otherMask = 0;
                    if (otherPacked) {
                        int blockIndex = (w1 << LEVEL2) + w2;
                        otherHeader = other.packedSeek(otherHeader, blockIndex);
                        otherMask = other.packedMaskAt(otherHeader, blockIndex);
                    }
                    int otherFirst = otherMask == 0 ? 0 : other.packedFirst(otherHeader);
                    long[] resultBlock = null;
                    for (int w3 = 0; w3 < LENGTH3; ++w3) {
                        long word = otherBlock != null ? block[w3] & ~otherBlock[w3]
                                : otherPacked && block[w3] != 0
                                ? block[w3] & ~other.packedBlockWord(otherMask, otherFirst, w3)
                                : block[w3];
                        if (word != 0) {
                            if (resultBlock == null) {
                                if (resultArea == null || w2 >= resultArea.length) {
                                    // created, or replaced by a longer copy
                                    resultArea = result.getOrCreateArea(w1, w2);
                                }
                                resultBlock = resultArea[w2] = new long[LENGTH3];
                            }
                            resultBlock[w3] = word;
                        }
                    }
                }
            }
        }
        return result;
    }

    /**
     * @return a new set of the bits that both this set and {@code other}
     * hold: the set that {@link #copy()} of this set and then
     * {@link #and and(other)} on the copy make, not packed and without an
     * all-zero block. Neither set changes; a packed set is read in place.
     */
    public SparseBitSet intersection(SparseBitSet other) {
        if (packed == null && other.packed != null) {
            // the packed set is walked, the other one is read word by word
            return other.intersection(this);
        }
        SparseBitSet result = new SparseBitSet();
        long[] words = packed;
        if (words != null) {
            OperandCursor operand = new OperandCursor(other);
            for (int h = 0; h < packedBlocks; ++h) {
                long header = words[h];
                int blockIndex = (int) (header >>> Integer.SIZE);
                int mask = packedMask(header);
                int at = packedBlocks + packedRank(header);
                long[] resultBlock = null;
                for (int shared = mask & operand.seek(blockIndex); shared != 0; shared &= shared - 1) {
                    int w3 = Integer.numberOfTrailingZeros(shared);
                    long word = words[at + rankBelow(mask, w3)] & operand.word(w3);
                    if (word != 0) {
                        if (resultBlock == null) {
                            resultBlock = result.getOrCreateBlock(
                                    blockIndex >> LEVEL2, blockIndex & MASK2);
                        }
                        resultBlock[w3] = word;
                    }
                }
            }
        } else {
            long[][][] otherTable = other.table;
            int areas = Math.min(table.length, otherTable.length);
            for (int w1 = 0; w1 < areas; ++w1) {
                long[][] area = table[w1];
                long[][] otherArea = otherTable[w1];
                if (area == null || otherArea == null) {
                    continue;
                }
                // a block past the end of either area is absent
                int blocks = Math.min(area.length, otherArea.length);
                for (int w2 = 0; w2 < blocks; ++w2) {
                    long[] block = area[w2];
                    long[] otherBlock = otherArea[w2];
                    if (block == null || otherBlock == null) {
                        continue;
                    }
                    long[] resultBlock = null;
                    for (int w3 = 0; w3 < LENGTH3; ++w3) {
                        long word = block[w3] & otherBlock[w3];
                        if (word != 0) {
                            if (resultBlock == null) {
                                resultBlock = result.getOrCreateBlock(w1, w2);
                            }
                            resultBlock[w3] = word;
                        }
                    }
                }
            }
        }
        // the blocks were written directly
        result.invalidateState();
        return result;
    }

    /**
     * An empty set of one area, as {@link #SparseBitSet()} makes it, but
     * with the given (invalid) state and without the pass that computes it,
     * for a result that writes its areas and blocks directly.
     */
    private SparseBitSet(State state) {
        this.state = state;
        resize(0);
    }

    @Override
    public boolean xor(IBitSet set) {
        if (this == set) {
            boolean changed = !isEmpty();
            clear();
            return changed;
        }
        if (!(set instanceof SparseBitSet other)) {
            return super.xor(set);
        }
        return iterateBlocks(this, other, new XorAction(this));
    }

    private static class XorAction extends ChangeAction {

        private XorAction(SparseBitSet self) {
            super(self);
        }

        @Override
        boolean accept(int w1, int w2, long[] selfBlock, long[] iteratedBlock) {
            boolean isZero = true;
            boolean changed = false;
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                long iteratedWord = iteratedBlock[w3];
                if (iteratedWord != 0) {
                    isZero = false;
                    if (selfBlock == null) {
                        selfBlock = self.getOrCreateBlock(w1, w2);
                    }
                    long selfWord = selfBlock[w3];
                    long newWord = selfWord ^ iteratedWord;
                    if (selfWord != newWord) {
                        selfBlock[w3] = newWord;
                        changed = true;
                    }
                } else if (selfBlock != null && selfBlock[w3] != 0) {
                    isZero = false;
                }
            }
            this.changed |= changed;
            return isZero;
        }
    }

    @Override
    public void clear() {
        unpack();
        clearTable(0);
    }

    @Override
    public boolean isEmpty() {
        updateState();
        return state.cardinality == 0;
    }

    @Override
    public int length() {
        updateState();
        return state.length();
    }

    @Override
    public int size() {
        updateState();
        return state.size();
    }

    @Override
    public int cardinality() {
        updateState();
        return state.cardinality;
    }

    @Override
    public int hashCode() {
        updateState();
        return state.hash();
    }

    @Override
    public boolean equals(Object o) {
        if (this == o) {
            return true;
        }
        if (o == null || getClass() != o.getClass()) {
            return false;
        }
        SparseBitSet that = (SparseBitSet) o;
        return cardinality() == that.cardinality() && contains(that);
    }

    @Override
    public SparseBitSet copy() {
        if (packed != null) {
            return copyPacked();
        }
        SparseBitSet copy = new SparseBitSet();
        copy.or(this);
        return copy;
    }

    /**
     * Packs the bits of this set into one array that holds only its non-zero
     * words: for each block with a non-zero word, in ascending block order,
     * a header {@code (blockIndex << 32) | wordMask} (bit {@code w3} of the
     * mask set when word {@code w3} of the block is non-zero), followed by
     * the non-zero words of the block in ascending order. The bits between
     * the mask and the block index are 0, except that every header whose
     * number is a multiple of {@link #PACKED_STRIDE} holds there its distance
     * in words to the header {@code PACKED_STRIDE} blocks later, if there is
     * one (a link, read by {@link #toPackedHeader}), and every one whose
     * number is a multiple of {@code PACKED_STRIDE * PACKED_FAR_LINKS}, above
     * the link, its distance to the header as many blocks later, if there is
     * one (a far link). Equal sets give equal arrays.
     * {@link #ofPacked(long[])} restores an equal set.
     *
     * @return the packed words; empty when this set is empty
     */
    public long[] toPacked() {
        long[] packedWords = packed;
        if (packedWords != null) {
            long[] result = new long[packedWords.length];
            int at = 0;
            int linkFrom = 0;
            int farFrom = 0;
            for (int h = 0; h < packedBlocks; ++h) {
                linkFrom = linkTo(result, linkFrom, h, at);
                farFrom = linkFarTo(result, farFrom, h, at);
                long header = packedWords[h];
                int n = Integer.bitCount(packedMask(header));
                result[at++] = (header & 0xFFFFFFFF00000000L) | packedMask(header);
                System.arraycopy(packedWords, packedBlocks + packedRank(header), result, at, n);
                at += n;
            }
            return result;
        }
        long[] packed = new long[packedLength()];
        int at = 0;
        int linkFrom = 0;
        int farFrom = 0;
        int blocks = 0;
        for (int w1 = 0; w1 < table.length; ++w1) {
            long[][] area = table[w1];
            if (area == null) {
                continue;
            }
            for (int w2 = 0; w2 < area.length; ++w2) {
                long[] block = area[w2];
                if (block == null) {
                    continue;
                }
                int header = at;
                long mask = 0;
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    if (block[w3] != 0) {
                        mask |= 1L << w3;
                        packed[++at] = block[w3];
                    }
                }
                if (mask != 0) {
                    packed[header] = ((long) ((w1 << LEVEL2) + w2) << Integer.SIZE) | mask;
                    linkFrom = linkTo(packed, linkFrom, blocks, header);
                    farFrom = linkFarTo(packed, farFrom, blocks, header);
                    ++blocks;
                    ++at;
                }
            }
        }
        return packed;
    }

    /**
     * @return the length of {@link #toPacked()} for this set, computed
     * without copying or allocating
     */
    public int packedLength() {
        long[] packedWords = packed;
        if (packedWords != null) {
            return packedWords.length;
        }
        int length = 0;
        for (long[][] area : table) {
            if (area != null) {
                for (long[] block : area) {
                    int words = block == null ? 0 : nonZeroWords(block);
                    if (words != 0) {
                        length += 1 + words;
                    }
                }
            }
        }
        return length;
    }

    /**
     * Restores a set from the array written by {@link #toPacked()}.
     *
     * @param packed the packed words
     * @return a new set equal to the packed one
     */
    public static SparseBitSet ofPacked(long[] packed) {
        SparseBitSet set = new SparseBitSet();
        int at = 0;
        while (at < packed.length) {
            long header = packed[at++];
            int blockIndex = (int) (header >>> Integer.SIZE);
            int mask = packedMask(header);
            long[] block = set.getOrCreateBlock(blockIndex >> LEVEL2, blockIndex & MASK2);
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                if ((mask & (1 << w3)) != 0) {
                    block[w3] = packed[at++];
                }
            }
        }
        set.invalidateState();
        return set;
    }

    /**
     * Stores the bits of this set in one array of its non-zero words (see
     * {@link #packed}) in place of its blocks, which costs a fraction of the
     * memory of a set whose blocks hold few non-zero words. The set keeps its
     * contents and state. Queries of single bits, iteration, containment,
     * copies, {@link #orSummary}, {@link #minus}, {@link #updateMemoAndCount},
     * {@link #forEachAnd} and the packed set as the operand of {@link #or}
     * and {@link #orDiff} work on the packed words;
     * any other operation first restores the blocks.
     * Does nothing if this set is packed, or holds more non-zero words than
     * a header can count.
     */
    public void pack() {
        if (packed != null) {
            return;
        }
        updateState();
        int blocks = 0;
        long words = 0;
        for (long[][] area : table) {
            if (area != null) {
                for (long[] block : area) {
                    int n = block == null ? 0 : nonZeroWords(block);
                    if (n != 0) {
                        ++blocks;
                        words += n;
                    }
                }
            }
        }
        if (words > MAX_PACKED_RANK) {
            return;
        }
        long[] result = new long[blocks + (int) words];
        int header = 0;
        int at = blocks;
        for (int w1 = 0; w1 < table.length; ++w1) {
            long[][] area = table[w1];
            if (area == null) {
                continue;
            }
            for (int w2 = 0; w2 < area.length; ++w2) {
                long[] block = area[w2];
                if (block == null) {
                    continue;
                }
                long rank = at - blocks;
                long mask = 0;
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    if (block[w3] != 0) {
                        mask |= 1L << w3;
                        result[at++] = block[w3];
                    }
                }
                if (mask != 0) {
                    result[header++] = ((long) ((w1 << LEVEL2) + w2) << Integer.SIZE)
                            | (rank << LENGTH3) | mask;
                }
            }
        }
        packed = result;
        packedBlocks = blocks;
        table = null;
    }

    /**
     * @return {@code true} if this set is packed (see {@link #pack()}).
     */
    public boolean isPacked() {
        return packed != null;
    }

    /**
     * The packed words of a packed set (see {@link #pack()}), held by
     * reference. Packed words are never written once a set is packed (a
     * change restores the blocks and drops the words), so a snapshot keeps
     * the contents of the set at the time it was taken, whatever happens to
     * the set later.
     */
    public static final class PackedSnapshot {

        private final long[] words;

        private final int blocks;

        private PackedSnapshot(long[] words, int blocks) {
            this.words = words;
            this.blocks = blocks;
        }

        /**
         * @return the number of words held, headers included.
         */
        public int length() {
            return words.length;
        }

        /**
         * @return the {@link SparseBitSet#packedKey()} of the set at the
         * time the snapshot was taken
         */
        public Object key() {
            return words;
        }

        /**
         * Adds the storage shape of the snapshotted packed words to
         * {@code shape}, as {@link SparseBitSet#addShape(long[])} does for
         * a packed set. A measurement: reads the words only.
         *
         * @param shape an array of at least {@link #SHAPE_LENGTH} elements
         */
        public void addShape(long[] shape) {
            addPackedShape(words, blocks, shape);
        }
    }

    /**
     * @return a snapshot of the packed words of this set, which shares them
     * instead of copying them, or {@code null} if this set is not packed.
     */
    public @Nullable PackedSnapshot packedSnapshot() {
        long[] words = packed;
        return words == null ? null : new PackedSnapshot(words, packedBlocks);
    }

    /**
     * @return an object to compare by identity: two sets of one key hold the
     * same bits, whenever the key was read, as packed words are never
     * written; {@code null} if this set is not packed. It must not be
     * written to.
     */
    public @Nullable Object packedKey() {
        return packed;
    }

    /**
     * Restores a set from a snapshot of the packed words of a set: the
     * result equals what {@link #ofPacked(long[]) ofPacked(s.toPacked())}
     * makes of that set {@code s}, blocks and state included. The shared
     * words are only read.
     *
     * @param snapshot the snapshot of {@link #packedSnapshot()}
     * @return a new set equal to the snapshotted one
     */
    public static SparseBitSet ofSnapshot(PackedSnapshot snapshot) {
        SparseBitSet set = new SparseBitSet();
        set.fillFromPacked(snapshot.words, snapshot.blocks);
        set.invalidateState();
        return set;
    }

    /**
     * Tells whether a packed set holds every bit of {@code other} without
     * restoring it: the words are only read.
     *
     * @param packed the words of {@link #toPacked()}
     * @return {@code true} if every bit of {@code other} is set in the set
     * that {@code packed} holds
     */
    public static boolean packedContains(long[] packed, SparseBitSet other) {
        return other.isCoveredBy(new PackedReader(packed, PackedReader.TO_PACKED));
    }

    /**
     * {@link #packedContains(long[], SparseBitSet)} for single bits.
     *
     * @param packed     the words of {@link #toPacked()}
     * @param bitIndexes the bits; sorted in place
     * @return {@code true} if every bit of {@code bitIndexes} is set in the
     * set that {@code packed} holds
     */
    public static boolean packedContains(long[] packed, int[] bitIndexes) {
        return new PackedReader(packed, PackedReader.TO_PACKED).coversBits(bitIndexes);
    }

    /**
     * {@link #packedContains(long[], SparseBitSet)} for the words of a
     * snapshot of {@link #packedSnapshot()}; the shared words are only read.
     */
    public static boolean packedContains(PackedSnapshot snapshot, SparseBitSet other) {
        long[] words = snapshot.words;
        // made before the early answers, so that its class is loaded at the
        // first test: a load from a jar draws an identity hash code
        PackedReader reader = new PackedReader(words, snapshot.blocks);
        if (words == other.packed) {
            return true;
        }
        if (other.packed != null && other.packedBlocks != 0 && snapshot.blocks != 0
                && (int) (words[snapshot.blocks - 1] >>> Integer.SIZE)
                < (int) (other.packed[other.packedBlocks - 1] >>> Integer.SIZE)) {
            // other goes on past the last block
            return false;
        }
        return other.isCoveredBy(reader);
    }

    /**
     * {@link #packedContains(long[], int[])} for the words of a snapshot of
     * {@link #packedSnapshot()}; the shared words are only read.
     *
     * @param bitIndexes the bits; sorted in place
     */
    public static boolean packedContains(PackedSnapshot snapshot, int[] bitIndexes) {
        return new PackedReader(snapshot.words, snapshot.blocks).coversBits(bitIndexes);
    }

    /**
     * Ors the bits of {@code other} into the words of {@link #toPacked()} in
     * place, if every non-zero word of {@code other} falls into a non-zero
     * word of {@code packed}: the headers and the length stay as they are.
     * Writes nothing otherwise.
     *
     * @param packed the words of {@link #toPacked()}; the caller holds the
     *               only reference to them
     * @return {@code true} if the bits were ored in, {@code false} if
     * {@code packed} is unchanged because a bit falls outside its non-zero
     * words
     */
    public static boolean packedOrInPlace(long[] packed, SparseBitSet other) {
        return orInPlace(packed, BlockCursor.of(other));
    }

    /**
     * {@link #packedOrInPlace(long[], SparseBitSet)} for single bits.
     *
     * @param bitIndexes the bits; sorted in place
     */
    public static boolean packedOrInPlace(long[] packed, int[] bitIndexes) {
        Arrays.sort(bitIndexes);
        return orInPlace(packed, BlockCursor.ofBits(bitIndexes));
    }

    /**
     * Never returns {@code packed} itself, even if {@code other} adds nothing to it.
     *
     * @param packed the words of {@link #toPacked()}, with the links of
     *               {@link #toPacked()}; only read
     * @return a new array in the layout of {@link #toPacked()} of the union
     * of the set that {@code packed} holds and {@code other}: the words of
     * {@code ofPacked(packed)} after {@code or(other)}
     */
    public static long[] packedUnion(long[] packed, SparseBitSet other) {
        return union(packed, BlockCursor.of(other));
    }

    /**
     * {@link #packedUnion(long[], SparseBitSet)} with single bits.
     *
     * @param bitIndexes the bits; sorted in place
     */
    public static long[] packedUnion(long[] packed, int[] bitIndexes) {
        Arrays.sort(bitIndexes);
        return union(packed, BlockCursor.ofBits(bitIndexes));
    }

    /**
     * {@link #packedUnion(long[], SparseBitSet)} for the words of a snapshot
     * of {@link #packedSnapshot()}; the shared words are only read.
     */
    public static long[] packedUnion(PackedSnapshot snapshot, SparseBitSet other) {
        return union(BlockCursor.ofPacked(snapshot.words, snapshot.blocks), BlockCursor.of(other));
    }

    /**
     * {@link #packedUnion(PackedSnapshot, SparseBitSet)} with single bits.
     *
     * @param bitIndexes the bits; sorted in place
     */
    public static long[] packedUnion(PackedSnapshot snapshot, int[] bitIndexes) {
        Arrays.sort(bitIndexes);
        return union(BlockCursor.ofPacked(snapshot.words, snapshot.blocks),
                BlockCursor.ofBits(bitIndexes));
    }

    /**
     * Checks that every block of {@code other} fits into the non-zero words
     * of {@code packed}, then ors it in; a failed check writes nothing.
     */
    private static boolean orInPlace(long[] packed, BlockCursor other) {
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
        orFitting(packed, other);
        return true;
    }

    /**
     * Ors the blocks of {@code other}, each of which fits into the non-zero
     * words of {@code packed}, into those words.
     */
    private static void orFitting(long[] packed, BlockCursor other) {
        int at = 0;
        while (other.next()) {
            at = toPackedHeader(packed, at, other.blockIndex);
            int mask = packedMask(packed[at]);
            int word = other.wordAt;
            for (int rest = other.mask; rest != 0; rest &= rest - 1) {
                int below = (rest & -rest) - 1;
                packed[at + 1 + Integer.bitCount(mask & below)] |= other.words[word++];
            }
        }
    }

    /**
     * @param at the index of a header of {@code packed} (layout of
     *           {@link #toPacked()}) not after the one sought, or its length
     * @return the index of the first header whose block index is at least
     * {@code blockIndex}, or the length of {@code packed} if there is none
     */
    private static int toPackedHeader(long[] packed, int at, int blockIndex) {
        int i = at;
        while (i < packed.length) {
            long header = packed[i];
            if ((int) (header >>> Integer.SIZE) >= blockIndex) {
                break;
            }
            // the headers before a link's target have smaller block indexes
            // than the target, so none of them is the one sought
            int link = packedLink(header);
            if (link == 0 || (int) (packed[i + link] >>> Integer.SIZE) > blockIndex) {
                i += toPackedBlockLength(header);
                continue;
            }
            int farLink = packedFarLink(header);
            i += farLink != 0 && (int) (packed[i + farLink] >>> Integer.SIZE) <= blockIndex
                    ? farLink
                    : link;
        }
        return i;
    }

    /**
     * {@link #toPackedHeader} for a walk over nondecreasing block indexes:
     * keeps the last linked headers passed, so that a search that starts
     * between two of them takes their links at once.
     *
     * @param cursor 0, or the answer for an earlier block index of the walk
     * @return the {@link #toPackedCursor} of the first header whose block
     * index is at least {@code blockIndex}, or of the length of
     * {@code packed} if there is none
     */
    private static long seekToPacked(long[] packed, long cursor, int blockIndex) {
        int at = (int) cursor;
        if (at == packed.length || (int) (packed[at] >>> Integer.SIZE) >= blockIndex) {
            return cursor;
        }
        int near = at - ((int) (cursor >>> Integer.SIZE) & (1 << PACKED_NEAR_SIZE) - 1);
        int far = near - (int) (cursor >>> Integer.SIZE + PACKED_NEAR_SIZE);
        int link = packedLink(packed[near]);
        // the far link is read only where the link is taken: a search that
        // ends before the next linked header reads one target
        if (link != 0 && (int) (packed[near + link] >>> Integer.SIZE) <= blockIndex) {
            near += link;
            link = packedFarLink(packed[far]);
            while (link != 0 && (int) (packed[far + link] >>> Integer.SIZE) <= blockIndex) {
                far += link;
                near = far;
                link = packedFarLink(packed[far]);
            }
            link = packedLink(packed[near]);
            while (link != 0 && (int) (packed[near + link] >>> Integer.SIZE) <= blockIndex) {
                near += link;
                link = packedLink(packed[near]);
            }
            at = near;
        }
        while (at < packed.length && (int) (packed[at] >>> Integer.SIZE) < blockIndex) {
            at += toPackedBlockLength(packed[at]);
        }
        return toPackedCursor(at, near, far);
    }

    /**
     * @param at   the index of a header, or the length of the words
     * @param near the index of a header not after {@code at} whose number is
     *             a multiple of {@link #PACKED_STRIDE}; {@code at} is not
     *             after the header it links to
     * @param far  the index of the last header not after {@code near} whose
     *             number is a multiple of
     *             {@code PACKED_STRIDE * PACKED_FAR_LINKS}
     * @return the three in one value: {@code at} in the low half, then
     * {@code at - near} in {@link #PACKED_NEAR_SIZE} bits, then
     * {@code near - far}
     */
    private static long toPackedCursor(int at, int near, int far) {
        return (long) ((near - far) << PACKED_NEAR_SIZE | (at - near)) << Integer.SIZE | at;
    }

    /**
     * @param header a header of the layout of {@link #toPacked()}
     * @return the length of its block there: the header and its words
     */
    public static int toPackedBlockLength(long header) {
        return 1 + Integer.bitCount(packedMask(header));
    }

    /**
     * The hash of the words without their links: {@link Arrays#hashCode(long[])}
     * of all words, less what the links add to it, read along the links.
     *
     * @param packed the words of {@link #toPacked()}; only read
     * @return the {@link Arrays#hashCode(long[])} of {@code packed} with the
     * links of its headers set to 0
     */
    public static int toPackedHash(long[] packed) {
        // what the links up to the current header add, scaled to its index
        int added = 0;
        int at = 0;
        while (at < packed.length) {
            long header = packed[at];
            int link = packedLink(header);
            if (link == 0) {
                break;
            }
            long unlinked = header & ~PACKED_LINKS;
            added += Long.hashCode(header) - Long.hashCode(unlinked);
            added *= powerOf31(link);
            at += link;
        }
        int hash = Arrays.hashCode(packed);
        return added == 0 ? hash : hash - added * powerOf31(packed.length - 1 - at);
    }

    /**
     * @return 31 to the power of {@code exponent}, which is at least 0, in
     * the arithmetic of {@code int}
     */
    private static int powerOf31(int exponent) {
        int power = 1;
        int factor = 31;
        for (int rest = exponent; rest != 0; rest >>>= 1) {
            if ((rest & 1) != 0) {
                power *= factor;
            }
            factor *= factor;
        }
        return power;
    }

    /**
     * @return the link of a header of the layout of {@link #toPacked()}: its
     * distance to the header it links to, or 0 if it holds no link
     */
    private static int packedLink(long header) {
        return (int) header >>> LENGTH3 & ((1 << PACKED_LINK_SIZE) - 1);
    }

    /**
     * @return the far link of a header of the layout of {@link #toPacked()}:
     * its distance to the header it links to, or 0 if it holds no far link;
     * a header that holds one holds a link too
     */
    private static int packedFarLink(long header) {
        return (int) header >>> LENGTH3 + PACKED_LINK_SIZE;
    }

    /**
     * Writes the link to header number {@code block} of {@code packed}
     * (layout of {@link #toPacked()}), at index {@code at}, if one links to
     * it. Called for every header in ascending order.
     *
     * @param from the index of the last header before {@code block} whose
     *             number is a multiple of {@link #PACKED_STRIDE}: the answer
     *             of the call before
     * @return {@code from} for the next call
     */
    private static int linkTo(long[] packed, int from, int block, int at) {
        if ((block & (PACKED_STRIDE - 1)) != 0) {
            return from;
        }
        if (block != 0) {
            assert packedLink(packed[from]) == 0 : "header " + from + " holds a link";
            packed[from] |= (long) (at - from) << LENGTH3;
        }
        return at;
    }

    /**
     * {@link #linkTo} for the far link to header number {@code block}.
     *
     * @param from the index of the last header before {@code block} whose
     *             number is a multiple of
     *             {@code PACKED_STRIDE * PACKED_FAR_LINKS}, which holds no
     *             far link: the answer of the call before
     * @return {@code from} for the next call
     */
    private static int linkFarTo(long[] packed, int from, int block, int at) {
        if ((block & (PACKED_STRIDE * PACKED_FAR_LINKS - 1)) != 0) {
            return from;
        }
        if (block != 0) {
            assert packedFarLink(packed[from]) == 0 : "header " + from + " holds a far link";
            packed[from] |= (long) (at - from) << LENGTH3 + PACKED_LINK_SIZE;
        }
        return at;
    }

    /**
     * Walks only the blocks of {@code other}, once to size the result and
     * once to write it; the blocks of {@code packed} between them are copied
     * as they are. The links are written again from the first added word on,
     * as an added word or block moves the headers after it.
     *
     * @param packed the words of {@link #toPacked()}, with the links of
     *               {@link #toPacked()}: those before the first added word
     *               are copied as they are; only read
     * @return the union in the layout of {@link #toPacked()}, a new array
     */
    private static long[] union(long[] packed, BlockCursor other) {
        // words of more blocks than a stride: the first header holds a link
        assert packed.length <= PACKED_STRIDE * (1 + LENGTH3) || packedLink(packed[0]) != 0
                : "packed words without links";
        int added = 0;
        // the header of packed at which the first word or block is added
        int firstAdded = -1;
        int at = 0;
        while (other.next()) {
            at = toPackedHeader(packed, at, other.blockIndex);
            int held = packedMaskOf(packed, at, other.blockIndex);
            int words = (held == 0 ? 1 : 0) + Integer.bitCount(other.mask & ~held);
            if (words != 0) {
                if (added == 0) {
                    firstAdded = at;
                }
                added += words;
            }
        }
        other.reset();
        if (added == 0) {
            long[] result = packed.clone();
            orFitting(result, other);
            return result;
        }
        long[] result = new long[packed.length + added];
        int from = 0;
        int to = 0;
        at = 0;
        while (other.next()) {
            // sought from the last header found, which may hold a link, and
            // not from the first word that is not copied yet
            at = toPackedHeader(packed, at, other.blockIndex);
            if (at != from) {
                System.arraycopy(packed, from, result, to, at - from);
                to += at - from;
            }
            int held = packedMaskOf(packed, at, other.blockIndex);
            // a held header keeps its link, which relink clears if it moved
            result[to++] = held != 0
                    ? packed[at] | other.mask
                    : ((long) other.blockIndex << Integer.SIZE) | other.mask;
            to = putWords(result, to, packed, at + 1, held, other, other.mask);
            from = held != 0 ? at + 1 + Integer.bitCount(held) : at;
        }
        System.arraycopy(packed, from, result, to, packed.length - from);
        relink(result, farHeaderAt(packed, firstAdded), firstAdded);
        return result;
    }

    /**
     * @param at the {@link #toPackedHeader} of {@code blockIndex}
     * @return the mask of the block {@code blockIndex} of {@code packed}
     * (layout of {@link #toPacked()}), 0 if it has no such block
     */
    private static int packedMaskOf(long[] packed, int at, int blockIndex) {
        return at < packed.length && (int) (packed[at] >>> Integer.SIZE) == blockIndex
                ? packedMask(packed[at])
                : 0;
    }

    /**
     * Writes the words of a block of a union to {@code result} from
     * {@code to} on.
     *
     * @param a     holds the words of one side from {@code aAt} on, one per
     *              bit of {@code aMask}
     * @param b     at the block of the other side
     * @param bMask the mask of {@code b}, or 0 if it has no such block
     * @return the index after the last word written
     */
    private static int putWords(long[] result, int to, long[] a, int aAt, int aMask,
                                BlockCursor b, int bMask) {
        if (aMask == 0) {
            int n = Integer.bitCount(bMask);
            System.arraycopy(b.words, b.wordAt, result, to, n);
            return to + n;
        }
        int at = to;
        int nextA = aAt;
        int nextB = b.wordAt;
        for (int rest = aMask | bMask; rest != 0; rest &= rest - 1) {
            int bit = rest & -rest;
            long word = 0;
            if ((aMask & bit) != 0) {
                word = a[nextA++];
            }
            if ((bMask & bit) != 0) {
                word |= b.words[nextB++];
            }
            result[at++] = word;
        }
        return at;
    }

    /**
     * @param at the index of a header of {@code packed} (layout of
     *           {@link #toPacked()}), or its length
     * @return the index of the last header not after {@code at} whose number
     * is a multiple of {@code PACKED_STRIDE * PACKED_FAR_LINKS}, or 0 if
     * {@code packed} is empty
     */
    private static int farHeaderAt(long[] packed, int at) {
        int far = 0;
        while (far < at) {
            int link = packedFarLink(packed[far]);
            if (link == 0 || far + link > at) {
                break;
            }
            far += link;
        }
        return far;
    }

    /**
     * Writes the links of {@code packed} (layout of {@link #toPacked()})
     * again that go past {@code firstAdded}, where a word or block was added.
     *
     * @param far        the {@link #farHeaderAt} of {@code firstAdded}, read
     *                   before the addition
     * @param firstAdded the index of a header; the links of those before it
     *                   are right unless they go past it
     */
    private static void relink(long[] packed, int far, int firstAdded) {
        // the last header not after firstAdded that may hold a link, and the
        // headers between far and it
        int at = far;
        int blocks = 0;
        while (at < firstAdded) {
            int link = packedLink(packed[at]);
            if (link == 0 || at + link > firstAdded) {
                break;
            }
            at += link;
            blocks += PACKED_STRIDE;
        }
        int linkFrom = at;
        int farFrom = far;
        packed[far] &= ~PACKED_LINKS | packedLink(packed[far]) << LENGTH3;
        while (at < packed.length) {
            long header = packed[at];
            if ((header & PACKED_LINKS) != 0) {
                packed[at] = header & ~PACKED_LINKS;
            }
            linkFrom = linkTo(packed, linkFrom, blocks, at);
            farFrom = linkFarTo(packed, farFrom, blocks++, at);
            at += toPackedBlockLength(header);
        }
    }

    /**
     * Merges the blocks of two cursors in ascending block order: one pass
     * to size the result, one to write it.
     *
     * @return the union in the layout of {@link #toPacked()}
     */
    private static long[] union(BlockCursor a, BlockCursor b) {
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
            farFrom = linkFarTo(result, farFrom, blocks++, at);
            int blockA = hasA ? a.blockIndex : Integer.MAX_VALUE;
            int blockB = hasB ? b.blockIndex : Integer.MAX_VALUE;
            boolean takeA = blockA <= blockB;
            boolean takeB = blockB <= blockA;
            int mask = (takeA ? a.mask : 0) | (takeB ? b.mask : 0);
            result[at++] = ((long) Math.min(blockA, blockB) << Integer.SIZE) | mask;
            at = putWords(result, at, a.words, a.wordAt, takeA ? a.mask : 0,
                    b, takeB ? b.mask : 0);
            if (takeA) {
                hasA = a.next();
            }
            if (takeB) {
                hasB = b.next();
            }
        }
        return result;
    }

    /**
     * Walks the blocks that hold a non-zero word, in ascending block order,
     * of packed words in the layout of {@link #pack()}, of the blocks of a
     * set, or of sorted single bits. It never writes what it walks.
     */
    private static final class BlockCursor {

        private final long @Nullable [] packedWords;

        /**
         * The headers of {@link #packedWords}.
         */
        private final int headers;

        private final long @Nullable [][][] table;

        private final int @Nullable [] bits;

        /**
         * Holds the non-zero words of the current block, in ascending order:
         * from {@link #wordAt} on, one per bit of {@link #mask}. The packed
         * words themselves, or an array of one block's words.
         */
        private final long[] words;

        private int wordAt;

        private int blockIndex;

        /**
         * The non-zero words of the current block, one bit per word.
         */
        private int mask;

        /**
         * The position of the next block: a header index, a bit index, or
         * the area index of {@link #table}.
         */
        private int at;

        /**
         * The index of the next block in the area {@link #at} of
         * {@link #table}.
         */
        private int w2;

        private BlockCursor(long @Nullable [] packedWords, int headers,
                            long @Nullable [][][] table, int @Nullable [] bits) {
            this.packedWords = packedWords;
            this.headers = headers;
            this.table = table;
            this.bits = bits;
            this.words = packedWords != null ? packedWords : new long[LENGTH3];
        }

        private static BlockCursor of(SparseBitSet set) {
            long[] setPacked = set.packed;
            return setPacked != null
                    ? new BlockCursor(setPacked, set.packedBlocks, null, null)
                    : new BlockCursor(null, 0, set.table, null);
        }

        private static BlockCursor ofPacked(long[] packedWords, int headers) {
            return new BlockCursor(packedWords, headers, null, null);
        }

        private static BlockCursor ofBits(int[] sortedBits) {
            return new BlockCursor(null, 0, null, sortedBits);
        }

        private void reset() {
            at = 0;
            w2 = 0;
        }

        /**
         * Moves to the next block that holds a non-zero word.
         *
         * @return {@code false} if there is none
         */
        private boolean next() {
            long[] p = packedWords;
            if (p != null) {
                return nextPacked(p);
            }
            int[] b = bits;
            return b != null ? nextBits(b) : nextBlock();
        }

        private boolean nextPacked(long[] p) {
            if (at >= headers) {
                return false;
            }
            long header = p[at++];
            blockIndex = (int) (header >>> Integer.SIZE);
            mask = packedMask(header);
            wordAt = headers + packedRank(header);
            return true;
        }

        private boolean nextBits(int[] b) {
            if (at >= b.length) {
                return false;
            }
            blockIndex = b[at] >>> (SHIFT3 + SHIFT2);
            mask = 0;
            int n = -1;
            while (at < b.length && b[at] >>> (SHIFT3 + SHIFT2) == blockIndex) {
                int bit = 1 << level3Index(b[at] >>> SHIFT3);
                if ((mask & bit) == 0) {
                    mask |= bit;
                    words[++n] = 0L;
                }
                words[n] |= 1L << b[at];
                ++at;
            }
            return true;
        }

        private boolean nextBlock() {
            long[][][] t = table;
            if (t == null) {
                return false;
            }
            while (at < t.length) {
                long[][] area = t[at];
                while (area != null && w2 < area.length) {
                    long[] block = area[w2++];
                    int found = 0;
                    if (block != null) {
                        int n = 0;
                        for (int w3 = 0; w3 < LENGTH3; ++w3) {
                            if (block[w3] != 0) {
                                words[n++] = block[w3];
                                found |= 1 << w3;
                            }
                        }
                    }
                    if (found != 0) {
                        blockIndex = (at << LEVEL2) + w2 - 1;
                        mask = found;
                        return true;
                    }
                }
                ++at;
                w2 = 0;
            }
            return false;
        }
    }

    /**
     * @return {@code true} if every non-zero word of this set is covered by
     * the word that {@code reader} reads at its index.
     */
    private boolean isCoveredBy(PackedReader reader) {
        if (minPackedLength() > reader.words.length) {
            // more headers and non-zero words than the covering set has
            return false;
        }
        long[] words = packed;
        if (words != null) {
            int blocks = packedBlocks;
            for (int h = 0; h < blocks; ++h) {
                long header = words[h];
                if (!reader.coversPacked((int) (header >>> Integer.SIZE), packedMask(header),
                        words, blocks + packedRank(header))) {
                    return false;
                }
            }
            return true;
        }
        for (int w1 = 0; w1 < table.length; ++w1) {
            long[][] area = table[w1];
            if (area == null) {
                continue;
            }
            for (int w2 = 0; w2 < area.length; ++w2) {
                long[] block = area[w2];
                if (block == null) {
                    continue;
                }
                if (!reader.coversBlock((w1 << LEVEL2) + w2, block)) {
                    return false;
                }
            }
        }
        return true;
    }

    /**
     * @return a length that {@link #packedLength()} is not below, read
     * without a pass over the blocks and without a change of the state: 0 if
     * this set is not packed and its state is not valid
     */
    private int minPackedLength() {
        if (packed != null) {
            return packed.length;
        }
        // a block header for every LENGTH3 non-zero words at least
        return state.valid ? state.count + ((state.count + LENGTH3 - 1) >>> LEVEL3) : 0;
    }

    /**
     * Reads the blocks of the operand of a walk over ascending block
     * indexes, block by block: a packed operand by {@link #packedSeek} from
     * the header of the previous block asked for, so a walk costs one seek
     * per block instead of a binary search over the headers per word; an
     * unpacked one by one table lookup per block. It never writes.
     */
    private static final class OperandCursor {

        private static final long[] NO_WORDS = new long[0];

        private final SparseBitSet set;

        /**
         * For a packed {@link #set}: the header index that
         * {@link #packedSeek} found for the block asked for last.
         */
        private int header;

        /**
         * The words of the current block: {@link SparseBitSet#packed} of the
         * set from {@link #at} on, one per bit of {@link #mask}, or the block
         * itself.
         */
        private long[] words = NO_WORDS;

        private int at;

        /**
         * The words of the current block, one bit per word: of a packed
         * block its non-zero words, of an unpacked block every word; 0 if the
         * set has no such block.
         */
        private int mask;

        private OperandCursor(SparseBitSet set) {
            this.set = set;
        }

        /**
         * Moves to the block {@code blockIndex}, not below the block of the
         * previous call.
         *
         * @return {@link #mask} of the block: the words {@link #word} reads
         */
        private int seek(int blockIndex) {
            long[] p = set.packed;
            if (p != null) {
                int h = set.packedSeek(header, blockIndex);
                header = h;
                if (h == set.packedBlocks || (int) (p[h] >>> Integer.SIZE) != blockIndex) {
                    mask = 0;
                } else {
                    words = p;
                    mask = packedMask(p[h]);
                    at = set.packedBlocks + packedRank(p[h]);
                }
                return mask;
            }
            long[] block = getBlock(set.table, blockIndex >> LEVEL2, blockIndex & MASK2);
            if (block == null) {
                mask = 0;
            } else {
                words = block;
                mask = PACKED_MASK;
                at = 0;
            }
            return mask;
        }

        /**
         * @param w3 a word of {@link #mask}
         * @return the word {@code w3} of the current block
         */
        private long word(int w3) {
            return words[at + rankBelow(mask, w3)];
        }
    }

    /**
     * Reads the words of packed bits, in either layout: that of
     * {@link #toPacked()} (each header followed by its words) or that of
     * {@link #pack()} (the headers, then the words, found by the rank in a
     * header). The word indexes asked for do not decrease from call to
     * call, so the reader only moves forward: by {@link #packedSeek} in the
     * layout of {@link #pack()}; in that of {@link #toPacked()} it jumps by the
     * links (see {@link #seekToPacked}), and there the current index must
     * always be that of a header or the length of the words. It never writes.
     */
    private static final class PackedReader {

        /**
         * {@link #blocks} for the layout of {@link #toPacked()}.
         */
        private static final int TO_PACKED = -1;

        private final long[] words;

        /**
         * The headers of the layout of {@link #pack()}, or {@link #TO_PACKED}.
         */
        private final int blocks;

        /**
         * The index in {@link #words} of the current header: the first one
         * whose block index is not below the last block asked for. In the
         * layout of {@link #toPacked()} that is the low half, and the high
         * half is as {@link #toPackedCursor} says.
         */
        private long cursor;

        private PackedReader(long[] words, int blocks) {
            this.words = words;
            this.blocks = blocks;
        }

        /**
         * @param wordIndex at least the word index of the previous call
         * @return the word at {@code wordIndex}, 0 if absent
         */
        private long word(int wordIndex) {
            int mask = seek(wordIndex >> SHIFT2);
            int w3 = level3Index(wordIndex);
            return (mask & (1 << w3)) == 0 ? 0L : words[firstWord() + rankBelow(mask, w3)];
        }

        /**
         * Moves to the first header whose block index is not below
         * {@code blockIndex}, which is at least that of the previous call.
         *
         * @return the word mask of the block, 0 if it is absent
         */
        private int seek(int blockIndex) {
            int end;
            if (blocks == TO_PACKED) {
                end = words.length;
                cursor = seekToPacked(words, cursor, blockIndex);
            } else {
                end = blocks;
                cursor = packedSeek(words, blocks, (int) cursor, blockIndex);
            }
            int at = (int) cursor;
            return at == end || (int) (words[at] >>> Integer.SIZE) != blockIndex
                    ? 0 : packedMask(words[at]);
        }

        /**
         * @return the index of the first word of the current block
         */
        private int firstWord() {
            int at = (int) cursor;
            return blocks == TO_PACKED ? at + 1 : blocks + packedRank(words[at]);
        }

        /**
         * @param tested the words of the block {@code blockIndex} of the
         *               tested set, one per set bit of {@code testedMask},
         *               from {@code testedAt} on
         * @return {@code true} if the block covers them
         */
        private boolean coversPacked(int blockIndex, int testedMask, long[] tested, int testedAt) {
            int mask = seek(blockIndex);
            if ((testedMask & ~mask) != 0) {
                return false;
            }
            if (testedMask == 0) {
                return true;
            }
            int first = firstWord();
            int next = testedAt;
            if (testedMask == mask) {
                for (int end = next + Integer.bitCount(mask); next < end; ++next) {
                    if ((tested[next] & ~words[first++]) != 0) {
                        return false;
                    }
                }
                return true;
            }
            for (int rest = testedMask; rest != 0; rest &= rest - 1) {
                int w3 = Integer.numberOfTrailingZeros(rest);
                if ((tested[next++] & ~words[first + rankBelow(mask, w3)]) != 0) {
                    return false;
                }
            }
            return true;
        }

        /**
         * @param tested the block {@code blockIndex} of the tested set
         * @return {@code true} if the block covers it
         */
        private boolean coversBlock(int blockIndex, long[] tested) {
            int testedMask = 0;
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                if (tested[w3] != 0) {
                    testedMask |= 1 << w3;
                }
            }
            if (testedMask == 0) {
                return true;
            }
            int mask = seek(blockIndex);
            if ((testedMask & ~mask) != 0) {
                return false;
            }
            int first = firstWord();
            for (int rest = testedMask; rest != 0; rest &= rest - 1) {
                int w3 = Integer.numberOfTrailingZeros(rest);
                if ((tested[w3] & ~words[first + rankBelow(mask, w3)]) != 0) {
                    return false;
                }
            }
            return true;
        }

        /**
         * @param bitIndexes the bits; sorted in place
         * @return {@code true} if every bit of {@code bitIndexes} is set
         */
        private boolean coversBits(int[] bitIndexes) {
            Arrays.sort(bitIndexes);
            for (int bitIndex : bitIndexes) {
                if ((word(bitIndex >> SHIFT3) & (1L << bitIndex)) == 0) {
                    return false;
                }
            }
            return true;
        }
    }

    /**
     * Index into the array of {@link #addShape(long[])}: the allocated
     * level3 blocks of an unpacked set (all-zero ones included), or the
     * block headers of a packed set.
     */
    public static final int SHAPE_BLOCKS = 0;

    /**
     * Index into the array of {@link #addShape(long[])}: the non-zero words.
     */
    public static final int SHAPE_WORDS = 1;

    /**
     * Index into the array of {@link #addShape(long[])}: the allocated
     * level2 areas of an unpacked set.
     */
    public static final int SHAPE_AREAS = 2;

    /**
     * Index into the array of {@link #addShape(long[])}: the length of the
     * level1 table of an unpacked set.
     */
    public static final int SHAPE_TABLE = 3;

    /**
     * Index into the array of {@link #addShape(long[])}: the length of the
     * packed words of a packed set.
     */
    public static final int SHAPE_PACKED_WORDS = 4;

    /**
     * Length of the array of {@link #addShape(long[])}.
     */
    public static final int SHAPE_LENGTH = 8;

    /**
     * Index into the array of {@link #addShape(long[])}: the set bits.
     */
    public static final int SHAPE_BITS = 5;

    /**
     * Index into the array of {@link #addShape(long[])}: the block slots of
     * the level2 areas of an unpacked set, the sum of their lengths (an
     * area is as long as {@link #areaLength(int)} of its highest block).
     */
    public static final int SHAPE_AREA_SLOTS = 6;

    /**
     * Index into the array of {@link #addShape(long[])}: the level2 areas
     * of an unpacked set that are one slot long, the only odd length
     * {@link #areaLength(int)} gives.
     */
    public static final int SHAPE_ONE_SLOT_AREAS = 7;

    /**
     * Adds the storage shape of this set, in the form it is stored in, to
     * {@code shape} (indexed by the {@code SHAPE_} constants). A
     * measurement: it reads the arrays only (unlike {@link #size()}, it
     * does not refresh the state, which drops all-zero blocks) and
     * allocates nothing.
     *
     * @param shape an array of at least {@link #SHAPE_LENGTH} elements
     */
    public void addShape(long[] shape) {
        long[] packedWords = packed;
        if (packedWords != null) {
            addPackedShape(packedWords, packedBlocks, shape);
            return;
        }
        shape[SHAPE_TABLE] += table.length;
        for (long[][] area : table) {
            if (area != null) {
                ++shape[SHAPE_AREAS];
                shape[SHAPE_AREA_SLOTS] += area.length;
                if (area.length == 1) {
                    ++shape[SHAPE_ONE_SLOT_AREAS];
                }
                for (long[] block : area) {
                    if (block != null) {
                        ++shape[SHAPE_BLOCKS];
                        for (long word : block) {
                            if (word != 0) {
                                ++shape[SHAPE_WORDS];
                                shape[SHAPE_BITS] += Long.bitCount(word);
                            }
                        }
                    }
                }
            }
        }
    }

    /**
     * Adds the shape of packed words, {@code blocks} of them block headers,
     * to {@code shape} (see {@link #addShape(long[])}).
     */
    private static void addPackedShape(long[] packedWords, int blocks, long[] shape) {
        shape[SHAPE_BLOCKS] += blocks;
        shape[SHAPE_WORDS] += packedWords.length - blocks;
        shape[SHAPE_PACKED_WORDS] += packedWords.length;
        for (int w = blocks; w < packedWords.length; ++w) {
            shape[SHAPE_BITS] += Long.bitCount(packedWords[w]);
        }
    }

    /**
     * Restores the blocks of a packed set; the state stays as it is, as the
     * contents do not change.
     */
    private void unpack() {
        long[] words = packed;
        if (words == null) {
            return;
        }
        table = new long[bitsLength == Integer.MAX_VALUE ? MAX_LENGTH1 : bitsLength / UNIT][][];
        fillFromPacked(words, packedBlocks);
        packed = null;
        packedBlocks = 0;
    }

    /**
     * Writes the packed words into the blocks of this set.
     */
    private void fillFromPacked(long[] words, int blocks) {
        for (int h = 0; h < blocks; ++h) {
            long header = words[h];
            int blockIndex = (int) (header >>> Integer.SIZE);
            int mask = packedMask(header);
            int at = blocks + packedRank(header);
            long[] block = getOrCreateBlock(blockIndex >> LEVEL2, blockIndex & MASK2);
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                if ((mask & (1 << w3)) != 0) {
                    block[w3] = words[at++];
                }
            }
        }
    }

    private static int packedMask(long header) {
        return (int) header & PACKED_MASK;
    }

    private static int packedRank(long header) {
        return (int) header >>> LENGTH3;
    }

    /**
     * @return the index of the first header of {@link #packed} whose block
     * index is at least {@code blockIndex}, or {@link #packedBlocks} if
     * there is none.
     */
    private int packedCeiling(int blockIndex) {
        long[] words = packed;
        int low = 0;
        int high = packedBlocks;
        while (low < high) {
            int mid = (low + high) >>> 1;
            if ((int) (words[mid] >>> Integer.SIZE) < blockIndex) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        return low;
    }

    /**
     * {@link #packedCeiling} for a walk over nondecreasing block indexes:
     * searches forward from {@code from}, a header index that is not past
     * the answer (0, or the answer for an earlier block index of the walk),
     * in steps that double and then by halving, so a walk costs one seek per
     * block of the walked set, each the logarithm of the headers it skips,
     * instead of a full binary search per word.
     *
     * @return the index of the first header of {@link #packed} whose block
     * index is at least {@code blockIndex}, or {@link #packedBlocks} if
     * there is none.
     */
    private int packedSeek(int from, int blockIndex) {
        return packedSeek(packed, packedBlocks, from, blockIndex);
    }

    /**
     * {@link #packedSeek(int, int)} on words in the layout of {@link #pack()}
     * with {@code blocks} headers.
     */
    private static int packedSeek(long[] words, int blocks, int from, int blockIndex) {
        if (from >= blocks || (int) (words[from] >>> Integer.SIZE) >= blockIndex) {
            return from;
        }
        // every header before low has a smaller block index
        int low = from + 1;
        int step = 1;
        int high = low;
        while (high < blocks && (int) (words[high] >>> Integer.SIZE) < blockIndex) {
            low = high + 1;
            step <<= 1;
            high = Math.min(blocks, from + step);
        }
        // the answer is in [low, high]
        while (low < high) {
            int mid = (low + high) >>> 1;
            if ((int) (words[mid] >>> Integer.SIZE) < blockIndex) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        return low;
    }

    /**
     * @return the word of this packed set at {@code wordIndex}, 0 if absent.
     */
    private long packedWord(int wordIndex) {
        return packedWordAt(packedCeiling(wordIndex >> SHIFT2), wordIndex);
    }

    /**
     * @param h the {@link #packedCeiling} of the block of {@code wordIndex}
     * @return the word of this packed set at {@code wordIndex}, 0 if absent.
     */
    private long packedWordAt(int h, int wordIndex) {
        int blockIndex = wordIndex >> SHIFT2;
        if (h == packedBlocks) {
            return 0L;
        }
        long header = packed[h];
        if ((int) (header >>> Integer.SIZE) != blockIndex) {
            return 0L;
        }
        int mask = packedMask(header);
        int bit = 1 << level3Index(wordIndex);
        if ((mask & bit) == 0) {
            return 0L;
        }
        return packed[packedBlocks + packedRank(header) + Integer.bitCount(mask & (bit - 1))];
    }

    /**
     * @param h the {@link #packedCeiling} of the block {@code blockIndex}
     * @return the mask of the block {@code blockIndex} of this packed set,
     * 0 if absent.
     */
    private int packedMaskAt(int h, int blockIndex) {
        if (h == packedBlocks) {
            return 0;
        }
        long header = packed[h];
        return (int) (header >>> Integer.SIZE) == blockIndex ? packedMask(header) : 0;
    }

    /**
     * @return the index in {@link #packed} of the first word of the block of
     * the header {@code h}.
     */
    private int packedFirst(int h) {
        return packedBlocks + packedRank(packed[h]);
    }

    /**
     * @param mask  the mask of a block of this packed set, 0 if absent (as
     *              for an unpacked set without the block)
     * @param first the {@link #packedFirst} of the block; not used if the
     *              word {@code w3} is absent
     * @return the word {@code w3} of the block, 0 if absent.
     */
    private long packedBlockWord(int mask, int first, int w3) {
        return (mask & (1 << w3)) == 0 ? 0L : packed[first + rankBelow(mask, w3)];
    }

    /**
     * @return the word of this set at {@code wordIndex}, packed or not.
     */
    private long wordAt(int wordIndex) {
        if (packed != null) {
            return packedWord(wordIndex);
        }
        long[] block = getBlock(table, level1Index(wordIndex), level2Index(wordIndex));
        return block == null ? 0L : block[level3Index(wordIndex)];
    }

    private int packedNextSetBit(int fromIndex) {
        long[] words = packed;
        int w = wordIndex(fromIndex);
        for (int h = packedCeiling(w >> SHIFT2); h < packedBlocks; ++h) {
            long header = words[h];
            int firstWord = (int) (header >>> Integer.SIZE) << SHIFT2;
            int mask = packedMask(header);
            int at = packedBlocks + packedRank(header);
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                if ((mask & (1 << w3)) == 0) {
                    continue;
                }
                long word = words[at++];
                int index = firstWord + w3;
                if (index == w) {
                    word &= ~0L << fromIndex;
                } else if (index < w) {
                    continue;
                }
                if (word != 0) {
                    return (index << SHIFT3) + Long.numberOfTrailingZeros(word);
                }
            }
        }
        return -1;
    }

    /**
     * {@link #contains} when one of the two sets is packed: every non-zero
     * word of {@code other} must be covered by the word of this set.
     */
    private boolean containsWords(SparseBitSet other) {
        long[] words = other.packed;
        boolean selfPacked = packed != null;
        // the header of this packed set at or after the block of the walk
        int selfHeader = 0;
        if (words != null) {
            int blocks = other.packedBlocks;
            for (int h = 0; h < blocks; ++h) {
                long header = words[h];
                int blockIndex = (int) (header >>> Integer.SIZE);
                int mask = packedMask(header);
                int at = blocks + packedRank(header);
                long[] selfBlock = null;
                int selfMask = 0;
                int selfFirst = 0;
                if (selfPacked) {
                    selfHeader = packedSeek(selfHeader, blockIndex);
                    selfMask = packedMaskAt(selfHeader, blockIndex);
                    if ((mask & ~selfMask) != 0) {
                        // a packed word is not zero, and this set lacks it
                        return false;
                    }
                    selfFirst = packedFirst(selfHeader);
                } else {
                    selfBlock = getBlock(table, blockIndex >> LEVEL2, blockIndex & MASK2);
                    if (selfBlock == null) {
                        // a packed block is not empty, and this set lacks it
                        return false;
                    }
                }
                for (int rest = mask; rest != 0; rest &= rest - 1) {
                    int w3 = Integer.numberOfTrailingZeros(rest);
                    long selfWord = selfBlock != null ? selfBlock[w3]
                            : packedBlockWord(selfMask, selfFirst, w3);
                    if ((words[at++] & ~selfWord) != 0) {
                        return false;
                    }
                }
            }
            return true;
        }
        long[][][] otherTable = other.table;
        for (int w1 = 0; w1 < otherTable.length; ++w1) {
            long[][] area = otherTable[w1];
            if (area == null) {
                continue;
            }
            for (int w2 = 0; w2 < area.length; ++w2) {
                long[] block = area[w2];
                if (block == null) {
                    continue;
                }
                // one of the two sets is packed, and other is not
                int blockIndex = (w1 << LEVEL2) + w2;
                selfHeader = packedSeek(selfHeader, blockIndex);
                int selfMask = packedMaskAt(selfHeader, blockIndex);
                int selfFirst = selfMask == 0 ? 0 : packedFirst(selfHeader);
                for (int w3 = 0; w3 < LENGTH3; ++w3) {
                    long word = block[w3];
                    if (word != 0
                            && (word & ~packedBlockWord(selfMask, selfFirst, w3)) != 0) {
                        return false;
                    }
                }
            }
        }
        return true;
    }

    /**
     * {@link #copy()} of a packed set: the copy is not packed, has the blocks
     * of the packed words and the state of this set.
     */
    private SparseBitSet copyPacked() {
        SparseBitSet copy = new SparseBitSet();
        copy.fillFromPacked(packed, packedBlocks);
        copy.state = state.copyWithBlocks(packedBlocks);
        return copy;
    }

    private static int nonZeroWords(long[] block) {
        int words = 0;
        for (long word : block) {
            if (word != 0) {
                ++words;
            }
        }
        return words;
    }

    // ------------------------------------------------------------------------
    // utility methods and classes
    // ------------------------------------------------------------------------

    /**
     * Extracts level 1 index (i.e., area index) from {@code wordIndex}.
     */
    private static int level1Index(int wordIndex) {
        return wordIndex >> SHIFT1;
    }

    /**
     * Extracts level 2 index (i.e., block index) from {@code wordIndex}.
     */
    private static int level2Index(int wordIndex) {
        return (wordIndex >> SHIFT2) & MASK2;
    }

    /**
     * Extracts level 3 index (i.e., word index in the block) from {@code wordIndex}.
     */
    private static int level3Index(int wordIndex) {
        return wordIndex & MASK3;
    }

    /**
     * Combines level 1/2/3 indexes to compute the corresponding word index.
     */
    private static int wordIndex(int w1, int w2, int w3) {
        return (w1 << SHIFT1) + (w2 << SHIFT2) + w3;
    }

    /**
     * Combines level 1/2/3 indexes to compute the corresponding bit index.
     *
     * @return index of the first bit in the word specified by the combined word index
     */
    private static int bitIndex(int w1, int w2, int w3) {
        return wordIndex(w1, w2, w3) << SHIFT3;
    }

    /**
     * Retrieves the block of specified position in the given table.
     *
     * @param table the table
     * @param w1    level 1 index
     * @param w2    level 2 index
     * @return the block if it is present in the table, or {@code null} if absent.
     */
    private static long @Nullable [] getBlock(long[][][] table, int w1, int w2) {
        long[][] area;
        return w1 < table.length && (area = table[w1]) != null && w2 < area.length
                ? area[w2] : null;
    }

    /**
     * Retrieves the block of specified position in the table of this set.
     * If the block is absent (i.e., {@code null}), this method will create
     * the block, and resize table and create or grow the area, if necessary.
     */
    private long[] getOrCreateBlock(int w1, int w2) {
        long[][] area = getOrCreateArea(w1, w2);
        long[] block;
        if ((block = area[w2]) == null) {
            block = area[w2] = new long[LENGTH3];
        }
        return block;
    }

    /**
     * Retrieves the area of specified position in the table of this set,
     * long enough to hold the block {@code w2}. If the area is absent
     * (i.e., {@code null}), this method will create it, and resize table, if
     * necessary; if it is too short, it is replaced in the table by a longer
     * copy (see {@link #areaLength(int)}), so a caller that holds the old
     * area must use the returned one.
     */
    private long[][] getOrCreateArea(int w1, int w2) {
        if (w1 >= table.length) {
            resize(bitIndex(w1, /* only the highest one bit matters */ 0, 0));
        }
        long[][] area;
        if ((area = table[w1]) == null) {
            area = table[w1] = new long[areaLength(w2)][];
        } else if (w2 >= area.length) {
            area = table[w1] = Arrays.copyOf(area, areaLength(w2));
        }
        return area;
    }

    /**
     * An area holds the blocks from 0 up to its highest present block, not
     * all {@link #LENGTH2} of them: most areas of a large analysis use a
     * fraction of their blocks, and an empty slot costs a reference. The
     * length is the next power of two, so an area that fills in ascending
     * order is copied a logarithmic number of times.
     *
     * @return the length of an area whose highest block is {@code w2}
     */
    public static int areaLength(int w2) {
        return w2 == 0 ? 1 : Integer.highestOneBit(w2) << 1;
    }

    /**
     * Resize the bit array. Moves the entries in the bits array of this
     * SparseBitSet into an array whose size (which may be larger or smaller)
     * is the given bit size (<i>i.e.</i>, includes the bit whose bitIndex is
     * one less that the given value). If the new array is smaller, the excess
     * entries in the set array are discarded. If the new array is bigger,
     * it is filled with nulls.
     *
     * @param bitIndex the desired bit index to be included in the set
     */
    private void resize(int bitIndex) {
        //  Find an array size that is a power of two that is as least
        //  large enough to contain the bitIndex requested.
        final int w1 = level1Index(wordIndex(bitIndex));
        int newSize = Integer.highestOneBit(w1);
        if (newSize == 0) {
            newSize = 1;
        }
        if (w1 >= newSize) {
            newSize <<= 1;
        }
        if (newSize > MAX_LENGTH1) {
            newSize = MAX_LENGTH1;
        }
        final int aLength1 = (table != null ? table.length : 0);

        if (newSize != aLength1 || table == null) {
            // only if the size needs to be changed
            final long[][][] temp = new long[newSize][][]; //  Get the new array
            if (aLength1 != 0) {
                //  If it exists, copy old array to the new array.
                System.arraycopy(table, 0, temp, 0, Math.min(aLength1, newSize));
                clearTable(0); //  Don't leave unused pointers around.
            }
            table = temp; //  Set new array as the set array
            bitsLength = //  Index of last possible bit, plus one.
                    (newSize == MAX_LENGTH1 ? Integer.MAX_VALUE : newSize * UNIT);
        }
    }

    /**
     * Clears out a part of the set array with nulls, from the given
     * fromAreaIndex to the end of the array. If the given parameter
     * is beyond the end of the bits array, nothing is changed.
     *
     * @param fromAreaIndex word index at which to start (inclusive)
     */
    private void clearTable(int fromAreaIndex) {
        final int aLength = table.length;
        if (fromAreaIndex < aLength) {
            for (int w = fromAreaIndex; w != aLength; ++w) {
                table[w] = null;
            }
            invalidateState();
        }
    }

    /**
     * Core method for set operations. This method operates on two sets,
     * a self set and an iterated set.
     * Note that it ONLY iterates non-null blocks in the iterated set.
     *
     * @param self     the self set
     * @param iterated the other set, whose non-null blocks are iterated
     * @param action   the action to be taken during iteration
     * @param <R>      type of returned value
     * @return result of the action
     */
    private static <R> R iterateBlocks(SparseBitSet self, SparseBitSet iterated,
                                       BlockAction<R> action) {
        assert self == action.self;
        self.unpack();
        iterated.unpack();
        long[][][] selfTable = self.table;
        long[][][] iteratedTable = iterated.table;
        action.start(iterated);
        boolean canIterateBothSets = action.isIterateBothSets();
        outer:
        for (int w1 = 0; w1 < iteratedTable.length; ++w1) {
            // search for non-null areas in iteratedTable
            long[][] iteratedArea = iteratedTable[w1];
            if (iteratedArea != null) {
                boolean isZeroArea = true;
                for (int w2 = 0; w2 < iteratedArea.length; ++w2) {
                    // search for non-null blocks in iteratedTable
                    long[] iteratedBlock = iteratedArea[w2];
                    if (iteratedBlock != null) {
                        long[] selfBlock = getBlock(selfTable, w1, w2);
                        boolean isZeroBlock = action.accept(w1, w2,
                                selfBlock, iteratedBlock);
                        if (isZeroBlock) {
                            if (selfBlock != null) {
                                // clear zero block in self
                                selfTable[w1][w2] = null;
                                self.invalidateState();
                            }
                        } else { // found non-zero block, then the area is not zero
                            isZeroArea = false;
                        }
                        if (action.canBreak()) {
                            break outer;
                        }
                    }
                }
                if (isZeroArea &&
                        canIterateBothSets && // we can confirm the area is zero
                        // only when non-null blocks of both sets were iterated
                        w1 < selfTable.length && selfTable[w1] != null) {
                    // clear zero area in self
                    selfTable[w1] = null;
                    self.invalidateState();
                }
            }
        }
        action.finish();
        return action.getResult();
    }

    /**
     * Actions that are performed during iterating non-null blocks.
     *
     * @param <R> type of return valued
     */
    private abstract static class BlockAction<R> {

        final SparseBitSet self;

        BlockAction(SparseBitSet self) {
            this.self = self;
        }

        /**
         * Operation needs to be performed before the iteration.
         */
        void start(SparseBitSet iterated) {
        }

        /**
         * @return {@code true} if {@code selfBlock} becomes zero block after
         * this call.
         */
        abstract boolean accept(int w1, int w2, long[] selfBlock, long[] iteratedBlock);

        /**
         * @return whether this action iterates both self set and the other set.
         */
        boolean isIterateBothSets() {
            return false;
        }

        /**
         * @return whether the iteration can be broken.
         */
        boolean canBreak() {
            return false;
        }

        /**
         * Operation needs to be performed after the iteration.
         */
        void finish() {
        }

        /**
         * @return the result of iteration.
         */
        R getResult() {
            return null;
        }
    }

    /**
     * Abstract class for the actions that may change {@code self} set.
     */
    private abstract static class ChangeAction extends BlockAction<Boolean> {

        boolean changed;

        private ChangeAction(SparseBitSet self) {
            super(self);
        }

        @Override
        void start(SparseBitSet iterated) {
            changed = false;
        }

        @Override
        void finish() {
            if (changed) {
                self.invalidateState();
            }
        }

        @Override
        Boolean getResult() {
            return changed;
        }
    }

    private void invalidateState() {
        state.valid = false;
    }

    /**
     * Updates the state for a block that was just added to this set and that
     * receives at least one non-zero word before this set is read again.
     * Words of the block are recorded separately.
     */
    private void recordNewBlock() {
        State s = state;
        if (s.valid) {
            if (s.incremental) {
                ++s.blockCount;
            } else {
                s.valid = false;
            }
        }
    }

    /**
     * Updates the state for a non-zero block that was just added to this set
     * at the given position, together with its words.
     */
    private void recordNewBlock(int w1, int w2, long[] block) {
        recordNewBlock();
        if (state.valid) {
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                long word = block[w3];
                if (word != 0) {
                    recordWord(wordIndex(w1, w2, w3), 0L, word);
                }
            }
        }
    }

    /**
     * Updates the state for a word that only gained bits: {@code newWord}
     * holds every bit of {@code oldWord} and at least one more.
     * The update gives what {@link #updateState()} would compute for the
     * changed set, as the hash is a xor over the words and the other values
     * are counts and the last non-zero word. It is done only while the state
     * is valid and {@link State#incremental}; otherwise the state is
     * invalidated.
     *
     * @param index   the word index of the changed word
     * @param oldWord the word before the change
     * @param newWord the word after the change
     */
    private void recordWord(int index, long oldWord, long newWord) {
        State s = state;
        if (!s.valid) {
            return;
        }
        if (!s.incremental) {
            s.valid = false;
            return;
        }
        long weight = index + 1;
        s.rawHash ^= (oldWord * weight) ^ (newWord * weight);
        s.cardinality += Long.bitCount(newWord) - Long.bitCount(oldWord);
        if (oldWord == 0) {
            ++s.count;
        }
        // an empty set has maxWordIndex 0, so its first word passes here
        if (index >= s.maxWordIndex) {
            s.maxWordIndex = index;
            s.maxWord = newWord;
        }
    }

    /**
     * The entirety of the bit set is examined, and the various statistics of
     * the bit set (size, length, cardinality, hashCode, etc.) are computed. Level
     * arrays that are empty (i.e., all zero at level 3, all null at level 2) are
     * replaced by null references, ensuring a normalized representation.
     */
    private void updateState() {
        if (!state.valid) {
            if (packed != null) {
                updatePackedState();
            } else {
                iterateBlocks(this, this, new UpdateAction(this));
            }
        }
    }

    /**
     * {@link #updateState()} of a packed set, read in place: every packed
     * block holds a non-zero word, so this computes the state that the pass
     * over the restored blocks would, and the set stays packed. Today a
     * packed set keeps the valid state that {@link #pack()} computed, as
     * every change restores the blocks first; this keeps a state read of a
     * packed set from restoring its blocks should that ever change.
     */
    private void updatePackedState() {
        long[] words = packed;
        int blocks = packedBlocks;
        long hash = State.HASH_SEED;
        int count = 0;
        int cardinality = 0;
        int maxWordIndex = 0;
        long maxWord = 0L;
        for (int h = 0; h < blocks; ++h) {
            long header = words[h];
            int firstWord = (int) (header >>> Integer.SIZE) << SHIFT2;
            int mask = packedMask(header);
            int at = blocks + packedRank(header);
            for (int w3 = 0; w3 < LENGTH3; ++w3) {
                if ((mask & (1 << w3)) != 0) {
                    long word = words[at++];
                    int index = firstWord + w3;
                    ++count;
                    hash ^= word * (long) (index + 1);
                    cardinality += Long.bitCount(word);
                    maxWordIndex = index;
                    maxWord = word;
                }
            }
        }
        State s = state;
        s.count = count;
        s.cardinality = cardinality;
        s.maxWordIndex = maxWordIndex;
        s.maxWord = maxWord;
        s.blockCount = blocks;
        s.rawHash = hash;
        s.incremental = true;
        s.valid = true;
    }

    @Serial
    private void writeObject(ObjectOutputStream s) throws IOException {
        unpack();
        updateState(); // Update structure and state if needed.
        /* Write any hidden stuff. */
        s.defaultWriteObject();
        s.writeInt(state.length()); // Needed to know where last bit is

        /* This is the number of index/value pairs to be written. */
        int count = state.count; // Minimum number of words to be written
        s.writeInt(count);
        final long[][][] a1 = table;
        final int aLength1 = a1.length;
        long[][] a2;
        long[] a3;
        long word;
        for (int w1 = 0; w1 != aLength1; ++w1) {
            if ((a2 = a1[w1]) != null) {
                for (int w2 = 0; w2 != a2.length; ++w2) {
                    if ((a3 = a2[w2]) != null) {
                        final int base = (w1 << SHIFT1) + (w2 << SHIFT2);
                        for (int w3 = 0; w3 != LENGTH3; ++w3) {
                            if ((word = a3[w3]) != 0) {
                                s.writeInt(base + w3);
                                s.writeLong(word);
                                --count;
                            }
                        }
                    }
                }
            }
        }
        if (count != 0) {
            throw new InternalError("count of entries not consistent");
        }
        /* As a consistency check, write the hash code of the set. */
        s.writeInt(state.hash());
    }

    @Serial
    private void readObject(ObjectInputStream s) throws IOException,
            ClassNotFoundException {
        /* Read in any hidden stuff that is part of the class overhead. */
        s.defaultReadObject();
        final int aLength = s.readInt();
        resize(aLength); // Make sure there is enough space

        /* Read in number of mappings. */
        final int count = s.readInt();
        /* Read the keys and values, them into the set array, areas, and blocks. */
        for (int n = 0; n != count; ++n) {
            final int w = s.readInt();
            final int w3 = w & MASK3;
            final int w2 = (w >> SHIFT2) & MASK2;
            final int w1 = w >> SHIFT1;

            final long word = s.readLong();
            getOrCreateBlock(w1, w2)[w3] = word;
        }
        /* Ensure all the pieces are set up for set scanning. */
        state = new State();
        updateState();
        if (count != state.count) {
            throw new InternalError("count of entries not consistent");
        }
        final int hash = s.readInt(); // Get the hashcode that was stored
        if (hash != state.hash()) { // An error of some kind, if not the same
            throw new IOException("deserialized hashCode mis-match");
        }
    }

    private static class UpdateAction extends BlockAction<Void> {

        /**
         * Working space for find the size and length of the bit set. Holds the
         * index of the last non-empty word in the set.
         */
        private transient int maxWordIndex;

        /**
         * Working space for find the size and length of the bit set. Holds a copy
         * of the last non-empty word in the set.
         */
        private transient long maxWord;

        /**
         * Working space for find the hash value of the bit set. Holds the
         * current state of the computation of the hash value. This value is
         * ultimately transferred to the Cache object.
         *
         * @see State
         */
        private transient long hash;

        /**
         * Working space for keeping count of the number of non-zero words in the
         * bit set. Holds the current state of the computation of the count. This
         * value is ultimately transferred to the Cache object.
         *
         * @see State
         */
        private transient int count;

        /**
         * Number of blocks actually in use by this set to represent bit values.
         */
        private transient int blockCount;

        /**
         * Number of the visited blocks whose words are all zero. They are
         * counted in {@link #blockCount} and then removed from the set.
         */
        private transient int zeroBlockCount;

        /**
         * Working space for counting the number of non-zero bits in the bit set.
         * Holds the current state of the computation of the cardinality.This
         * value is ultimately transferred to the Cache object.
         *
         * @see State
         */
        private transient int cardinality;

        private UpdateAction(SparseBitSet self) {
            super(self);
        }

        @Override
        void start(SparseBitSet iterated) {
            hash = State.HASH_SEED;
            maxWordIndex = 0; // index of last non-zero word
            maxWord = 0L; // word at that index
            count = 0; // count of non-zero words in whole set
            blockCount = 0; // count of blocks actually use in whole set
            zeroBlockCount = 0; // count of all-zero blocks among them
            cardinality = 0; // count of non-zero bits in the whole set
        }

        @Override
        boolean accept(int w1, int w2, long[] selfBlock, long[] iteratedBlock) {
            ++blockCount;
            boolean isZero = true; //  Presumption
            for (int w3 = 0; w3 != LENGTH3; ++w3) {
                final long word = iteratedBlock[w3];
                if (word != 0) {
                    isZero = false;
                    compute(wordIndex(w1, w2, w3), word);
                }
            }
            if (isZero) {
                ++zeroBlockCount;
            }
            return isZero;
        }

        /**
         * This method does the accumulation of the statistics. It must be called
         * in sequential order of the words in the set for which the statistics
         * are being accumulated, and only for non-null values of the second
         * parameter.
         * <p>
         * Two of the values (a2Count and a3Count) are not updated here,
         * but are done in the code near where this method is called.
         *
         * @param index the word index of the word supplied
         * @param word  the long non-zero word from the set
         */
        private void compute(final int index, final long word) {
            // Count the number of actual words being used.
            ++count;
            // Continue to accumulate the hash value of the set.
            hash ^= word * (long) (index + 1);
            // The last non-zero word contains the last actual bit of the set.
            // The location of this bit is used to compute the set length.
            maxWordIndex = index;
            maxWord = word;
            // Count the actual bits, so as to get the cardinality of the set.
            cardinality += Long.bitCount(word);
        }

        @Override
        boolean isIterateBothSets() {
            return true;
        }

        @Override
        void finish() {
            State state = self.state;
            state.count = count;
            state.cardinality = cardinality;
            state.maxWordIndex = maxWordIndex;
            state.maxWord = maxWord;
            state.blockCount = blockCount;
            state.rawHash = hash;
            // the size counts the all-zero blocks this pass removed, so a
            // later update word by word must not start from it
            state.incremental = zeroBlockCount == 0;
            state.valid = true;
        }
    }

    private static class State {

        /** The hash of an empty set before folding (a magic number). */
        private static final long HASH_SEED = 1234L;

        /**
         * Boolean value indicating whether the values in current state is valid;
         * if not, then {@link #updateState()} should be called to update.
         */
        private boolean valid;

        /**
         * Whether a valid state may be updated word by word
         * ({@link #recordWord}, {@link #recordNewBlock()}). Set by
         * {@link #updateState()} only when it found no all-zero block; while
         * it holds, the set has no all-zero block, because every writer that
         * can leave one invalidates the state.
         */
        private boolean incremental;

        /** The hash before folding to an {@code int}. */
        private transient long rawHash;

        /**
         * @return a valid state of the same contents as this valid state,
         * for a set of {@code blocks} blocks none of which is all zero.
         */
        private State copyWithBlocks(int blocks) {
            assert valid;
            State copy = new State();
            copy.valid = true;
            copy.incremental = true;
            copy.rawHash = rawHash;
            copy.blockCount = blocks;
            copy.cardinality = cardinality;
            copy.maxWordIndex = maxWordIndex;
            copy.maxWord = maxWord;
            copy.count = count;
            return copy;
        }

        /** Number of blocks in use; all-zero blocks a recompute removed included. */
        private transient int blockCount;

        private transient int cardinality;

        /** Index of the last non-zero word, or 0 if there is none. */
        private transient int maxWordIndex;

        /** The last non-zero word, or 0 if there is none. */
        private transient long maxWord;

        private transient int count;

        private int hash() {
            return fold(rawHash);
        }

        private static int fold(long rawHash) {
            return (int) ((rawHash >> Integer.SIZE) ^ rawHash);
        }

        private int size() {
            return blockCount * LENGTH3 * BITS_PER_WORD;
        }

        private int length() {
            return (maxWordIndex + 1) * BITS_PER_WORD - Long.numberOfLeadingZeros(maxWord);
        }
    }
}
