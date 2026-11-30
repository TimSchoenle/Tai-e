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

/**
 * Lets equal {@link CopyOnWriteIndexerBitSet}s with dense bits share them.
 * A two-way table of fixed length holds the bits seen last, by the hash of
 * their words (no object is hashed): of the bits of one bucket, those used
 * longest ago are replaced, which only costs later sharing. For one thread;
 * the bits of interned sets may be read by any.
 */
public final class BitSetInterner {

    private static final int BUCKET_BITS = 13;

    /**
     * Number of slots of the table, two per bucket, which is the most bits
     * it keeps alive.
     */
    static final int TABLE_LENGTH = 2 << BUCKET_BITS;

    private static final long MULTIPLIER_1 = 0x9E3779B97F4A7C15L;

    private static final long MULTIPLIER_2 = 0xBF58476D1CE4E5B9L;

    /**
     * Estimated bytes of a {@link RegularBitSet} and of an array header.
     */
    private static final long BITS_BYTES = 24 + 16;

    /**
     * Null after {@link #release()}.
     */
    private RegularBitSet @Nullable [] table = new RegularBitSet[TABLE_LENGTH];

    private long hits;

    private long hitBytes;

    private long misses;

    private long replaced;

    private long hitCopies;

    private long hitCopyBytes;

    private long missCopies;

    private long missCopyBytes;

    private int occupied;

    private long tableBytes;

    /**
     * Gives {@code set} the bits of an equal set in the table, if there are
     * any, else puts its bits, without spare words, into the table. Does
     * nothing to a set that cannot share bits, has sparse bits, or did not
     * change since it was interned, and nothing after {@link #release()}.
     */
    public void intern(SetEx<?> set) {
        RegularBitSet[] slots = table;
        if (slots == null
                || !(set instanceof CopyOnWriteIndexerBitSet<?> candidate)
                || candidate.isShared()
                || !(candidate.bits() instanceof RegularBitSet bits)) {
            return;
        }
        int slot = bucketOf(bits);
        RegularBitSet first = slots[slot];
        RegularBitSet second = slots[slot + 1];
        if (bits.equals(first)) {
            hit(candidate, first);
            return;
        }
        if (bits.equals(second)) {
            slots[slot] = second;
            slots[slot + 1] = first;
            hit(candidate, second);
            return;
        }
        ++misses;
        if (second == null) {
            ++occupied;
        } else {
            ++replaced;
            tableBytes -= bytes(second);
        }
        RegularBitSet trimmed = words(bits.size()) == words(bits.length())
                ? bits : CopyOnWriteIndexerBitSet.trimmedCopy(bits);
        slots[slot] = trimmed;
        slots[slot + 1] = first;
        tableBytes += bytes(trimmed);
        candidate.share(trimmed, false);
    }

    private void hit(CopyOnWriteIndexerBitSet<?> set, RegularBitSet known) {
        ++hits;
        hitBytes += bytes(known);
        set.share(known, true);
    }

    /**
     * Counts the copy that the change of {@code set} the caller is about to
     * make costs, if it shares its bits. Only counts.
     */
    public void beforeChange(SetEx<?> set) {
        if (set instanceof CopyOnWriteIndexerBitSet<?> shared && shared.isShared()) {
            long bytes = bytes(shared.bits());
            if (shared.gotBitsOfAnother()) {
                ++hitCopies;
                hitCopyBytes += bytes;
            } else {
                ++missCopies;
                missCopyBytes += bytes;
            }
        }
    }

    /**
     * Drops the table; nothing is interned from then on. The sets keep the
     * bits they have, and the other counters stay.
     */
    public void release() {
        table = null;
        occupied = 0;
        tableBytes = 0;
    }

    /**
     * @return the first of the two slots of {@code bits}.
     */
    static int bucketOf(RegularBitSet bits) {
        return (int) (hash(bits) >>> (Long.SIZE - BUCKET_BITS)) << 1;
    }

    /**
     * @return a hash of the non-zero words of {@code bits} and their
     * indexes. {@link RegularBitSet#hashCode()} is not used: it gives {1}
     * and {33} the same code.
     */
    static long hash(RegularBitSet bits) {
        long hash = 0;
        int length = words(bits.length());
        for (int i = 0; i < length; ++i) {
            hash = mix(hash, i, bits.word(i));
        }
        return hash;
    }

    /**
     * @return {@code hash} with one more word; a zero word changes nothing.
     */
    private static long mix(long hash, int index, long word) {
        if (word == 0) {
            return hash;
        }
        long mixed = (hash ^ word) * MULTIPLIER_1;
        mixed = (mixed ^ (mixed >>> 29) ^ index) * MULTIPLIER_2;
        return mixed ^ (mixed >>> 32);
    }

    private static int words(int nbits) {
        return (nbits + Long.SIZE - 1) / Long.SIZE;
    }

    private static long bytes(IBitSet bits) {
        return BITS_BYTES + (long) Long.BYTES * words(bits.length());
    }

    /**
     * @return the number of sets that were given the bits of an equal set.
     */
    public long hits() {
        return hits;
    }

    /**
     * @return the number of sets whose bits were put into the table.
     */
    public long misses() {
        return misses;
    }

    /**
     * @return the number of bits in the table that other bits replaced.
     */
    public long replaced() {
        return replaced;
    }

    /**
     * @return the number of copies on write of sets that had got the bits
     * of another.
     */
    public long hitCopies() {
        return hitCopies;
    }

    /**
     * @return the counters as text. The live saving is the bytes of the hits
     * without those of the sets that left the bits again. It is an upper
     * bound: bits whose first set left while others share them count once
     * too often (at most the bytes copied after a miss), and bits that only
     * the table holds are not deducted.
     */
    @Override
    public String toString() {
        return (hits + misses) + " interns: " + hits + " hits (" + hitBytes
                + " bytes), " + misses + " misses, " + replaced
                + " replaced; copies on write: " + hitCopies + " after a hit ("
                + hitCopyBytes + " bytes), " + missCopies + " after a miss ("
                + missCopyBytes + " bytes); live saving at most "
                + (hitBytes - hitCopyBytes) + " bytes; table " + occupied + "/"
                + TABLE_LENGTH + " slots with " + tableBytes + " bytes";
    }
}
