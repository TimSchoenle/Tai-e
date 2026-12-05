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
import java.util.Random;
import java.util.function.Supplier;

/**
 * Times {@link OldPackedUnion#union} against {@link SparseBitSet#packedUnion}
 * for added sets that touch 1, 10, 50 and 100 percent as many blocks as the
 * pending set holds. The old arm reads the added set in the layout of
 * {@link SparseBitSet#toPacked()}, the new arms read it packed and in its
 * blocks, so only the packed arm is close to like for like. Run without
 * {@code -ea}. Not a test.
 */
final class PackedUnionBenchmark {

    private static final int BLOCK_BITS = 1 << (SparseBitSet.SHIFT2 + SparseBitSet.SHIFT3);

    private static final int ROUNDS = 15;

    private static final int WARM_UP_ROUNDS = 5;

    private static final long ROUND_WORDS = 1 << 22;

    /**
     * Where the added bits fall.
     */
    private enum Kind {

        /** In non-zero words of pending blocks. */
        HELD_WORDS,

        /** In new words of pending blocks. */
        NEW_WORDS,

        /** In new blocks between the pending ones. */
        NEW_BLOCKS,

        /** In new blocks after the pending ones. */
        TAIL_BLOCKS
    }

    private static long sink;

    private PackedUnionBenchmark() {
    }

    public static void main(String[] args) {
        System.out.println("kind blocks percent old_ns new_packed_ns new_blocks_ns");
        for (int blocks : new int[]{100, 1000, 10000}) {
            for (Kind kind : Kind.values()) {
                for (int percent : new int[]{1, 10, 50, 100}) {
                    measure(kind, blocks, percent);
                }
            }
        }
        System.out.println("sink " + sink);
    }

    /**
     * Prints the median time per union of each arm; the arms take turns, so
     * a slow phase of the host hits all of them.
     */
    private static void measure(Kind kind, int blocks, int percent) {
        Random random = new Random(31L * blocks + percent);
        SparseBitSet pending = new SparseBitSet();
        for (int block = 0; block < blocks; ++block) {
            // words 0 to 3 of every other block, a few bits each
            for (int word = 0; word < 4; ++word) {
                pending.set(2 * block * BLOCK_BITS + word * 64 + random.nextInt(64));
            }
        }
        SparseBitSet added = added(kind, blocks, Math.max(1, blocks * percent / 100), random);
        SparseBitSet addedPacked = added.copy();
        addedPacked.pack();
        long[] words = pending.toPacked();
        long[] addedWords = added.toPacked();
        long[] expected = OldPackedUnion.union(words, addedWords);
        if (!Arrays.equals(expected, SparseBitSet.packedUnion(words, addedPacked))
                || !Arrays.equals(expected, SparseBitSet.packedUnion(words, added))) {
            throw new IllegalStateException("unions differ: " + kind + " " + blocks + " " + percent);
        }
        Supplier<long[]> oldUnion = () -> OldPackedUnion.union(words, addedWords);
        Supplier<long[]> newPacked = () -> SparseBitSet.packedUnion(words, addedPacked);
        Supplier<long[]> newBlocks = () -> SparseBitSet.packedUnion(words, added);
        int calls = (int) Math.max(1, ROUND_WORDS / expected.length);
        long[] oldTimes = new long[ROUNDS];
        long[] packedTimes = new long[ROUNDS];
        long[] blockTimes = new long[ROUNDS];
        for (int round = -WARM_UP_ROUNDS; round < ROUNDS; ++round) {
            long oldTime = time(oldUnion, calls);
            long packedTime = time(newPacked, calls);
            long blockTime = time(newBlocks, calls);
            if (round >= 0) {
                oldTimes[round] = oldTime;
                packedTimes[round] = packedTime;
                blockTimes[round] = blockTime;
            }
        }
        System.out.println(kind + " " + blocks + " " + percent + " " + median(oldTimes) / calls
                + " " + median(packedTimes) / calls + " " + median(blockTimes) / calls);
    }

    /**
     * @return a set of {@code count} blocks spread evenly over the pending
     * ones (after them for {@link Kind#TAIL_BLOCKS}), two words each
     */
    private static SparseBitSet added(Kind kind, int blocks, int count, Random random) {
        SparseBitSet added = new SparseBitSet();
        int firstWord = kind == Kind.NEW_WORDS ? 5 : 1;
        for (int i = 0; i < count; ++i) {
            int near = 2 * (int) ((long) i * blocks / count);
            int block = switch (kind) {
                case HELD_WORDS, NEW_WORDS -> near;
                case NEW_BLOCKS -> near + 1;
                case TAIL_BLOCKS -> 2 * blocks + i;
            };
            for (int word = firstWord; word < firstWord + 2; ++word) {
                added.set(block * BLOCK_BITS + word * 64 + random.nextInt(64));
            }
        }
        return added;
    }

    private static long time(Supplier<long[]> union, int calls) {
        long start = System.nanoTime();
        for (int i = 0; i < calls; ++i) {
            long[] result = union.get();
            sink += result[result.length - 1];
        }
        return System.nanoTime() - start;
    }

    private static long median(long[] times) {
        Arrays.sort(times);
        return times[times.length / 2];
    }
}
