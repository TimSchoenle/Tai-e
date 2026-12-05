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

package pascal.taie.analysis.pta.core.cs.element;

import org.jspecify.annotations.Nullable;

import java.util.Arrays;

/**
 * The shared blocks of {@value #CHUNK} elements of the call edges stored at
 * the callees ({@link EdgeList}) and of their source codes (option
 * {@code call-edge-chunks}): one array per content, a copy made here that no
 * caller writes to. Elements are compared by identity, and a call site is
 * hashed by a number given here at its first use, so no method draws an
 * identity hash code and the hash orders of the solver stay what they are
 * without the option. Used by the solver's thread only.
 */
public final class EdgeChunks {

    static final int SHIFT = 6;

    /**
     * Number of elements of a chunk.
     */
    static final int CHUNK = 1 << SHIFT;

    static final int MASK = CHUNK - 1;

    private static final int INITIAL_LENGTH = 16;

    private int sites;

    /** The chunks of slots; length a power of two. */
    private Object[] @Nullable [] slotTable = new Object[INITIAL_LENGTH][];

    /** The hash codes of the chunks at the same index of {@link #slotTable}. */
    private int[] slotHashes = new int[INITIAL_LENGTH];

    private int slotCount;

    private byte[] @Nullable [] codeTable = new byte[INITIAL_LENGTH][];

    private int codeCount;

    /**
     * @return the chunk that holds the first {@value #CHUNK} elements of
     * {@code tail}. A block with another element than call sites is not
     * looked for, as an edge object is held by its callee only.
     */
    Object[] slots(Object[] tail) {
        int hash = 0;
        for (int i = 0; i < CHUNK; ++i) {
            if (!(tail[i] instanceof CSCallSite site)) {
                return Arrays.copyOf(tail, CHUNK);
            }
            if (site.chunkNumber == 0) {
                site.chunkNumber = ++sites;
            }
            hash = 31 * hash + site.chunkNumber;
        }
        hash = spread(hash);
        int mask = slotTable.length - 1;
        int at = hash & mask;
        for (Object[] chunk = slotTable[at]; chunk != null; chunk = slotTable[at]) {
            if (slotHashes[at] == hash && sameSlots(chunk, tail)) {
                return chunk;
            }
            at = (at + 1) & mask;
        }
        Object[] chunk = Arrays.copyOf(tail, CHUNK);
        slotTable[at] = chunk;
        slotHashes[at] = hash;
        if (++slotCount > slotTable.length >> 1) {
            growSlots();
        }
        return chunk;
    }

    /**
     * @return the chunk that holds the {@value #CHUNK} bytes of {@code tail}.
     */
    byte[] codes(byte[] tail) {
        int at = placeOf(codeTable, tail);
        byte[] chunk = codeTable[at];
        if (chunk == null) {
            chunk = tail.clone();
            codeTable[at] = chunk;
            if (++codeCount > codeTable.length >> 1) {
                byte[][] grown = new byte[codeTable.length * 2][];
                for (byte[] old : codeTable) {
                    if (old != null) {
                        grown[placeOf(grown, old)] = old;
                    }
                }
                codeTable = grown;
            }
        }
        return chunk;
    }

    /**
     * @return the place of the chunk equal to {@code codes}, or of the free
     * place for it.
     */
    private static int placeOf(byte[] @Nullable [] table, byte[] codes) {
        int mask = table.length - 1;
        int at = spread(Arrays.hashCode(codes)) & mask;
        for (byte[] chunk = table[at]; chunk != null; chunk = table[at]) {
            if (Arrays.equals(chunk, codes)) {
                return at;
            }
            at = (at + 1) & mask;
        }
        return at;
    }

    private void growSlots() {
        Object[] @Nullable [] table = slotTable;
        int[] hashes = slotHashes;
        Object[] @Nullable [] grown = new Object[table.length * 2][];
        int[] grownHashes = new int[grown.length];
        int mask = grown.length - 1;
        for (int i = 0; i < table.length; ++i) {
            if (table[i] != null) {
                int at = hashes[i] & mask;
                while (grown[at] != null) {
                    at = (at + 1) & mask;
                }
                grown[at] = table[i];
                grownHashes[at] = hashes[i];
            }
        }
        slotTable = grown;
        slotHashes = grownHashes;
    }

    private static boolean sameSlots(Object[] chunk, Object[] tail) {
        for (int i = 0; i < CHUNK; ++i) {
            if (chunk[i] != tail[i]) {
                return false;
            }
        }
        return true;
    }

    private static int spread(int hash) {
        int h = hash * 0x9E3779B9;
        return h ^ (h >>> 16);
    }
}
