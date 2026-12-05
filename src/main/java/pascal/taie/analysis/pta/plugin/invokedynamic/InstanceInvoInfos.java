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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.util.Hashes;
import pascal.taie.util.collection.HybridHashSet;

import java.util.Arrays;
import java.util.ConcurrentModificationException;

/**
 * The lambda instance invocations on one receiver variable: per invocation
 * its context-sensitive call site and the source of its call edges (the
 * invokedynamic that created the lambda objects and the context of their
 * captured variables). The target method reference and the argument counts
 * of an invocation are functions of these two, so they are not stored.
 * Iterates in the order of a hybrid hash set of invocation objects equal by
 * call site and source, hashed by call site, invokedynamic and context.
 * None of the three overrides {@link Object#hashCode()}, so that order
 * follows identity hash codes and may differ between runs;
 * {@link InsertionOrdered} iterates in the order of addition instead.
 */
class InstanceInvoInfos extends HashOrderPairSet<CSCallSite, LambdaSource> {

    @Override
    protected final int hash(CSCallSite csCallSite, LambdaSource source) {
        return Hashes.hash(csCallSite, source.getIndy(), source.getContext());
    }

    /**
     * Makes room for one pair in a {@link PairList}, so that the next add
     * allocates nothing.
     */
    void reserve() {
    }

    /**
     * The invocations of a receiver variable in the order in which they were
     * added, without an index (the option {@code lambda-site-sources}):
     * {@link SiteSources} knows the direct pairs, and a chained one is made
     * once, so the caller must not add a pair twice. Holds its pairs itself;
     * the fields of the superclass stay unused.
     */
    static final class PairList extends InstanceInvoInfos {

        /**
         * The call site of pair {@code i} at {@code 2 * i}, its source at
         * {@code 2 * i + 1}.
         */
        private Object[] pairs = new Object[2];

        private int count;

        @Override
        protected boolean keepsInsertionOrder() {
            return true;
        }

        /**
         * Adds the pair {@code (csCallSite, source)}, which must be new.
         */
        @Override
        boolean add(CSCallSite csCallSite, LambdaSource source) {
            reserve();
            pairs[2 * count] = csCallSite;
            pairs[2 * count + 1] = source;
            ++count;
            return true;
        }

        @Override
        void reserve() {
            if (2 * count == pairs.length) {
                int capacity = count + Math.max(1, count >> 1);
                pairs = Arrays.copyOf(pairs, 2 * capacity);
            }
        }

        @Override
        boolean contains(CSCallSite csCallSite, LambdaSource source) {
            throw new UnsupportedOperationException("the list has no index");
        }

        @Override
        int size() {
            return count;
        }

        @Override
        void forEach(Visitor<? super CSCallSite, ? super LambdaSource> visitor) {
            int expected = count;
            for (int i = 0; i < expected; ++i) {
                visitor.visit((CSCallSite) pairs[2 * i], (LambdaSource) pairs[2 * i + 1]);
            }
            if (expected != count) {
                throw new ConcurrentModificationException("invocations changed from "
                        + expected + " to " + count + " while visited");
            }
        }
    }

    /**
     * The invocations of a receiver variable in the order in which they
     * were added (the option {@code lambda-deterministic-order}): the same
     * pairs, independent of identity hash codes.
     * <p>
     * Only the direct invocations are indexed. A chained one
     * ({@link LambdaSource#isChained}) is appended without a lookup:
     * {@link LambdaAnalysis} makes the call of a call site and a chained
     * source once, so the caller must not add one twice, and
     * {@link #contains} answers false for it.
     * <p>
     * Draws the identity hash codes that the pair table of
     * {@link HashOrderPairSet} draws, in the same order: up to
     * {@link #SMALL_SIZE} pairs, direct or chained, none; the first add at
     * that size, also of a present pair, hashes them all in insertion order;
     * from then on every add and lookup hashes its pair, a chained one too.
     * Holds its pairs itself; the fields of the superclass stay unused.
     */
    static final class InsertionOrdered extends InstanceInvoInfos {

        /**
         * The number of pairs from which an add hashes them, that of
         * {@link HashOrderPairSet}.
         */
        private static final int SMALL_SIZE = new HybridHashSet<>().getThreshold();

        private static final int INITIAL_DIRECT_CAPACITY = 16;

        /**
         * From this number of pairs on, {@link #pairs} grows by an eighth.
         */
        private static final int EIGHTH_GROWTH = 64;

        /**
         * The pairs in insertion order: the call site of pair {@code i} at
         * {@code 2 * i}, its source at {@code 2 * i + 1}.
         */
        private Object[] pairs = new Object[2];

        /**
         * Number of pairs, direct and chained.
         */
        private int count;

        /**
         * Whether the pairs have been hashed.
         */
        private boolean hashing;

        /**
         * Open-addressing table of the positions of the direct pairs plus
         * one ({@code 0}: empty slot); null until the first direct pair of a
         * hashing set. Its length is a power of two.
         */
        private int @Nullable [] direct;

        /**
         * Number of pairs in {@link #direct}.
         */
        private int directCount;

        @Override
        protected boolean keepsInsertionOrder() {
            return true;
        }

        /**
         * Adds the pair {@code (csCallSite, source)}, which must be new if
         * {@code source} is chained.
         */
        @Override
        boolean add(CSCallSite csCallSite, LambdaSource source) {
            if (!hashing) {
                if (count < SMALL_SIZE) {
                    if (!source.isChained() && smallContains(csCallSite, source)) {
                        return false;
                    }
                    append(csCallSite, source);
                    return true;
                }
                startHashing();
            }
            // also for a chained pair: the hash draws the identity hash codes
            int hash = hash(csCallSite, source);
            if (!source.isChained()) {
                if (findsDirect(hash, csCallSite, source)) {
                    return false;
                }
                // the pair before its index entry, which never points past the end
                append(csCallSite, source);
                indexDirect(hash, count - 1);
            } else {
                append(csCallSite, source);
            }
            return true;
        }

        /**
         * @return whether the set contains the direct pair
         * {@code (csCallSite, source)}; false if {@code source} is chained.
         */
        @Override
        boolean contains(CSCallSite csCallSite, LambdaSource source) {
            if (!hashing) {
                return !source.isChained() && smallContains(csCallSite, source);
            }
            // also for a chained pair: the hash draws the identity hash codes
            int hash = hash(csCallSite, source);
            return !source.isChained() && findsDirect(hash, csCallSite, source);
        }

        @Override
        int size() {
            return count;
        }

        @Override
        void forEach(Visitor<? super CSCallSite, ? super LambdaSource> visitor) {
            int expected = count;
            for (int i = 0; i < expected; ++i) {
                visitor.visit(site(i), source(i));
            }
            if (expected != count) {
                throw new ConcurrentModificationException("invocations changed from "
                        + expected + " to " + count + " while visited");
            }
        }

        private boolean smallContains(CSCallSite csCallSite, LambdaSource source) {
            for (int i = 0; i < count; ++i) {
                if (matches(i, csCallSite, source)) {
                    return true;
                }
            }
            return false;
        }

        private boolean matches(int index, CSCallSite csCallSite, LambdaSource source) {
            return csCallSite.equals(pairs[2 * index]) && source.equals(pairs[2 * index + 1]);
        }

        private CSCallSite site(int index) {
            return (CSCallSite) pairs[2 * index];
        }

        private LambdaSource source(int index) {
            return (LambdaSource) pairs[2 * index + 1];
        }

        private void append(CSCallSite csCallSite, LambdaSource source) {
            if (2 * count == pairs.length) {
                pairs = Arrays.copyOf(pairs, 2 * grownCapacity(count));
            }
            pairs[2 * count] = csCallSite;
            pairs[2 * count + 1] = source;
            ++count;
        }

        /**
         * @return the next capacity, in pairs, of a full array of
         * {@code count} pairs: a half more in a small array, an eighth more
         * in a larger one (together the arrays of all sets hold more than
         * 100 million pairs).
         */
        private static int grownCapacity(int count) {
            return count + Math.max(1, count < EIGHTH_GROWTH ? count >> 1 : count >> 3);
        }

        /**
         * Hashes every pair in insertion order and indexes the direct ones.
         */
        private void startHashing() {
            // an earlier attempt may have failed in the middle
            direct = null;
            directCount = 0;
            for (int i = 0; i < count; ++i) {
                int hash = hash(site(i), source(i));
                if (!source(i).isChained()) {
                    indexDirect(hash, i);
                }
            }
            hashing = true;
        }

        private boolean findsDirect(int hash, CSCallSite csCallSite, LambdaSource source) {
            int[] table = direct;
            if (table == null) {
                return false;
            }
            int mask = table.length - 1;
            int slot = mix(hash) & mask;
            int e;
            while ((e = table[slot]) != 0) {
                if (matches(e - 1, csCallSite, source)) {
                    return true;
                }
                slot = (slot + 1) & mask;
            }
            return false;
        }

        /**
         * Indexes the direct pair at position {@code index} with the hash
         * code {@code hash}, which {@link #direct} does not hold. A growth
         * hashes indexed pairs only, so it draws nothing.
         */
        private void indexDirect(int hash, int index) {
            int[] table = direct;
            if (table == null) {
                table = new int[INITIAL_DIRECT_CAPACITY];
                direct = table;
            } else if ((directCount + 1) * 4L > table.length * 3L) {
                int[] grown = new int[2 * table.length];
                for (int e : table) {
                    if (e != 0) {
                        put(grown, hash(site(e - 1), source(e - 1)), e);
                    }
                }
                table = grown;
                direct = table;
            }
            put(table, hash, index + 1);
            ++directCount;
        }

        private static void put(int[] table, int hash, int entry) {
            int mask = table.length - 1;
            int slot = mix(hash) & mask;
            while (table[slot] != 0) {
                slot = (slot + 1) & mask;
            }
            table[slot] = entry;
        }

        /**
         * @return {@code hash} with its high bits spread over the low ones,
         * so that regular hash codes do not cluster in {@link #direct}.
         */
        private static int mix(int hash) {
            int h = hash * 0x9E3779B9;
            return h ^ (h >>> 16);
        }
    }
}
