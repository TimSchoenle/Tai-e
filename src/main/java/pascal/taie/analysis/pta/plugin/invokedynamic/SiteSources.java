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
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;

import java.util.Arrays;
import java.util.BitSet;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Set;

/**
 * A set of pairs (call site, direct source), one bit per pair: per call site
 * a table of pages of bits over the ordinals of the sources
 * ({@link LambdaSource.Direct#ordinal}). Equal pages of several call sites are
 * one page, which is copied when one of them changes. Elements are never
 * removed; there is no iteration.
 * <p>
 * A page is private to the call site that made or copied it until the next
 * {@link #seal}, which makes every private page the one page of its content.
 * A seal runs when the private pages reach a fraction of the table slots and
 * walks over them only; now and then it drops the dead pages, which walks over
 * the slots ({@link #rebuildPages}).
 * <p>
 * {@link #add} allocates a page for the first bit of a page and for the first
 * change of a shared page, and a table when it grows; {@link #contains}
 * allocates nothing.
 */
class SiteSources {

    private static final int PAGE_SHIFT = 10;

    /**
     * Number of ordinals of a page.
     */
    static final int PAGE_BITS = 1 << PAGE_SHIFT;

    private static final int PAGE_MASK = PAGE_BITS - 1;

    private static final int PAGE_WORDS = PAGE_BITS >>> 6;

    /**
     * The index in a page, after its bits, of its {@link #generation}; 0
     * while the page is private.
     */
    private static final int STATE = PAGE_WORDS;

    /**
     * The index in a page of the hash of its bits, set by {@link #seal}.
     */
    private static final int HASH = STATE + 1;

    private static final int INITIAL_PRIVATE_PAGES = 16;

    private static final int MAX_PAGES = 1 << (31 - PAGE_SHIFT);

    private static final int MIN_PRIVATE_PAGES = 4096;

    /**
     * Table slots per private page at which a seal runs.
     */
    private static final int SLOTS_PER_PRIVATE_PAGE = 16;

    private static final long[][] EMPTY_TABLE = new long[0][];

    private final int minPrivatePages;

    /**
     * Whether {@link #pairs}, {@link #copies} and {@link #sealNanos} count.
     */
    private final boolean counting;

    private final Map<CSCallSite, long[][]> tables = Maps.newMap();

    /**
     * The call site of the last access and its table.
     */
    @Nullable
    private CSCallSite lastSite;

    private long[][] lastTable = EMPTY_TABLE;

    /**
     * Number of pages of ordinals given out.
     */
    private int pageCount;

    /**
     * The next ordinal of an instance target and of another one; at a page
     * boundary the next one is on a new page. So a page holds one kind.
     */
    private int nextInstance;

    private int nextSingle;

    /**
     * The pages of the ordinals of instance targets.
     */
    private final BitSet instancePages = new BitSet();

    /**
     * The private pages: page {@code k} is in the table of call site
     * {@code privateSites[k]} at {@code privateIndexes[k]}.
     */
    private @Nullable CSCallSite[] privateSites = new CSCallSite[INITIAL_PRIVATE_PAGES];

    private int[] privateIndexes = new int[INITIAL_PRIVATE_PAGES];

    private int privatePages;

    /**
     * The sealed pages, also those that no call site holds any more.
     */
    private PageSet pages = new PageSet();

    /**
     * The state of the sealed pages; changed by {@link #rebuildPages}.
     */
    private long generation = 1;

    /**
     * The size of {@link #pages} at which it is rebuilt.
     */
    private long rebuildSize;

    /**
     * Number of slots of all tables.
     */
    private long slots;

    private long seals;

    private long rebuilds;

    private long pairs;

    private long copies;

    /**
     * The time of all seals, with their rebuilds.
     */
    private long sealNanos;

    /**
     * For tests and the verify mode: counting.
     */
    SiteSources() {
        this(MIN_PRIVATE_PAGES, true);
    }

    SiteSources(boolean counting) {
        this(MIN_PRIVATE_PAGES, counting);
    }

    /**
     * For tests: counting.
     *
     * @param minPrivatePages the fewest private pages at which a seal runs
     */
    SiteSources(int minPrivatePages) {
        this(minPrivatePages, true);
    }

    private SiteSources(int minPrivatePages, boolean counting) {
        this.minPrivatePages = minPrivatePages;
        this.counting = counting;
        this.rebuildSize = minPrivatePages;
    }

    /**
     * @return the ordinal of a new direct source, whose target is an instance
     * method or ({@code instanceTarget} false) a static method or constructor.
     */
    int newOrdinal(boolean instanceTarget) {
        int next = instanceTarget ? nextInstance : nextSingle;
        if ((next & PAGE_MASK) == 0) {
            if (pageCount == MAX_PAGES) {
                throw new IllegalStateException("more than " + MAX_PAGES + " pages of sources");
            }
            instancePages.set(pageCount, instanceTarget);
            next = pageCount++ << PAGE_SHIFT;
        }
        if (instanceTarget) {
            nextInstance = next + 1;
        } else {
            nextSingle = next + 1;
        }
        return next;
    }

    /**
     * Adds the pair {@code (csCallSite, source)}.
     *
     * @return whether the set did not contain the pair
     */
    boolean add(CSCallSite csCallSite, LambdaSource.Direct source) {
        int ordinal = ordinalOf(source);
        int index = ordinal >>> PAGE_SHIFT;
        int word = (ordinal & PAGE_MASK) >>> 6;
        long bit = 1L << ordinal;
        long[][] table = tableOf(csCallSite);
        long[] page = index < table.length ? table[index] : null;
        if (page != null && (page[word] & bit) != 0) {
            return false;
        }
        if (page == null || page[STATE] != 0) {
            page = makePrivate(csCallSite, table, index, page);
        }
        page[word] |= bit;
        if (counting) {
            ++pairs;
        }
        return true;
    }

    /**
     * @return whether the set contains the pair {@code (csCallSite, source)}
     */
    boolean contains(CSCallSite csCallSite, LambdaSource.Direct source) {
        int ordinal = ordinalOf(source);
        int index = ordinal >>> PAGE_SHIFT;
        long[][] table = tableOf(csCallSite);
        long[] page = index < table.length ? table[index] : null;
        return page != null && (page[(ordinal & PAGE_MASK) >>> 6] & 1L << ordinal) != 0;
    }

    /**
     * @throws IllegalStateException if {@code source} has no ordinal
     */
    private static int ordinalOf(LambdaSource.Direct source) {
        int ordinal = source.ordinal();
        if (ordinal < 0) {
            throw new IllegalStateException("no ordinal: " + source);
        }
        return ordinal;
    }

    private long[][] tableOf(CSCallSite csCallSite) {
        if (csCallSite == lastSite) {
            return lastTable;
        }
        long[][] table = tables.get(csCallSite);
        if (table == null) {
            table = EMPTY_TABLE;
        }
        lastTable = table;
        lastSite = csCallSite;
        return table;
    }

    /**
     * Puts a private page with the bits of {@code page} (none if null) into
     * slot {@code index} of {@code table}, the table of {@code csCallSite},
     * or of a longer copy of it.
     */
    private long[] makePrivate(CSCallSite csCallSite, long[][] table, int index,
                               long @Nullable [] page) {
        if (privatePages >= privateLimit()) {
            seal();
        }
        if (privatePages == privateSites.length) {
            int capacity = privatePages + (privatePages >> 1);
            // both or none, if memory runs out
            @Nullable CSCallSite[] sites = Arrays.copyOf(privateSites, capacity);
            int[] indexes = Arrays.copyOf(privateIndexes, capacity);
            privateSites = sites;
            privateIndexes = indexes;
        }
        long[] made;
        if (page == null) {
            made = new long[HASH + 1];
        } else {
            made = page.clone();
            made[STATE] = 0;
            if (counting) {
                ++copies;
            }
        }
        if (index >= table.length) {
            table = grow(csCallSite, table, index);
        }
        table[index] = made;
        privateSites[privatePages] = csCallSite;
        privateIndexes[privatePages] = index;
        ++privatePages;
        return made;
    }

    private long[][] grow(CSCallSite csCallSite, long[][] table, int index) {
        // index < pageCount, the ordinal was given out
        int length = Math.max(index + 1,
                Math.min(pageCount, table.length + (table.length >>> 1)));
        long[][] grown = Arrays.copyOf(table, length);
        tables.put(csCallSite, grown);
        slots += length - table.length;
        lastSite = csCallSite;
        lastTable = grown;
        return grown;
    }

    /**
     * Makes every private page the one page of its content; touches no other
     * page, except for {@link #rebuildPages}.
     */
    void seal() {
        long start = counting ? System.nanoTime() : 0;
        // from the last page, so that the rest is listed if memory runs out
        while (privatePages > 0) {
            int k = privatePages - 1;
            long[][] table = tables.get(privateSites[k]);
            int index = privateIndexes[k];
            long[] page = table[index];
            page[HASH] = hash(page);
            long[] kept = pages.intern(page);
            if (kept == page) {
                page[STATE] = generation;
            } else {
                table[index] = kept;
            }
            privateSites[k] = null;
            privatePages = k;
        }
        if (pages.size >= rebuildSize) {
            rebuildPages();
        }
        ++seals;
        if (counting) {
            sealNanos += System.nanoTime() - start;
        }
    }

    /**
     * Drops from {@link #pages} those that no call site holds any more.
     * A rebuild reads every slot, and the next one comes when at least a
     * sixteenth as many pages were added, so all rebuilds together read at
     * most 16 slots per page added plus the slots of the last one.
     */
    private void rebuildPages() {
        ++generation;
        ++rebuilds;
        PageSet held = new PageSet();
        for (long[][] table : tables.values()) {
            for (long[] page : table) {
                if (page != null && page[STATE] != generation) {
                    page[STATE] = generation;
                    held.intern(page);
                }
            }
        }
        pages = held;
        rebuildSize = held.size + Math.max(held.size, privateLimit());
    }

    private long privateLimit() {
        return Math.max(minPrivatePages, slots / SLOTS_PER_PRIVATE_PAGE);
    }

    /**
     * @return the hash of the bits of {@code page}. Overridden by the test of
     * collisions.
     */
    int hash(long[] page) {
        long h = 0;
        for (int word = 0; word < PAGE_WORDS; ++word) {
            h = (h ^ page[word]) * 0x9E3779B97F4A7C15L;
            h ^= h >>> 32;
        }
        // the table masks low bits, which the last word has not reached yet
        h *= 0x9E3779B97F4A7C15L;
        return (int) (h ^ h >>> 32);
    }

    /**
     * @return the number of pairs of sources whose target is an instance
     * method or ({@code instanceTargets} false) is none; a walk over the set.
     */
    long size(boolean instanceTargets) {
        long size = 0;
        for (long[][] table : tables.values()) {
            for (int i = 0; i < table.length; ++i) {
                if (table[i] != null && instancePages.get(i) == instanceTargets) {
                    for (int word = 0; word < PAGE_WORDS; ++word) {
                        size += Long.bitCount(table[i][word]);
                    }
                }
            }
        }
        return size;
    }

    /**
     * @return the number of distinct pages that the call sites hold; a walk
     * over the set.
     */
    int distinctPages() {
        Set<long[]> pages = Collections.newSetFromMap(new IdentityHashMap<>());
        for (long[][] table : tables.values()) {
            for (long[] page : table) {
                if (page != null) {
                    pages.add(page);
                }
            }
        }
        return pages.size();
    }

    /**
     * @return the counters of the pages in one line, read without a walk:
     * the sealed pages are those at the last seal, with the ones that no
     * call site holds any more.
     */
    String line() {
        return "site_sources_sites=" + tables.size()
                + " site_sources_pairs=" + pairs
                + " site_sources_slots=" + slots
                + " site_sources_sealed=" + pages.size
                + " site_sources_private=" + privatePages
                + " site_sources_copies=" + copies
                + " site_sources_seals=" + seals
                + " site_sources_rebuilds=" + rebuilds
                + " site_sources_seal_ms=" + sealNanos / 1_000_000;
    }

    /**
     * Drops every pair, every page and the ordinals given out.
     */
    void clear() {
        tables.clear();
        lastSite = null;
        lastTable = EMPTY_TABLE;
        pageCount = 0;
        nextInstance = 0;
        nextSingle = 0;
        instancePages.clear();
        privateSites = new CSCallSite[INITIAL_PRIVATE_PAGES];
        privateIndexes = new int[INITIAL_PRIVATE_PAGES];
        privatePages = 0;
        pages = new PageSet();
        generation = 1;
        rebuildSize = minPrivatePages;
        slots = 0;
        seals = 0;
        rebuilds = 0;
        pairs = 0;
        copies = 0;
        sealNanos = 0;
    }

    /**
     * Pages with their hash set, at most one per content.
     */
    private static final class PageSet {

        private long[][] table = new long[1024][];

        private int size;

        /**
         * @return the page of the bits of {@code page}: {@code page} itself
         * if the set had none.
         */
        private long[] intern(long[] page) {
            int slot = findSlot(table, page);
            if (table[slot] != null) {
                return table[slot];
            }
            if ((size + 1) * 2L > table.length) {
                long[][] grown = new long[2 * table.length][];
                for (long[] old : table) {
                    if (old != null) {
                        grown[findSlot(grown, old)] = old;
                    }
                }
                table = grown;
                slot = findSlot(table, page);
            }
            table[slot] = page;
            ++size;
            return page;
        }

        private static int findSlot(long[][] table, long[] page) {
            int mask = table.length - 1;
            int slot = (int) page[HASH] & mask;
            while (table[slot] != null && !Arrays.equals(
                    table[slot], 0, PAGE_WORDS, page, 0, PAGE_WORDS)) {
                slot = (slot + 1) & mask;
            }
            return slot;
        }
    }

    /**
     * The verify mode of {@link SiteSources}: asks a {@link ChainedCalls} of
     * the same pairs each question too, and throws when the answers differ.
     */
    static final class Verified extends SiteSources {

        private final SiteSources checked;

        private final ChainedCalls oracle = new ChainedCalls();

        private long comparisons;

        Verified(SiteSources checked) {
            this.checked = checked;
        }

        @Override
        int newOrdinal(boolean instanceTarget) {
            return checked.newOrdinal(instanceTarget);
        }

        @Override
        boolean add(CSCallSite csCallSite, LambdaSource.Direct source) {
            return check(checked.add(csCallSite, source), oracle.add(csCallSite, source),
                    "addition", csCallSite, source);
        }

        @Override
        boolean contains(CSCallSite csCallSite, LambdaSource.Direct source) {
            return check(checked.contains(csCallSite, source),
                    oracle.contains(csCallSite, source), "lookup", csCallSite, source);
        }

        /**
         * @return the number of answers compared with the oracle's.
         */
        long comparisons() {
            return comparisons;
        }

        private boolean check(boolean answer, boolean expected, String question,
                              CSCallSite csCallSite, LambdaSource.Direct source) {
            ++comparisons;
            if (answer != expected) {
                throw new AnalysisException("[spd] lambda verify: site sources: the " + question
                        + " of " + source + " at " + csCallSite + " answered " + answer
                        + ", the oracle " + expected);
            }
            return answer;
        }

        /**
         * Throws when the set holds another number of pairs than the oracle.
         */
        void checkSize(String when) {
            long size = size(true) + size(false);
            if (size != oracle.size()) {
                throw new AnalysisException("[spd] lambda verify: " + when + ": site sources hold "
                        + size + " pairs, the oracle " + oracle.size());
            }
        }

        @Override
        long size(boolean instanceTargets) {
            return checked.size(instanceTargets);
        }

        @Override
        int distinctPages() {
            return checked.distinctPages();
        }

        @Override
        void seal() {
            checked.seal();
        }

        @Override
        String line() {
            return checked.line();
        }

        @Override
        void clear() {
            checked.clear();
            oracle.clear();
        }
    }
}
