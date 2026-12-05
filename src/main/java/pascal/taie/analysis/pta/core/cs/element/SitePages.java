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
import java.util.NoSuchElementException;
import java.util.function.Consumer;

/**
 * The sourced call edges of one call site with many of them (option
 * {@code call-site-pages}): per source, as the object that was added, the set
 * of the ordinals of its callees, in pages of 512 bits. A page is the site's
 * own, or one of {@link CallSitePages}, which the site copies before it
 * writes. Membership is that of {@link CallSiteEdges}: of equal sources and
 * the same callee.
 */
final class SitePages {

    /**
     * A site with more sources keeps its edges in a table.
     */
    static final int MAX_SOURCES = 64;

    /**
     * Marks, in {@link #keys}, a page that the site owns.
     */
    private static final int OWN = Integer.MIN_VALUE;

    private static final int PAGE_MASK = (1 << CallSitePages.SHIFT) - 1;

    private final CallSitePages shared;

    private final SourceCodes siteCodes;

    /**
     * The distinct sources by identity, in the order of their first edge.
     */
    private EdgeSource[] sources = new EdgeSource[2];

    /**
     * The first source that each source equals: itself, for most.
     */
    private byte[] group = new byte[2];

    private byte[] codes = new byte[2];

    private int sourceCount;

    private boolean equalSources;

    /**
     * The source found last by {@link #add}.
     */
    private int last;

    /**
     * By source, the numbers of its pages in ascending order, with
     * {@link #OWN}; free places at the end.
     */
    private int[][] keys = new int[2][];

    private long[][][] pages = new long[2][][];

    private int[] pageCounts = new int[2];

    private int size;

    private int ownPages;

    /**
     * In verify mode, the same edges in a table.
     */
    final @Nullable CallSiteEdges shadow;

    SitePages(CallSitePages shared, SourceCodes siteCodes, @Nullable CallSiteEdges shadow) {
        this.shared = shared;
        this.siteCodes = siteCodes;
        this.shadow = shadow;
        shared.addSite(this);
    }

    CallSitePages shared() {
        return shared;
    }

    SourceCodes siteCodes() {
        return siteCodes;
    }

    int size() {
        return size;
    }

    int ownPages() {
        return ownPages;
    }

    int sourceCount() {
        return sourceCount;
    }

    int siteCodeOf(EdgeSource source) {
        return sources[last] == source ? codes[last] & 0xFF : siteCodes.find(source);
    }

    /**
     * @return the number of {@code source}, or -1 if no edge has that object.
     */
    private int find(EdgeSource source) {
        if (sources[last] == source) {
            return last;
        }
        for (int s = 0; s < sourceCount; ++s) {
            if (sources[s] == source) {
                return s;
            }
        }
        return -1;
    }

    /**
     * @return whether the hash codes that a table would read for an edge of
     * {@code source} to {@code callee} were all read before: the hash code of
     * such an edge is made of those of the site, the callee and the source.
     */
    boolean hashesRead(EdgeSource source, CSMethod callee) {
        return callee.pageOrdinal != 0 && find(source) >= 0;
    }

    boolean contains(EdgeSource source, CSMethod callee) {
        int ordinal = callee.pageOrdinal;
        if (ordinal == 0) {
            return false;
        }
        int s = find(source);
        if (s >= 0) {
            if (holds(s, ordinal)) {
                return true;
            }
            return equalSources && groupHolds(group[s], ordinal, s);
        }
        int first = firstEqual(source, sourceCount);
        return first < sourceCount && groupHolds((byte) first, ordinal, -1);
    }

    /**
     * @return the first of the first {@code n} sources that equals
     * {@code source}, or {@code n} if none does.
     */
    private int firstEqual(EdgeSource source, int n) {
        for (int s = 0; s < n; ++s) {
            if (sources[s].equals(source)) {
                return s;
            }
        }
        return n;
    }

    private boolean groupHolds(byte first, int ordinal, int except) {
        for (int s = first; s < sourceCount; ++s) {
            if (s != except && group[s] == first && holds(s, ordinal)) {
                return true;
            }
        }
        return false;
    }

    private boolean holds(int s, int ordinal) {
        int at = pageAt(s, ordinal >>> CallSitePages.SHIFT);
        if (at < 0) {
            return false;
        }
        int bit = ordinal & PAGE_MASK;
        return (pages[s][at][bit >>> 6] & 1L << bit) != 0;
    }

    /**
     * @return the place of the page {@code key} of the source, or
     * {@code -(insertion point) - 1} if it has none.
     */
    private int pageAt(int s, int key) {
        int[] held = keys[s];
        int low = 0;
        int high = pageCounts[s] - 1;
        while (low <= high) {
            int mid = (low + high) >>> 1;
            int k = held[mid] & ~OWN;
            if (k < key) {
                low = mid + 1;
            } else if (k > key) {
                high = mid - 1;
            } else {
                return mid;
            }
        }
        return -low - 1;
    }

    /**
     * @return whether an edge of {@code source} fits: the source has a number
     * or there is one left.
     */
    boolean fits(EdgeSource source) {
        return sourceCount < MAX_SOURCES || find(source) >= 0;
    }

    /**
     * Adds an edge that this set does not hold and that fits. The pages of
     * the site may be sealed afterwards by {@link CallSitePages#sealIfMany()}.
     */
    void add(EdgeSource source, CSMethod callee) {
        int s = find(source);
        if (s < 0) {
            s = addSource(source);
        }
        last = s;
        int ordinal = shared.ordinalOf(callee);
        int at = ownPageAt(s, ordinal >>> CallSitePages.SHIFT);
        int bit = ordinal & PAGE_MASK;
        pages[s][at][bit >>> 6] |= 1L << bit;
        ++size;
    }

    private int addSource(EdgeSource source) {
        int s = sourceCount;
        if (s == sources.length) {
            int length = s * 2;
            sources = Arrays.copyOf(sources, length);
            group = Arrays.copyOf(group, length);
            codes = Arrays.copyOf(codes, length);
            keys = Arrays.copyOf(keys, length);
            pages = Arrays.copyOf(pages, length);
            pageCounts = Arrays.copyOf(pageCounts, length);
        }
        int first = firstEqual(source, s);
        equalSources |= first != s;
        sources[s] = source;
        group[s] = (byte) first;
        codes[s] = (byte) siteCodes.codeOf(source);
        keys[s] = new int[2];
        pages[s] = new long[2][];
        sourceCount = s + 1;
        return s;
    }

    /**
     * @return the place of the page {@code key} of the source, which the
     * site owns now.
     */
    private int ownPageAt(int s, int key) {
        int at = pageAt(s, key);
        if (at >= 0) {
            if (keys[s][at] >= 0) {
                pages[s][at] = pages[s][at].clone();
                keys[s][at] = key | OWN;
                own();
            }
            return at;
        }
        at = -at - 1;
        int n = pageCounts[s];
        if (n == keys[s].length) {
            int length = n + (n >> 2) + 2;
            keys[s] = Arrays.copyOf(keys[s], length);
            pages[s] = Arrays.copyOf(pages[s], length);
        }
        System.arraycopy(keys[s], at, keys[s], at + 1, n - at);
        System.arraycopy(pages[s], at, pages[s], at + 1, n - at);
        keys[s][at] = key | OWN;
        pages[s][at] = new long[CallSitePages.PAGE_LONGS];
        pageCounts[s] = n + 1;
        own();
        return at;
    }

    private void own() {
        shared.ownPage(this, ownPages++ == 0);
    }

    /**
     * Replaces the pages that the site owns by shared ones.
     */
    void seal() {
        for (int s = 0; s < sourceCount; ++s) {
            for (int p = 0; p < pageCounts[s]; ++p) {
                if (keys[s][p] < 0) {
                    pages[s][p] = shared.share(pages[s][p]);
                    keys[s][p] &= ~OWN;
                }
            }
        }
        ownPages = 0;
    }

    void forEachShared(Consumer<long[]> action) {
        for (int s = 0; s < sourceCount; ++s) {
            for (int p = 0; p < pageCounts[s]; ++p) {
                if (keys[s][p] >= 0) {
                    action.accept(pages[s][p]);
                }
            }
        }
    }

    /**
     * @return the estimated bytes without the shared pages.
     */
    long bytes() {
        long bytes = 120 + ownPages * EdgeSourceCensus.arrayBytes(CallSitePages.PAGE_LONGS, 8);
        for (int s = 0; s < sourceCount; ++s) {
            bytes += EdgeSourceCensus.arrayBytes(keys[s].length, 4) * 2 + 20;
        }
        return bytes;
    }

    /**
     * Reads the edges by source and then by ordinal. The owner checks that no
     * edge was added meanwhile.
     */
    final class Cursor {

        private int s = -1;

        private int p;

        private int word;

        private long bits;

        Cursor() {
            advance();
        }

        private void advance() {
            while (bits == 0) {
                if (s >= 0 && p < pageCounts[s]) {
                    if (word < CallSitePages.PAGE_LONGS) {
                        bits = pages[s][p][word++];
                    } else {
                        ++p;
                        word = 0;
                    }
                } else {
                    if (s + 1 >= sourceCount) {
                        s = sourceCount;
                        return;
                    }
                    ++s;
                    p = 0;
                    word = 0;
                }
            }
        }

        boolean hasNext() {
            return bits != 0;
        }

        EdgeSource source() {
            return sources[s];
        }

        /**
         * @return the callee of the edge, after which the cursor moves on:
         * the source is read before.
         */
        CSMethod next() {
            if (bits == 0) {
                throw new NoSuchElementException();
            }
            int bit = Long.numberOfTrailingZeros(bits);
            int ordinal = ((keys[s][p] & ~OWN) << CallSitePages.SHIFT) + ((word - 1) << 6) + bit;
            bits &= bits - 1;
            if (bits == 0) {
                advance();
            }
            return shared.callee(ordinal);
        }
    }
}
