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

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/**
 * What the {@link SitePages} of all call sites share (option
 * {@code call-site-pages}): the ordinals of the callees, and one array per
 * content of the pages that no site writes any more. A site writes pages of
 * its own; when too many are, all are sealed, that is replaced by the shared
 * page of their content, which is never written again. Draws no identity hash
 * code. Used by the solver's thread only.
 */
public final class CallSitePages {

    /**
     * Number of the bits of an ordinal that select a bit of its page.
     */
    static final int SHIFT = 9;

    static final int PAGE_LONGS = 1 << (SHIFT - 6);

    private static final int INITIAL_LENGTH = 1 << 10;

    /**
     * Whether each call site with pages also keeps its edges in a table, and
     * each answer is compared with the table's; a test sets it.
     */
    static boolean verify = Boolean.getBoolean("spd.sitepages.verify");

    /**
     * The pages that sites may own together before all are sealed.
     */
    private final int maxOwnPages;

    /**
     * A site's table of at least this many slots gives way to pages when it
     * has to grow.
     */
    final int minCapacity;

    /**
     * The callees by ordinal; ordinal 0 is none.
     */
    private CSMethod[] callees = new CSMethod[INITIAL_LENGTH];

    private int ordinals;

    /**
     * The shared pages, by content; length a power of two.
     */
    private long[] @Nullable [] table = new long[INITIAL_LENGTH][];

    private int count;

    private final List<SitePages> sites = new ArrayList<>();

    /**
     * The sites that own a page.
     */
    private final List<SitePages> owners = new ArrayList<>();

    private int ownPages;

    public CallSitePages() {
        this(1 << 17, 512);
    }

    CallSitePages(int maxOwnPages, int minCapacity) {
        this.maxOwnPages = maxOwnPages;
        this.minCapacity = minCapacity;
    }

    /**
     * @return the ordinal of {@code callee}, given here at its first use.
     */
    int ordinalOf(CSMethod callee) {
        int ordinal = callee.pageOrdinal;
        if (ordinal == 0) {
            ordinal = ++ordinals;
            if (ordinal == callees.length) {
                callees = Arrays.copyOf(callees, ordinal + (ordinal >> 1));
            }
            callees[ordinal] = callee;
            callee.pageOrdinal = ordinal;
        }
        return ordinal;
    }

    CSMethod callee(int ordinal) {
        return callees[ordinal];
    }

    void addSite(SitePages site) {
        sites.add(site);
    }

    void removeSite(SitePages site) {
        sites.remove(site);
        if (owners.remove(site)) {
            ownPages -= site.ownPages();
        }
    }

    /**
     * Counts a page that {@code site} owns from now on.
     */
    void ownPage(SitePages site, boolean first) {
        ++ownPages;
        if (first) {
            owners.add(site);
        }
    }

    /**
     * Seals the pages of every site if they are too many. Called after an
     * edge was added.
     */
    void sealIfMany() {
        if (ownPages > maxOwnPages) {
            for (SitePages site : owners) {
                site.seal();
            }
            owners.clear();
            ownPages = 0;
        }
    }

    /**
     * @return the shared page equal to {@code page}, which is that one from
     * now on if there is none; the caller writes {@code page} no more.
     */
    long[] share(long[] page) {
        int at = placeOf(table, page);
        long[] shared = table[at];
        if (shared != null) {
            return shared;
        }
        if (count >= table.length >> 1) {
            rebuild();
            at = placeOf(table, page);
        }
        table[at] = page;
        ++count;
        return page;
    }

    /**
     * Makes a table of the shared pages that sites hold now: pages that gave
     * way to others are dropped.
     */
    private void rebuild() {
        long[] @Nullable [] old = table;
        table = new long[INITIAL_LENGTH][];
        count = 0;
        for (SitePages site : sites) {
            site.forEachShared(this::keep);
        }
        if (table.length < old.length) {
            // as long as before: the next rebuild comes after as many pages
            grow(old.length);
        }
    }

    private void keep(long[] page) {
        int at = placeOf(table, page);
        if (table[at] == null) {
            table[at] = page;
            if (++count > table.length >> 2) {
                grow(table.length * 2);
            }
        }
    }

    private void grow(int length) {
        long[] @Nullable [] grown = new long[length][];
        for (long[] page : table) {
            if (page != null) {
                grown[placeOf(grown, page)] = page;
            }
        }
        table = grown;
    }

    private static int placeOf(long[] @Nullable [] table, long[] page) {
        int mask = table.length - 1;
        long h = 0;
        for (long word : page) {
            h = (h ^ word) * 0x9E3779B97F4A7C15L;
            h ^= h >>> 32;
        }
        int at = (int) h & mask;
        for (long[] held = table[at]; held != null; held = table[at]) {
            if (Arrays.equals(held, page)) {
                return at;
            }
            at = (at + 1) & mask;
        }
        return at;
    }

    /**
     * @return the sites with pages, for tests.
     */
    List<SitePages> sites() {
        return sites;
    }
}
