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

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.TestCallSites;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.util.AnalysisException;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.Collections;
import java.util.ConcurrentModificationException;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

class SiteSourcesTest {

    private static final int PAGE = SiteSources.PAGE_BITS;

    private static final Context CONTEXT = new Context() {
        @Override
        public int getLength() {
            return 0;
        }

        @Override
        public Object getElementAt(int i) {
            throw new IndexOutOfBoundsException(i);
        }
    };

    private static CSCallSite site() {
        return TestCallSites.detached(CONTEXT);
    }

    private static LambdaSource.Direct source(SiteSources set, boolean instanceTarget) {
        return new LambdaSource.Direct(
                new InvokeDynamic(null, null, "m", null, List.of(), List.of()),
                CONTEXT, set.newOrdinal(instanceTarget));
    }

    private static List<LambdaSource.Direct> sources(SiteSources set, int count) {
        List<LambdaSource.Direct> sources = new ArrayList<>();
        for (int i = 0; i < count; ++i) {
            sources.add(source(set, true));
        }
        return sources;
    }

    private static boolean sealed(SiteSources set) {
        return !set.line().contains("site_sources_seals=0");
    }

    @Test
    void aPairIsNewOnce() {
        SiteSources set = new SiteSources();
        LambdaSource.Direct a = source(set, true);
        LambdaSource.Direct b = source(set, true);
        CSCallSite first = site();
        CSCallSite second = site();
        assertFalse(set.contains(first, a));
        assertTrue(set.add(first, a));
        assertFalse(set.add(first, a));
        assertTrue(set.contains(first, a));
        assertFalse(set.contains(first, b));
        assertFalse(set.contains(second, a));
        assertTrue(set.add(second, a));
        assertTrue(set.add(first, b));
        assertEquals(3, set.size(true));
        assertEquals(0, set.size(false));
    }

    @Test
    void aPageHoldsOneKind() {
        SiteSources set = new SiteSources();
        Set<Integer> instancePages = new HashSet<>();
        Set<Integer> singlePages = new HashSet<>();
        Set<Integer> ordinals = new HashSet<>();
        for (int i = 0; i < 2 * PAGE + 1; ++i) {
            int instance = set.newOrdinal(true);
            int single = set.newOrdinal(false);
            assertTrue(ordinals.add(instance) && ordinals.add(single));
            instancePages.add(instance / PAGE);
            singlePages.add(single / PAGE);
        }
        assertEquals(3, instancePages.size());
        assertEquals(3, singlePages.size());
        instancePages.retainAll(singlePages);
        assertEquals(Set.of(), instancePages);
    }

    @Test
    void theSizesTellTheKindsApart() {
        SiteSources set = new SiteSources();
        CSCallSite site = site();
        set.add(site, source(set, true));
        set.add(site, source(set, false));
        set.add(site, source(set, false));
        assertEquals(1, set.size(true));
        assertEquals(2, set.size(false));
    }

    @Test
    void aSourceOnAPageBoundaryIsFound() {
        SiteSources set = new SiteSources();
        List<LambdaSource.Direct> sources = sources(set, 3 * PAGE);
        CSCallSite site = site();
        for (int i : List.of(0, 63, 64, PAGE - 1, PAGE, 3 * PAGE - 1)) {
            assertTrue(set.add(site, sources.get(i)), "" + i);
            assertFalse(set.add(site, sources.get(i)), "" + i);
            assertTrue(set.contains(site, sources.get(i)), "" + i);
        }
        assertEquals(6, set.size(true));
        assertEquals(3, counter(set, "private"));
        assertEquals(3, counter(set, "slots"));
        long[][] table = table(set, site);
        assertEquals(1L | 1L << 63, table[0][0]);
        assertEquals(1L, table[0][1]);
        assertEquals(1L << 63, table[0][PAGE / 64 - 1]);
        assertEquals(1L, table[1][0]);
        assertEquals(1L << 63, table[2][PAGE / 64 - 1]);
    }

    @Test
    void aSourceWithoutAnOrdinalIsRefused() {
        SiteSources set = new SiteSources();
        LambdaSource.Direct source = new LambdaSource.Direct(
                new InvokeDynamic(null, null, "m", null, List.of(), List.of()), CONTEXT, -1);
        CSCallSite site = site();
        assertThrows(IllegalStateException.class, () -> set.add(site, source));
        assertThrows(IllegalStateException.class, () -> set.contains(site, source));
        assertEquals(0, counter(set, "slots"));
    }

    private static Object field(SiteSources set, String name) {
        try {
            Field f = SiteSources.class.getDeclaredField(name);
            f.setAccessible(true);
            return f.get(set);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(name, e);
        }
    }

    private static long[][] table(SiteSources set, CSCallSite site) {
        return (long[][]) ((Map<?, ?>) field(set, "tables")).get(site);
    }

    /**
     * Two sites with the same sources; the pages of a third make the seal run.
     */
    @Test
    void equalPagesAreShared() {
        SiteSources set = new SiteSources(2);
        List<LambdaSource.Direct> sources = sources(set, 2 * PAGE);
        set.add(site(), sources.get(0));
        set.add(site(), sources.get(0));
        assertFalse(sealed(set));
        assertEquals(2, set.distinctPages());
        // not the first of its page, whose page would be equal to the others
        set.add(site(), sources.get(PAGE + 5));
        assertTrue(sealed(set));
        assertEquals(2, set.distinctPages());
        // a later private page of that content takes the shared one
        set.add(site(), sources.get(0));
        assertEquals(3, set.distinctPages());
        set.add(site(), sources.get(1));
        assertEquals(3, set.distinctPages());
        assertEquals(5, set.size(true));
    }

    @Test
    void aChangeOfASharedPageStaysAtItsSite() {
        SiteSources set = new SiteSources(2);
        List<LambdaSource.Direct> sources = sources(set, 2 * PAGE);
        CSCallSite first = site();
        CSCallSite second = site();
        set.add(first, sources.get(0));
        set.add(second, sources.get(0));
        set.add(site(), sources.get(PAGE));
        assertTrue(sealed(set));
        assertTrue(set.add(first, sources.get(1)));
        assertFalse(set.contains(second, sources.get(1)));
        assertTrue(set.contains(first, sources.get(0)));
        assertTrue(set.add(second, sources.get(1)));
        assertFalse(set.add(first, sources.get(1)));
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 2, 7, 1 << 20})
    void theModelOfRandomPairs(int minPrivatePages) {
        SiteSources set = new SiteSources(minPrivatePages);
        Random random = new Random(minPrivatePages);
        List<LambdaSource.Direct> sources = new ArrayList<>();
        List<CSCallSite> sites = new ArrayList<>();
        for (int i = 0; i < 12; ++i) {
            sites.add(site());
        }
        // as many sources of the two kinds, made while pairs are added
        Set<List<Object>> model = new HashSet<>();
        for (int step = 0; step < 60_000; ++step) {
            if (step % 10 == 0) {
                sources.add(source(set, random.nextBoolean()));
            }
            CSCallSite site = sites.get(random.nextInt(sites.size()));
            LambdaSource.Direct source = sources.get(random.nextInt(sources.size()));
            List<Object> pair = List.of(site, source.ordinal());
            if (random.nextInt(3) == 0) {
                assertEquals(model.contains(pair), set.contains(site, source), "step " + step);
            } else {
                assertEquals(model.add(pair), set.add(site, source), "step " + step);
            }
        }
        assertEquals(model.size(), set.size(true) + set.size(false));
        for (CSCallSite site : sites) {
            for (LambdaSource.Direct source : sources) {
                assertEquals(model.contains(List.of(site, source.ordinal())),
                        set.contains(site, source));
            }
        }
        assertEquals(minPrivatePages < 1 << 20, sealed(set));
    }

    private static long counter(SiteSources set, String name) {
        Matcher m = Pattern.compile("site_sources_" + name + "=(\\d+)").matcher(set.line());
        assertTrue(m.find(), name);
        return Long.parseLong(m.group(1));
    }

    /**
     * A copied page is private, is changed in place and is shared again.
     */
    @Test
    void aCopiedPageIsSharedAgain() {
        SiteSources set = new SiteSources(2);
        List<LambdaSource.Direct> sources = sources(set, 2 * PAGE);
        CSCallSite a = site();
        CSCallSite b = site();
        set.add(a, sources.get(0));
        set.add(b, sources.get(0));
        set.add(site(), sources.get(PAGE + 5));
        assertEquals(1, counter(set, "seals"));
        assertEquals(0, counter(set, "copies"));
        set.add(a, sources.get(1));
        assertEquals(1, counter(set, "copies"));
        set.add(a, sources.get(2));
        assertEquals(1, counter(set, "copies"));
        set.add(b, sources.get(1));
        set.add(b, sources.get(2));
        set.seal();
        assertEquals(2, set.distinctPages());
        assertEquals(7, set.size(true));
        assertEquals(7, counter(set, "pairs"));
    }

    /**
     * Groups of sites with equal sources, added in other orders and in turns.
     */
    @Test
    void equalSetsInOtherOrdersShareTheirPages() {
        SiteSources set = new SiteSources(16);
        List<LambdaSource.Direct> sources = sources(set, 2 * PAGE);
        List<List<LambdaSource.Direct>> orders = new ArrayList<>();
        List<CSCallSite> sites = new ArrayList<>();
        for (int i = 0; i < 8; ++i) {
            List<LambdaSource.Direct> order = new ArrayList<>(i < 4 ? sources
                    : sources.subList(5, 2 * PAGE - 5));
            Collections.shuffle(order, new Random(i));
            orders.add(order);
            sites.add(site());
        }
        for (int k = 0; k < 2 * PAGE; ++k) {
            for (int i = 0; i < 8; ++i) {
                if (k < orders.get(i).size()) {
                    assertTrue(set.add(sites.get(i), orders.get(i).get(k)));
                }
            }
        }
        set.seal();
        assertEquals(4 * 2 * PAGE + 4 * (2 * PAGE - 10), set.size(true));
        // both pages of the full set are full, hence one page
        assertEquals(3, set.distinctPages());
        for (int i = 0; i < 8; ++i) {
            assertEquals(i < 4, set.contains(sites.get(i), sources.get(4)));
            assertTrue(set.contains(sites.get(i), sources.get(5)));
        }
    }

    /**
     * The pages that no site holds any more are dropped.
     */
    @Test
    void theRebuildDropsDeadPages() {
        SiteSources set = new SiteSources(8);
        List<LambdaSource.Direct> sources = sources(set, PAGE);
        CSCallSite site = site();
        for (int i = 0; i < PAGE; ++i) {
            assertTrue(set.add(site, sources.get(i)));
            set.seal();
            assertTrue(counter(set, "sealed") < 9, set.line());
        }
        // one page is live: a rebuild at 8 pages, then one per 8 added ones
        assertEquals(PAGE / 8, counter(set, "rebuilds"));
        assertEquals(PAGE - 1, counter(set, "copies"));
        assertEquals(PAGE, set.size(true));
        assertEquals(1, set.distinctPages());
    }

    /**
     * A rebuild waits for as many new pages as were live at the last one.
     */
    @Test
    void theRebuildsBecomeRare() {
        SiteSources set = new SiteSources(1);
        List<LambdaSource.Direct> sources = sources(set, PAGE);
        for (int i = 0; i < PAGE; ++i) {
            set.add(site(), sources.get(i));
            set.seal();
        }
        assertEquals(PAGE, counter(set, "sealed"));
        // at 1, 2, 4, ... pages
        assertEquals(11, counter(set, "rebuilds"));
    }

    /**
     * Few live pages in many slots: a rebuild, which reads every slot, waits
     * for a sixteenth of the slots.
     */
    @Test
    void theRebuildWaitsForASixteenthOfTheSlots() {
        SiteSources set = new SiteSources(8);
        List<LambdaSource.Direct> sources = sources(set, 64 * PAGE);
        CSCallSite changing = site();
        set.add(changing, sources.get(63 * PAGE));
        for (int i = 1; i < 32; ++i) {
            set.add(site(), sources.get(63 * PAGE));
        }
        set.seal();
        assertEquals(32 * 64, counter(set, "slots"));
        assertEquals(1, counter(set, "sealed"));
        for (int i = 1; i <= 300; ++i) {
            set.add(changing, sources.get(63 * PAGE + i));
            set.seal();
        }
        // at 8 pages, then at 2 live ones and 128 new ones: i = 7, 135, 263
        assertEquals(3, counter(set, "rebuilds"));
    }

    /**
     * A page that a site holds survives the rebuild: an equal page that is
     * made afterwards becomes the same one.
     */
    @Test
    void aLivePageSurvivesTheRebuild() {
        SiteSources set = new SiteSources(8);
        List<LambdaSource.Direct> sources = sources(set, PAGE);
        CSCallSite live = site();
        set.add(live, sources.get(PAGE - 1));
        CSCallSite changing = site();
        for (int i = 0; counter(set, "rebuilds") < 2; ++i) {
            set.add(changing, sources.get(i));
            set.seal();
        }
        long[] page = table(set, live)[0];
        CSCallSite later = site();
        set.add(later, sources.get(PAGE - 1));
        set.seal();
        assertSame(page, table(set, live)[0]);
        assertSame(page, table(set, later)[0]);
        assertEquals(2, set.distinctPages());
    }

    /**
     * A sealed page holds the hash of its bits, also after it was copied.
     */
    @Test
    void aSealedPageHoldsItsHash() {
        SiteSources set = new SiteSources(2);
        List<LambdaSource.Direct> sources = sources(set, PAGE);
        CSCallSite first = site();
        CSCallSite second = site();
        set.add(first, sources.get(0));
        set.add(second, sources.get(1));
        set.seal();
        set.add(first, sources.get(2));
        set.seal();
        for (CSCallSite site : List.of(first, second)) {
            long[] page = table(set, site)[0];
            assertEquals(set.hash(page), page[PAGE / 64 + 1]);
            assertNotEquals(0, page[PAGE / 64 + 1]);
        }
    }

    @Test
    void theVerifiedSetSealsItsSet() {
        SiteSources checked = new SiteSources();
        SiteSources set = new SiteSources.Verified(checked);
        LambdaSource.Direct source = source(set, true);
        set.add(site(), source);
        set.seal();
        assertEquals(1, counter(checked, "seals"));
        assertEquals(0, counter(checked, "private"));
    }

    @Test
    void theSealWaitsForASixteenthOfTheSlots() {
        SiteSources set = new SiteSources(1);
        List<LambdaSource.Direct> sources = sources(set, 64 * PAGE);
        CSCallSite site = site();
        for (int page = 63; page > 59; --page) {
            set.add(site, sources.get(page * PAGE));
        }
        assertEquals(64, counter(set, "slots"));
        assertEquals(0, counter(set, "seals"));
        set.add(site, sources.get(0));
        assertEquals(1, counter(set, "seals"));
    }

    @Test
    void pagesHaveOtherHashes() {
        SiteSources set = new SiteSources();
        Set<Integer> hashes = new HashSet<>();
        for (int bit = 0; bit < PAGE; ++bit) {
            long[] page = new long[PAGE / 64 + 2];
            page[bit / 64] = 1L << bit;
            hashes.add(set.hash(page));
        }
        assertTrue(hashes.size() > PAGE - 10, "" + hashes.size());
    }

    /**
     * Pages that differ in a few bits of one word differ in the low bits of
     * their hashes, which select the slot of the page set.
     */
    @ParameterizedTest
    @ValueSource(ints = {0, PAGE / 64 - 2, PAGE / 64 - 1})
    void theLowBitsOfTheHashesDiffer(int word) {
        SiteSources set = new SiteSources();
        for (int shift : List.of(0, 25, 51)) {
            Set<Integer> low = new HashSet<>();
            for (long pattern = 0; pattern < 8192; ++pattern) {
                long[] page = new long[PAGE / 64 + 2];
                page[word] = pattern << shift;
                low.add(set.hash(page) & (1 << 17) - 1);
            }
            // 7,940 expected of random hashes
            assertTrue(low.size() > 7_500, shift + ": " + low.size());
        }
    }

    /**
     * Pages of one hash code that differ stay two pages.
     */
    @Test
    void pagesOfOneHashCodeAreCompared() {
        SiteSources set = new SiteSources() {
            @Override
            int hash(long[] page) {
                return 0;
            }
        };
        List<LambdaSource.Direct> sources = sources(set, PAGE);
        CSCallSite first = site();
        CSCallSite second = site();
        set.add(first, sources.get(0));
        set.add(second, sources.get(PAGE - 1));
        set.seal();
        assertEquals(2, set.distinctPages());
        assertFalse(set.contains(first, sources.get(PAGE - 1)));
        assertTrue(set.contains(second, sources.get(PAGE - 1)));
    }

    @Test
    void withoutCountersNothingIsCounted() {
        SiteSources set = new SiteSources(false);
        CSCallSite site = site();
        List<LambdaSource.Direct> sources = sources(set, 2);
        set.add(site, sources.get(0));
        set.seal();
        set.add(site, sources.get(1));
        assertEquals(0, counter(set, "pairs"));
        assertEquals(0, counter(set, "copies"));
        assertEquals(0L, field(set, "sealNanos"));
        assertEquals(2, set.size(true));
        SiteSources counting = new SiteSources(true);
        LambdaSource.Direct source = source(counting, true);
        for (int i = 0; i < 1000; ++i) {
            counting.add(site(), source);
        }
        counting.seal();
        assertEquals(1000, counter(counting, "pairs"));
        assertTrue((long) field(counting, "sealNanos") > 0);
    }

    @Test
    void thePairListKeepsItsPairs() {
        InstanceInvoInfos.PairList list = new InstanceInvoInfos.PairList();
        List<Object> added = new ArrayList<>();
        for (int i = 0; i < 100; ++i) {
            LambdaSource source = new LambdaSource.Direct(
                    new InvokeDynamic(null, null, "m", null, List.of(), List.of()), CONTEXT, i);
            CSCallSite site = site();
            if (i % 2 == 0) {
                list.reserve();
            }
            assertTrue(list.add(site, source));
            added.add(site);
            added.add(source);
            assertEquals(i + 1, list.size());
        }
        List<Object> visited = new ArrayList<>();
        list.forEach((site, source) -> {
            visited.add(site);
            visited.add(source);
        });
        assertEquals(added, visited);
        CSCallSite site = site();
        LambdaSource source = (LambdaSource) added.get(1);
        assertThrows(UnsupportedOperationException.class, () -> list.contains(site, source));
        assertThrows(ConcurrentModificationException.class,
                () -> list.forEach((s, o) -> list.add(site, source)));
    }

    @Test
    void theClearedSetIsEmpty() {
        SiteSources set = new SiteSources(1);
        CSCallSite site = site();
        LambdaSource.Direct source = source(set, true);
        set.add(site, source);
        set.add(site, source(set, false));
        set.clear();
        assertFalse(set.contains(site, source));
        assertEquals(0, set.size(true));
        assertEquals(0, set.distinctPages());
        assertEquals(0, set.newOrdinal(true));
        assertEquals(PAGE, set.newOrdinal(false));
        for (String name : List.of("sites", "pairs", "slots", "sealed", "private", "copies",
                "seals", "rebuilds", "seal_ms")) {
            assertEquals(0, counter(set, name), name);
        }
    }

    @Test
    void theOracleFindsAWrongAnswer() {
        SiteSources never = new SiteSources.Verified(new SiteSources() {
            @Override
            boolean add(CSCallSite csCallSite, LambdaSource.Direct source) {
                return false;
            }
        });
        LambdaSource.Direct source = source(never, true);
        assertThrows(AnalysisException.class, () -> never.add(site(), source));

        SiteSources blind = new SiteSources.Verified(new SiteSources() {
            @Override
            boolean contains(CSCallSite csCallSite, LambdaSource.Direct s) {
                return false;
            }
        });
        LambdaSource.Direct other = source(blind, true);
        CSCallSite site = site();
        assertTrue(blind.add(site, other));
        assertThrows(AnalysisException.class, () -> blind.contains(site, other));
    }

    @Test
    void theOracleComparesTheSizes() {
        SiteSources.Verified more = new SiteSources.Verified(new SiteSources() {
            @Override
            long size(boolean instanceTargets) {
                return super.size(instanceTargets) + 1;
            }
        });
        assertThrows(AnalysisException.class, () -> more.checkSize("test"));
        SiteSources.Verified right = new SiteSources.Verified(new SiteSources());
        right.add(site(), source(right, false));
        right.checkSize("test");
    }

    /**
     * The ordinal is no part of the identity of a source.
     */
    @Test
    void theOrdinalIsNoIdentity() {
        InvokeDynamic indy = new InvokeDynamic(null, null, "m", null, List.of(), List.of());
        LambdaSource a = new LambdaSource.Direct(indy, CONTEXT, 1);
        LambdaSource b = new LambdaSource.Direct(indy, CONTEXT, 2);
        assertEquals(a, b);
        assertEquals(a.hashCode(), b.hashCode());
        assertNotEquals(a, new LambdaSource(indy, CONTEXT));
        assertFalse(a.isChained());
    }
}
