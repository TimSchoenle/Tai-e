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

package pascal.taie.analysis.pta.core.solver;

import org.junit.jupiter.api.Test;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;

import java.util.Arrays;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Checks that the table of equal packed deltas is indexed by the hash of
 * their words without the links: which deltas evict each other, and so every
 * counter that depends on sharing, does not depend on the links.
 */
class WorkListEqualHashTest {

    private static final int OBJECTS = 50_000;

    /** Sets of different block counts: enough pairs of them share a slot. */
    private static final int CANDIDATES = 100;

    @Test
    void deltasShareASlotByTheirWordsWithoutTheLinks() {
        CSObj[] objs = TestElements.objects(OBJECTS);
        PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet[] sets = new PointsToSet[CANDIDATES];
        int[] slot = new int[CANDIDATES];
        int[] linkedSlot = new int[CANDIDATES];
        for (int c = 0; c < CANDIDATES; ++c) {
            sets[c] = factory.make();
            for (int i = 0; i < OBJECTS - c * 128; i += 32) {
                sets[c].addObject(objs[i]);
            }
            long[] words = factory.toPackedLarge(sets[c]);
            assertNotNull(words);
            assertTrue(words.length >= 512, "words: " + words.length);
            linkedSlot[c] = slot(words);
            for (int at = 0; at < words.length; at += 1 + Long.bitCount(words[at] & 0xFF)) {
                words[at] &= 0xFFFFFFFF000000FFL;
            }
            slot[c] = slot(words);
        }
        int evicting = 0;
        int apart = 0;
        for (int a = 0; a < CANDIDATES; ++a) {
            for (int b = a + 1; b < CANDIDATES; ++b) {
                if ((slot[a] == slot[b]) == (linkedSlot[a] == linkedSlot[b])) {
                    continue;
                }
                // a is found again only if b does not evict it
                WorkList workList = new WorkList(factory, true);
                workList.addEntry(TestElements.pointer(0), sets[a]);
                workList.addEntry(TestElements.pointer(1), sets[b]);
                workList.addEntry(TestElements.pointer(2), sets[a]);
                assertEquals(slot[a] == slot[b] ? 0 : 1, workList.equalShares(), a + " " + b);
                if (slot[a] == slot[b]) {
                    ++evicting;
                } else {
                    ++apart;
                }
            }
        }
        assertTrue(evicting > 0 && apart > 0, "evicting " + evicting + " apart " + apart);
    }

    /** The slot of words in a table of 256. */
    private static int slot(long[] words) {
        return (Arrays.hashCode(words) * 0x9E3779B9) >>> 24;
    }
}
