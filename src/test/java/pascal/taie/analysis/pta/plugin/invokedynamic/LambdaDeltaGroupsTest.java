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
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.IntType;
import pascal.taie.language.type.LongType;
import pascal.taie.language.type.ShortType;
import pascal.taie.util.Indexer;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link LambdaDeltaGroups} gives the kept grouping exactly for a large set
 * equal to the one it was made of.
 */
class LambdaDeltaGroupsTest {

    private static final PrimitiveType[] TYPES = {
            IntType.INT, LongType.LONG, ShortType.SHORT};

    private final CSObj[] objects = TestElements.objects(LambdaDeltaGroups.MAX_OBJECTS + 1);

    private final PointsToSetFactory factory =
            new PointsToSetFactory(TestElements.indexer(objects));

    private final LambdaDeltaGroups groups = new LambdaDeltaGroups(factory,
            LambdaDeltaGroupsTest::groupOf, null);

    private static ReceiverGroups<Type, CSObj> groupOf(PointsToSet pts) {
        // the objects have no types here: some function of the object
        return ReceiverGroups.group(pts, obj -> TYPES[obj.getIndex() % TYPES.length]);
    }

    private static List<Object> order(ReceiverGroups<Type, CSObj> groups) {
        List<Object> order = new ArrayList<>();
        groups.forEachGroup(new ReceiverGroups.Visitor<Type, CSObj, Type>() {
            @Override
            public Type enter(Type key) {
                order.add(key);
                return key;
            }

            @Override
            public void accept(Type state, CSObj obj) {
                order.add(obj);
            }
        });
        return order;
    }

    private PointsToSet set(int from, int to) {
        PointsToSet set = factory.make();
        for (int i = from; i < to; ++i) {
            set.addObject(objects[i]);
        }
        return set;
    }

    @Test
    void anEqualLargeSetTakesTheGrouping() {
        PointsToSet pts = set(10, 110);
        assertNull(groups.find(pts));
        ReceiverGroups<Type, CSObj> made = groups.group(pts);
        assertSame(made, groups.find(pts));
        PointsToSet equal = factory.make();
        for (int i = 109; i >= 10; --i) {
            equal.addObject(objects[i]);
        }
        assertSame(made, groups.find(equal));
        assertEquals(order(groupOf(equal)), order(made));
        groups.clear();
        assertFalse(groups.isKeeping());
        assertNull(groups.find(equal));
    }

    @Test
    void anotherSetDoesNot() {
        groups.group(set(10, 110));
        assertNull(groups.find(set(10, 109)), "subset");
        assertNull(groups.find(set(10, 111)), "superset");
        assertNull(groups.find(set(11, 111)), "same size");
        PointsToSet grown = set(10, 110);
        ReceiverGroups<Type, CSObj> made = groups.group(grown);
        // the set may change after the event: the kept words are a copy
        grown.addObject(objects[200]);
        assertNull(groups.find(grown));
        assertSame(made, groups.find(set(10, 110)));
    }

    @Test
    void aSmallSetIsNeitherKeptNorFound() {
        groups.group(set(0, 5));
        assertFalse(groups.isKeeping());
        // a large set of few objects, and a small one of the same objects
        PointsToSet few = set(0, 30);
        few.removeIf(o -> o.getIndex() >= 5);
        assertTrue(factory.isLarge(few));
        ReceiverGroups<Type, CSObj> made = groups.group(few);
        assertNull(groups.find(set(0, 5)), "its order may differ");
        PointsToSet fewAgain = set(0, 40);
        fewAgain.removeIf(o -> o.getIndex() >= 5);
        assertSame(made, groups.find(fewAgain));
        groups.group(set(0, 5));
        assertSame(made, groups.find(fewAgain), "a small set leaves the kept grouping");
    }

    @Test
    void theLastLargeSetIsKept() {
        groups.group(set(0, 100));
        groups.group(set(0, 101));
        assertNull(groups.find(set(0, 100)));
        assertNotNull(groups.find(set(0, 101)));
    }

    @Test
    void aSetOfTooManyObjectsIsNotKept() {
        groups.group(set(0, LambdaDeltaGroups.MAX_OBJECTS));
        assertTrue(groups.isKeeping());
        groups.group(set(0, LambdaDeltaGroups.MAX_OBJECTS + 1));
        assertFalse(groups.isKeeping());
    }

    @Test
    void aSetOfTooManyWordsIsNotKept() {
        // each object in a block of its own: a header and a word
        int stride = Long.SIZE * 64;
        PointsToSetFactory far = new PointsToSetFactory(new Indexer<>() {
            @Override
            public int getIndex(CSObj o) {
                return o.getIndex() * stride;
            }

            @Override
            public CSObj getObject(int index) {
                return objects[index / stride];
            }
        });
        LambdaDeltaGroups farGroups = new LambdaDeltaGroups(far, LambdaDeltaGroupsTest::groupOf,
                null);
        PointsToSet pts = far.make();
        for (int i = 0; i < LambdaDeltaGroups.MAX_WORDS / 2; ++i) {
            pts.addObject(objects[i]);
        }
        assertEquals(LambdaDeltaGroups.MAX_WORDS, far.packedLargeLength(pts));
        farGroups.group(pts);
        assertTrue(farGroups.isKeeping());
        pts.addObject(objects[LambdaDeltaGroups.MAX_WORDS / 2]);
        farGroups.group(pts);
        assertFalse(farGroups.isKeeping());
    }

    @Test
    void theCountersTellWhyAGroupingIsNotReused() {
        LambdaCounters counters = new LambdaCounters();
        LambdaDeltaGroups counted = new LambdaDeltaGroups(factory,
                LambdaDeltaGroupsTest::groupOf, counters);
        counted.group(set(0, 100));
        // as many objects
        counted.group(set(1, 101));
        // again the one before the last, with as many objects
        counted.group(set(0, 100));
        counted.group(set(0, 90));
        counted.group(set(0, LambdaDeltaGroups.MAX_OBJECTS + 1));
        // the set kept before the last one, though a refused set came between
        counted.group(set(0, 100));
        counters.largeDelta(false, 100);
        counters.largeDelta(true, 70);
        int words = factory.packedLargeLength(set(0, 100));
        assertEquals(" large_deltas=2/1 large_delta_objects=170/70 delta_misses=5"
                + " delta_misses_equal_size=2 delta_misses_equal_before_last=2"
                + " delta_words_copied=" + 5 * words + " deltas_refused=1",
                counters.deltasText());
        counted.clear();
        counted.group(set(0, 90));
        assertTrue(counters.deltasText().contains("delta_misses_equal_before_last=2 "),
                "forgotten with the grouping");
    }

    @Test
    void randomSetsGetEqualGroupings() {
        Random random = new Random(7);
        int hits = 0;
        for (int i = 0; i < 5000; ++i) {
            PointsToSet pts = factory.make();
            int n = 4 + random.nextInt(8);
            for (int k = 0; k < 24; ++k) {
                pts.addObject(objects[random.nextInt(n)]);
            }
            ReceiverGroups<Type, CSObj> found = groups.find(pts);
            hits += found != null ? 1 : 0;
            ReceiverGroups<Type, CSObj> used = found != null ? found : groups.group(pts);
            assertEquals(order(groupOf(pts)), order(used));
        }
        assertTrue(hits > 100, "hits " + hits);
    }
}
