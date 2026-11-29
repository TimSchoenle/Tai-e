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
import org.junit.jupiter.api.Timeout;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.TestElements;

import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link LambdaEventEdges} tells exactly the edges offered before in the
 * event, as long as it keeps them.
 */
@Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
class LambdaEventEdgesTest {

    private record Offer(int site, int shape, int callee) {
    }

    private final CSCallSite[] sites = Stream.generate(TestElements::csCallSite)
            .limit(3).toArray(CSCallSite[]::new);

    private final LambdaShape[] shapes = IntStream.range(0, LambdaEventEdges.MAX_SHAPES + 2)
            .mapToObj(i -> new LambdaShape(i, null)).toArray(LambdaShape[]::new);

    private static CSMethod[] callees(int n) {
        return Stream.generate(TestElements::csMethod).limit(n).toArray(CSMethod[]::new);
    }

    @Test
    void tellsTheEdgesOfTheCurrentSiteOfferedBefore() {
        LambdaEventEdges edges = new LambdaEventEdges();
        for (int seed = 0; seed < 60; ++seed) {
            Random random = new Random(seed);
            // the larger ones grow the table several times
            CSMethod[] callees = callees(2 + random.nextInt(seed % 10 == 0 ? 3000 : 60));
            Set<Offer> seen = new HashSet<>();
            int site = 0;
            int repeats = 0;
            for (int i = 0; i < callees.length * 20; ++i) {
                if (random.nextInt(callees.length * 4) == 0) {
                    int next = random.nextInt(sites.length);
                    if (next != site) {
                        seen.clear();
                        site = next;
                    }
                }
                Offer offer = new Offer(site, random.nextInt(LambdaEventEdges.MAX_SHAPES),
                        random.nextInt(callees.length));
                boolean expected = !seen.add(offer);
                repeats += expected ? 1 : 0;
                assertEquals(expected, edges.offer(sites[site], shapes[offer.shape()],
                        callees[offer.callee()]), "seed " + seed + " offer " + i);
            }
            assertTrue(repeats > 0, "no repeated offer in seed " + seed);
            edges.clear();
            assertTrue(edges.isClear());
            assertEquals(LambdaEventEdges.MIN_CAPACITY, edges.capacity());
        }
    }

    @Test
    void clearForgetsTheEdges() {
        LambdaEventEdges edges = new LambdaEventEdges();
        CSMethod callee = TestElements.csMethod();
        assertFalse(edges.offer(sites[0], shapes[0], callee));
        assertTrue(edges.offer(sites[0], shapes[0], callee));
        edges.clear();
        assertTrue(edges.isClear());
        assertFalse(edges.offer(sites[0], shapes[0], callee));
        assertTrue(edges.offer(sites[0], shapes[0], callee));
    }

    @Test
    void edgesBeyondTheShapesCountAsNew() {
        LambdaEventEdges edges = new LambdaEventEdges();
        CSMethod callee = TestElements.csMethod();
        for (LambdaShape shape : shapes) {
            assertFalse(edges.offer(sites[0], shape, callee));
        }
        for (int i = 0; i < shapes.length; ++i) {
            assertEquals(i < LambdaEventEdges.MAX_SHAPES,
                    edges.offer(sites[0], shapes[i], callee), "shape " + i);
        }
        // the shapes are numbered anew at each call site
        LambdaShape last = shapes[shapes.length - 1];
        assertFalse(edges.offer(sites[1], last, callee));
        assertTrue(edges.offer(sites[1], last, callee));
    }

    /**
     * A shape that is not interned is another one: edges are told equal by
     * identity only.
     */
    @Test
    void equalShapesOfOtherIdentityAreApart() {
        LambdaEventEdges edges = new LambdaEventEdges();
        CSMethod callee = TestElements.csMethod();
        assertFalse(edges.offer(sites[0], new LambdaShape(1, List.of()), callee));
        assertFalse(edges.offer(sites[0], new LambdaShape(1, List.of()), callee));
    }

    @Test
    void theTableStopsGrowingAndForgetsNothing() {
        LambdaEventEdges edges = new LambdaEventEdges();
        int kept = LambdaEventEdges.MAX_CAPACITY / 2;
        CSMethod[] callees = callees(kept + 10);
        for (CSMethod callee : callees) {
            assertFalse(edges.offer(sites[0], shapes[0], callee));
        }
        assertEquals(LambdaEventEdges.MAX_CAPACITY, edges.capacity());
        for (int i = 0; i < callees.length; ++i) {
            assertEquals(i < kept, edges.offer(sites[0], shapes[0], callees[i]), "callee " + i);
        }
        edges.clear();
        assertEquals(LambdaEventEdges.MIN_CAPACITY, edges.capacity());
    }

    /**
     * Two sites in turn while the stamps wrap, after a jump over most of the
     * stamps: an edge of an earlier turn is never taken for one of this turn.
     */
    @Test
    void theStampsWrap() {
        LambdaEventEdges edges = new LambdaEventEdges();
        CSMethod callee = TestElements.csMethod();
        // offered at the first turn and never again before the stamps wrap,
        // so that their slots still hold the stamp of the first turn then
        CSMethod[] early = callees(50);
        for (CSMethod other : early) {
            assertFalse(edges.offer(sites[0], shapes[0], other));
        }
        int firstWrapped = 5;
        edges.siteStamp = Integer.MAX_VALUE / LambdaEventEdges.MAX_SHAPES
                * LambdaEventEdges.MAX_SHAPES
                - (firstWrapped - 1) * LambdaEventEdges.MAX_SHAPES;
        int wrong = 0;
        for (int i = 1; i <= firstWrapped + 10; ++i) {
            if (i == firstWrapped) {
                assertTrue(edges.siteStamp > Integer.MAX_VALUE - LambdaEventEdges.MAX_SHAPES);
                for (CSMethod other : early) {
                    assertFalse(edges.offer(sites[i & 1], shapes[0], other), "a stale stamp");
                }
            }
            wrong += edges.offer(sites[i & 1], shapes[0], callee) ? 1 : 0;
            wrong += edges.offer(sites[i & 1], shapes[0], callee) ? 0 : 1;
        }
        assertEquals(0, wrong);
    }
}
