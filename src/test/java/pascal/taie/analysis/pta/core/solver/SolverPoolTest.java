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

import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicIntegerArray;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

class SolverPoolTest {

    @Test
    void everyIndexOnceOnNamedWorkers() {
        SolverPool pool = new SolverPool(3);
        assertFalse(pool.isStarted(), "started before the first step");
        Set<String> names = ConcurrentHashMap.newKeySet();
        for (int n : new int[]{0, 1, 7, 1000, 4097}) {
            AtomicIntegerArray seen = new AtomicIntegerArray(n);
            pool.forEach(n, i -> {
                seen.incrementAndGet(i);
                names.add(Thread.currentThread().getName());
            });
            for (int i = 0; i < n; ++i) {
                assertEquals(1, seen.get(i), "index " + i + " of " + n);
            }
        }
        assertEquals(5, pool.steps());
        assertTrue(pool.isStarted());
        assertFalse(names.isEmpty());
        for (String name : names) {
            assertTrue(name.startsWith("pta-solver-"), name);
        }
        pool.shutdown();
    }

    @Test
    void refusesWorkAfterShutdownAndShutdownIsIdempotent() {
        SolverPool pool = new SolverPool(2);
        pool.forEach(10, i -> { });
        pool.shutdown();
        pool.shutdown();
        assertTrue(pool.isShutdown());
        assertThrows(IllegalStateException.class, () -> pool.forEach(1, i -> { }));
        SolverPool unused = new SolverPool(2);
        unused.shutdown();
        assertFalse(unused.isStarted(), "shutdown started the workers");
    }

    @Test
    void rethrowsTheBodysException() {
        SolverPool pool = new SolverPool(2);
        IllegalArgumentException thrown = new IllegalArgumentException("index 5");
        IllegalArgumentException caught = assertThrows(IllegalArgumentException.class,
                () -> pool.forEach(100, i -> {
                    if (i == 5) {
                        throw thrown;
                    }
                }));
        assertSame(thrown.getClass(), caught.getClass());
        pool.shutdown();
        assertThrows(IllegalArgumentException.class, () -> new SolverPool(0));
    }

    @Test
    void histogramCountsAndSumsByPowerOfTwo() {
        Log2Histogram h = new Log2Histogram();
        assertEquals("none", h.toString());
        for (int size : new int[]{0, 1, 2, 3, 4, 1023, 1024}) {
            h.record(size);
        }
        assertEquals(1, h.count(0));
        assertEquals(1, h.count(1));
        assertEquals(2, h.count(2));
        assertEquals(5, h.sum(2));
        assertEquals(1, h.count(3));
        assertEquals(1, h.count(10));
        assertEquals(1, h.count(11));
        assertEquals("<1: 1 (0); <2: 1 (1); <4: 2 (5); <8: 1 (4); <1024: 1 (1023); <2048: 1 (1024)",
                h.toString());
        assertThrows(IllegalArgumentException.class, () -> h.record(-1));
        h.clear();
        assertEquals("none", h.toString());
    }
}
