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

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.config.ConfigException;

import java.util.SplittableRandom;

/**
 * A seeded order of the work list, for runs that check that the solved
 * result does not depend on it. {@value #SEED_PROPERTY} turns it on,
 * {@value #WINDOW_PROPERTY} is the number of oldest pending pointers a poll
 * chooses from, and {@value #HASHES_PROPERTY} draws that many identity hash
 * codes before the solve, which moves every later draw of its thread.
 * Call edges are still polled before pointers; each poll takes the oldest or
 * the newest of them.
 */
final class PollOrder {

    private static final Logger logger = LoggerFactory.getLogger(PollOrder.class);

    static final String SEED_PROPERTY = "spd.order.seed";

    static final String WINDOW_PROPERTY = "spd.order.window";

    static final String HASHES_PROPERTY = "spd.order.hashes";

    private static final int DEFAULT_WINDOW = 64;

    private final SplittableRandom random;

    private final int window;

    private PollOrder(long seed, int window) {
        this.random = new SplittableRandom(seed);
        this.window = window;
    }

    /**
     * @return the order that {@value #SEED_PROPERTY} asks for, or null for
     * the work list's own order.
     */
    static @Nullable PollOrder ofProperties() {
        String seed = System.getProperty(SEED_PROPERTY);
        if (seed == null) {
            return null;
        }
        int window = Integer.getInteger(WINDOW_PROPERTY, DEFAULT_WINDOW);
        if (window < 1) {
            throw new ConfigException(WINDOW_PROPERTY + " must be >= 1: " + window);
        }
        logger.warn("THE WORK LIST IS POLLED IN A SEEDED ORDER, FOR TESTS ONLY: -D{}={}",
                SEED_PROPERTY, seed);
        try {
            return new PollOrder(Long.parseLong(seed), window);
        } catch (NumberFormatException e) {
            throw new ConfigException(SEED_PROPERTY + " must be a long: " + seed, e);
        }
    }

    /**
     * Draws the identity hash codes that {@value #HASHES_PROPERTY} asks for
     * on the current thread.
     */
    static void drawHashes() {
        int count = Integer.getInteger(HASHES_PROPERTY, 0);
        for (int i = 0; i < count; ++i) {
            System.identityHashCode(new Object());
        }
    }

    /**
     * @return the place, counted from the oldest, of the pending pointer
     * to poll.
     */
    int nextPointer(int pending) {
        return random.nextInt(Math.min(pending, window));
    }

    boolean newestCallEdge() {
        return random.nextBoolean();
    }
}
