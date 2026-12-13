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

import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;

/**
 * Fixture for {@link ProbeSnapshotTest}: sleeps past the solver's time limit
 * at the {@link #stopAt}-th new points-to set, so that a solve with
 * {@code time-limit:1} stops there with work pending, and records whether
 * the solve was stopped by the time limit.
 */
public class SnapshotStopPlugin implements Plugin {

    /** No sleep: the solve runs to its fixed point. */
    static final int NEVER = -1;

    /** How long to sleep, past the one-second time limit. */
    static final long SLEEP_MILLIS = 1500;

    /** The new points-to set (counted from 1) to sleep at. */
    static volatile int stopAt = NEVER;

    /** Whether the last solve was stopped by the time limit. */
    static volatile boolean stopped;

    /** Whether the last solve has slept past the time limit. */
    static volatile boolean slept;

    private Solver solver;

    private int seen;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        seen = 0;
        stopped = false;
        slept = false;
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        if (++seen == stopAt) {
            try {
                Thread.sleep(SLEEP_MILLIS);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                throw new IllegalStateException("interrupted before the time limit", e);
            }
            slept = true;
        }
    }

    @Override
    public void onFinish() {
        stopped = solver.isStoppedByTimeLimit();
    }
}
