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

import java.util.concurrent.ForkJoinPool;
import java.util.concurrent.ForkJoinWorkerThread;
import java.util.concurrent.RecursiveAction;
import java.util.function.IntConsumer;

/**
 * The worker threads of one solve, for read-only data-parallel steps that
 * the solver thread starts and waits for (such as the exception analysis's
 * covered-caller check). Its {@link ForkJoinPool} is created on the first
 * {@link #forEach}, holds as many daemon workers as the machine has
 * processors, names them {@code pta-solver-<n>}, and keeps them alive
 * between steps; {@link #shutdown} ends them. Unlike the common pool, it is
 * not shared with other code of the JVM, and its workers do not time out
 * and restart between the steps of a solve.
 */
public final class SolverPool {

    private static final String THREAD_PREFIX = "pta-solver-";

    /**
     * Each task of a {@link #forEach} over n indices takes at most
     * {@code n / (parallelism * SPLITS_PER_WORKER)} of them, so that a
     * worker that finishes early can take another.
     */
    private static final int SPLITS_PER_WORKER = 4;

    private final int parallelism;

    private @Nullable ForkJoinPool pool;

    private boolean shutdown;

    /**
     * Number of {@link #forEach} calls, for the log and tests.
     */
    private long steps;

    public SolverPool() {
        this(Runtime.getRuntime().availableProcessors());
    }

    SolverPool(int parallelism) {
        if (parallelism < 1) {
            throw new IllegalArgumentException("parallelism must be at least 1, got "
                    + parallelism);
        }
        this.parallelism = parallelism;
    }

    /**
     * Runs {@code body} on every index in {@code [0, n)} on the workers and
     * returns when all are done; each index once, in no particular order
     * and possibly at the same time, so {@code body} must only write state
     * of its own index. An exception of {@code body} is rethrown here.
     *
     * @throws IllegalStateException if the pool was shut down
     */
    public void forEach(int n, IntConsumer body) {
        ForkJoinPool p = pool();
        ++steps;
        int grain = Math.max(1, n / (parallelism * SPLITS_PER_WORKER));
        p.invoke(new Range(0, n, grain, body));
    }

    private ForkJoinPool pool() {
        if (shutdown) {
            throw new IllegalStateException("solver pool was shut down");
        }
        ForkJoinPool p = pool;
        if (p == null) {
            p = new ForkJoinPool(parallelism, SolverPool::newWorker, null, false);
            pool = p;
        }
        return p;
    }

    private static ForkJoinWorkerThread newWorker(ForkJoinPool pool) {
        ForkJoinWorkerThread worker = new ForkJoinWorkerThread(pool) {
        };
        worker.setName(THREAD_PREFIX + worker.getPoolIndex());
        worker.setDaemon(true);
        return worker;
    }

    /**
     * Ends the workers (they finish no step, as the solver thread waits for
     * each); the pool refuses work afterwards. Idempotent.
     */
    public void shutdown() {
        shutdown = true;
        ForkJoinPool p = pool;
        if (p != null) {
            p.shutdownNow();
        }
    }

    /**
     * @return whether {@link #shutdown} was called.
     */
    public boolean isShutdown() {
        return shutdown;
    }

    /**
     * @return whether the workers were started, by a {@link #forEach}.
     */
    public boolean isStarted() {
        return pool != null;
    }

    /**
     * @return the number of {@link #forEach} calls.
     */
    public long steps() {
        return steps;
    }

    public int parallelism() {
        return parallelism;
    }

    /**
     * Splits {@code [from, to)} in halves down to {@code grain} indices.
     */
    private static final class Range extends RecursiveAction {

        private final int from;

        private final int to;

        private final int grain;

        private final IntConsumer body;

        private Range(int from, int to, int grain, IntConsumer body) {
            this.from = from;
            this.to = to;
            this.grain = grain;
            this.body = body;
        }

        @Override
        protected void compute() {
            if (to - from <= grain) {
                for (int i = from; i < to; ++i) {
                    body.accept(i);
                }
                return;
            }
            int mid = (from + to) >>> 1;
            invokeAll(new Range(from, mid, grain, body), new Range(mid, to, grain, body));
        }
    }
}
