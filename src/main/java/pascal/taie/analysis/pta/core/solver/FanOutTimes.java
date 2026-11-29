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

import java.util.Arrays;

/**
 * The measurement behind the system property
 * {@value DefaultSolver#FAN_OUT_TIMES_PROPERTY}: the time of each fan-out
 * (the loop over the out edges of one propagated pointer) of at least a
 * minimum out-degree, counted by log2 of the nanoseconds and by out-degree
 * bucket. Per bucket it keeps the number of fan-outs, their total time and
 * their total targets (the out-degrees). It only counts; the solver calls
 * {@link #record} after the loop and changes nothing it measures.
 * <p>
 * Time bucket {@code b} holds the times in {@code [2^(b-1), 2^b)} ns, bucket
 * 0 the time 0. Out-degree buckets: below {@value #DEGREE_BOUND_1}, up to
 * {@value #DEGREE_BOUND_2}, up to {@value #DEGREE_BOUND_3}, and above.
 */
final class FanOutTimes {

    static final int TIME_BUCKETS = Long.SIZE;

    static final int DEGREE_BUCKETS = 4;

    static final int DEGREE_BOUND_1 = 64;

    static final int DEGREE_BOUND_2 = 256;

    static final int DEGREE_BOUND_3 = 1024;

    private static final String[] DEGREE_LABELS = {
            "<" + DEGREE_BOUND_1,
            DEGREE_BOUND_1 + ".." + (DEGREE_BOUND_2 - 1),
            DEGREE_BOUND_2 + ".." + (DEGREE_BOUND_3 - 1),
            ">=" + DEGREE_BOUND_3};

    private final long intervalNanos;

    private final long[] timeCounts = new long[TIME_BUCKETS];

    private final long[] timeNanos = new long[TIME_BUCKETS];

    private final long[] timeTargets = new long[TIME_BUCKETS];

    private final long[] degreeCounts = new long[DEGREE_BUCKETS];

    private final long[] degreeNanos = new long[DEGREE_BUCKETS];

    private final long[] degreeTargets = new long[DEGREE_BUCKETS];

    /**
     * Per out-degree bucket the big fan-outs and their time: one garbage
     * collection pause inside a small fan-out makes it big, so big fan-outs
     * of the low buckets show noise and those of the high buckets show work.
     */
    private final long[] degreeBigCounts = new long[DEGREE_BUCKETS];

    private final long[] degreeBigNanos = new long[DEGREE_BUCKETS];

    /**
     * A timed fan-out of at least this many nanoseconds is a big one: the
     * exact split behind the decision line (200 us).
     */
    static final long BIG_FANOUT_NANOS = 200_000;

    private long timedFanOuts;

    private long timedNanos;

    private long bigFanOuts;

    private long bigNanos;

    private long untimedFanOuts;

    private long untimedTargets;

    private long lastLineNanos;

    /**
     * @param intervalNanos the time between two lines of {@link #dueLine}
     */
    FanOutTimes(long intervalNanos) {
        this.intervalNanos = intervalNanos;
    }

    /**
     * Forgets everything counted and starts the interval of
     * {@link #dueLine} at {@code nowNanos}.
     */
    void reset(long nowNanos) {
        Arrays.fill(timeCounts, 0);
        Arrays.fill(timeNanos, 0);
        Arrays.fill(timeTargets, 0);
        Arrays.fill(degreeCounts, 0);
        Arrays.fill(degreeNanos, 0);
        Arrays.fill(degreeTargets, 0);
        Arrays.fill(degreeBigCounts, 0);
        Arrays.fill(degreeBigNanos, 0);
        timedFanOuts = 0;
        timedNanos = 0;
        bigFanOuts = 0;
        bigNanos = 0;
        untimedFanOuts = 0;
        untimedTargets = 0;
        lastLineNanos = nowNanos;
    }

    /**
     * Counts one fan-out of {@code outDegree} targets that is not timed
     * (below the minimum out-degree): no clock is read for it. The solver
     * calls it before the loop, so the fan-out is counted also when the loop
     * throws.
     */
    void recordUntimed(int outDegree) {
        untimedFanOuts++;
        untimedTargets += outDegree;
    }

    /**
     * Counts one fan-out of {@code outDegree} targets that took {@code
     * nanos}; a negative time counts as 0.
     */
    void record(int outDegree, long nanos) {
        long time = Math.max(nanos, 0);
        timedFanOuts++;
        timedNanos += time;
        int tb = timeBucketOf(time);
        timeCounts[tb]++;
        timeNanos[tb] += time;
        timeTargets[tb] += outDegree;
        int db = degreeBucketOf(outDegree);
        if (time >= BIG_FANOUT_NANOS) {
            bigFanOuts++;
            bigNanos += time;
            degreeBigCounts[db]++;
            degreeBigNanos[db] += time;
        }
        degreeCounts[db]++;
        degreeNanos[db] += time;
        degreeTargets[db] += outDegree;
    }

    /**
     * @return whether a fan-out of {@code outDegree} targets is measured
     * with the minimum {@code minDegree}: at the minimum and above
     */
    static boolean isMeasured(int outDegree, int minDegree) {
        return outDegree >= minDegree;
    }

    /**
     * @return 0 for 0, else one more than the index of the highest bit of
     * {@code nanos} (a non-negative time)
     */
    static int timeBucketOf(long nanos) {
        return Long.SIZE - Long.numberOfLeadingZeros(nanos);
    }

    /**
     * @return the out-degree bucket of {@code outDegree}
     */
    static int degreeBucketOf(int outDegree) {
        if (outDegree < DEGREE_BOUND_1) {
            return 0;
        }
        if (outDegree < DEGREE_BOUND_2) {
            return 1;
        }
        return outDegree < DEGREE_BOUND_3 ? 2 : 3;
    }

    long timeCount(int bucket) {
        return timeCounts[bucket];
    }

    long timeNanos(int bucket) {
        return timeNanos[bucket];
    }

    long timeTargets(int bucket) {
        return timeTargets[bucket];
    }

    long degreeCount(int bucket) {
        return degreeCounts[bucket];
    }

    long degreeNanos(int bucket) {
        return degreeNanos[bucket];
    }

    long degreeTargets(int bucket) {
        return degreeTargets[bucket];
    }

    /**
     * @return the table as one line when at least the interval has passed
     * since the last line (or {@link #reset}), and then starts the next
     * interval at {@code nowNanos}; else null
     */
    @Nullable String dueLine(long nowNanos) {
        if (nowNanos - lastLineNanos < intervalNanos) {
            return null;
        }
        lastLineNanos = nowNanos;
        return line();
    }

    /**
     * @return the {@link #decisionText}, then the table: per non-empty time
     * bucket {@code <2^b ns: fanouts, total us, targets}, then per non-empty
     * out-degree bucket the same; {@code none} for a part that counted
     * nothing
     */
    String line() {
        StringBuilder sb = new StringBuilder(decisionText());
        sb.append(" | by time: ");
        boolean any = false;
        for (int b = 0; b < TIME_BUCKETS; b++) {
            if (timeCounts[b] != 0) {
                sb.append(any ? "; " : "").append("<2^").append(b).append("ns: ");
                appendCell(sb, timeCounts[b], timeNanos[b], timeTargets[b]);
                any = true;
            }
        }
        sb.append(any ? "" : "none").append(" | by out-degree: ");
        any = false;
        for (int b = 0; b < DEGREE_BUCKETS; b++) {
            if (degreeCounts[b] != 0) {
                sb.append(any ? "; " : "").append(DEGREE_LABELS[b]).append(": ");
                appendCell(sb, degreeCounts[b], degreeNanos[b], degreeTargets[b]);
                sb.append(" big=").append(degreeBigCounts[b])
                        .append(" big_us=").append(degreeBigNanos[b] / 1000);
                any = true;
            }
        }
        return sb.append(any ? "" : "none").toString();
    }

    /**
     * @return the figures of the decision on one line: the total time of the
     * timed fan-outs, the count and time of the big ones (an exact split at
     * {@link #BIG_FANOUT_NANOS}, not a bucket), their share of the timed
     * time in tenths of a percent, and the fan-outs below the minimum
     * out-degree, which are counted but not timed
     */
    String decisionText() {
        String share = timedNanos == 0 ? "n/a"
                : (bigNanos * 1000 / timedNanos / 10) + "." + (bigNanos * 1000 / timedNanos % 10);
        return "decision: timed_fanouts=" + timedFanOuts
                + " timed_total_us=" + timedNanos / 1000
                + " big_fanouts(>=" + BIG_FANOUT_NANOS + "ns)=" + bigFanOuts
                + " big_total_us=" + bigNanos / 1000
                + " big_share_of_timed_pct=" + share
                + " untimed_fanouts=" + untimedFanOuts
                + " untimed_edges=" + untimedTargets;
    }

    long timedFanOuts() {
        return timedFanOuts;
    }

    long timedNanos() {
        return timedNanos;
    }

    long bigFanOuts() {
        return bigFanOuts;
    }

    long bigNanos() {
        return bigNanos;
    }

    long untimedFanOuts() {
        return untimedFanOuts;
    }

    long degreeBigCount(int bucket) {
        return degreeBigCounts[bucket];
    }

    long degreeBigNanos(int bucket) {
        return degreeBigNanos[bucket];
    }

    /**
     * @return the stamp the interval of {@link #dueLine} runs from: the
     * {@code nowNanos} of the last {@link #reset} or line (a test reads it)
     */
    long lastLineNanos() {
        return lastLineNanos;
    }

    long untimedTargets() {
        return untimedTargets;
    }

    private static void appendCell(StringBuilder sb, long count, long nanos, long targets) {
        sb.append("fanouts=").append(count)
                .append(" total_us=").append(nanos / 1000)
                .append(" targets=").append(targets);
    }
}
