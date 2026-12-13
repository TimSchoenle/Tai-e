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

/**
 * The counters of the cycle detection of {@link CycleCollapse} (option
 * {@code pfg-cycle-collapse-stats}): they only describe the work done. All of
 * them but the time repeat from run to run as far as the order of the solve
 * does.
 */
final class CycleCollapseStats {

    private static final long NANOS_PER_MS = 1_000_000;

    /** A round that looked at this many edges is counted as a large one. */
    private static final long LARGE_ROUND = 1 << 16;

    /** Rounds with a candidate. */
    private long rounds;

    private long offered;

    private long searches;

    /** Pointers and groups walked. */
    private long nodes;

    /** Edges and boundary pairs looked at, boundary builds included. */
    private long edges;

    /** The part of {@link #edges} of rounds that merged nothing. */
    private long futileEdges;

    /** Components made one group, joins of groups included. */
    private long merges;

    /** {@link #merges} when the last round ended. */
    private long mergesBefore;

    /** Candidates left out as too many waited. */
    private long leftOut;

    /** The out edges of the fan-outs that paid for rounds. */
    private long paidEdges;

    private long largeRounds;

    private long largestRound;

    private long boundariesBuilt;

    private long boundaryEdges;

    private long boundariesDropped;

    /** Pointers that were in no group before they joined one. */
    private long joined;

    private long nanos;

    void beginSearch() {
        ++searches;
    }

    /**
     * @param looked the edges of the members the build looked at
     */
    void buildBoundary(long looked) {
        ++boundariesBuilt;
        boundaryEdges += looked;
    }

    void dropBoundary() {
        ++boundariesDropped;
    }

    void merged() {
        ++merges;
    }

    void leaveOut() {
        ++leftOut;
    }

    void paid(long outEdges) {
        paidEdges += outEdges;
    }

    void endRound(long offers, long walked, long looked, long newMembers, long time) {
        ++rounds;
        offered += offers;
        nodes += walked;
        edges += looked;
        if (merges == mergesBefore) {
            futileEdges += looked;
        }
        mergesBefore = merges;
        if (looked >= LARGE_ROUND) {
            ++largeRounds;
        }
        largestRound = Math.max(largestRound, looked);
        joined += newMembers;
        nanos += time;
    }

    /**
     * @param waiting the candidates that wait for a round
     * @param debt    the work not yet paid for (the pace of the rounds)
     */
    String line(int groups, long members, int waiting, long debt) {
        return "rounds=" + rounds + " offered=" + offered + " searches=" + searches
                + " nodes=" + nodes + " edges=" + edges + " futile_edges=" + futileEdges
                + " large_rounds=" + largeRounds + " largest_round=" + largestRound
                + " boundaries_built=" + boundariesBuilt + " boundary_edges=" + boundaryEdges
                + " boundaries_dropped=" + boundariesDropped
                + " merges=" + merges + " joined=" + joined
                + " left_out=" + leftOut + " paid_edges=" + paidEdges
                + " groups=" + groups + " members=" + members
                + " waiting=" + waiting + " debt=" + debt
                + " time_ms=" + nanos / NANOS_PER_MS;
    }
}
