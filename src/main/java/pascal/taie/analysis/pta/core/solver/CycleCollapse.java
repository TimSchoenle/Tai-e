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
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.type.Type;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.List;
import java.util.function.Predicate;

/**
 * The option {@code pfg-cycle-collapse}: pointers on a cycle of unfiltered
 * edges that hold one and the same shared points-to set are propagated as
 * one group.
 * <p>
 * <b>Unfiltered.</b> A transfer is unfiltered if it is {@link Identity} or a
 * {@link TypeFilter} of exactly that class whose guard type is the type
 * system's own {@code Object} type object (by identity: the type system
 * passes an array to {@code Object} only for that object). Every object of a
 * reference type passes such a filter, and the solver refuses objects of
 * other types while the option is on. An edge is unfiltered only if every
 * transfer it holds is unfiltered; any other transfer class (a plugin's own
 * {@link Transfer}) makes it filtered. A pointer with pointer filters never
 * joins a group, and a pointer filter on a grouped pointer is refused.
 * <p>
 * <b>Detection</b> is lazy (Hardekopf and Lin's LCD): when a fan-out passes
 * an unfiltered transfer to a target that already holds the identical shared
 * set as the source, the pair is a candidate. Between two polls, a candidate
 * whose ends still hold one set starts a Tarjan search from the target over
 * unfiltered edges, through pointers without filters that hold that very
 * set object (an identity compare cuts every other edge at once). Each
 * strongly connected component of two or more pointers becomes a group,
 * joining the groups of its members. A candidate is dropped when searches
 * visited both its ends while they held a set of more than half the size
 * of the set they hold now (the trigger limit, after Hardekopf and Lin: a
 * pair is searched again only after a set at one end doubled, so a region
 * is walked a logarithmic number of times as its set grows); a merge missed
 * that way only costs work, as any search left out only misses merges.
 * A search from the target marks the source as visited too: a cycle through
 * the pair needs a path from the target to the source, and the search
 * visited every pointer such a path could take at that set.
 * A candidate whose source never was offered an unfiltered transfer on an
 * edge into it (a bit per pointer, set by the solver's one way to add
 * edges) is dropped without a search: a cycle through the pair would end
 * with an edge into the source whose transfers are all unfiltered, and
 * there is none; dropping it only leaves out a search that could find
 * cycles not through the pair, a merge missed that way only costs work.
 * (The case it aims at: a pointer fed only through a cast from a group
 * whose set it equals would trigger a futile walk at every growth.)
 * <p>
 * The searches of one round of {@link #detect} share their numbering: a
 * pointer an earlier search of the round walked is a dead end for the later
 * ones, the root included, so a region is walked once per round, not once
 * per candidate. Exactness of the pruning (the round finds the same groups
 * as searches that walk again): within a round no edge is added and no set
 * changes. An earlier search walked every pointer reachable from such a
 * pointer {@code w} over the search's edges, and merged every component
 * among them. A cycle through {@code w} and a pointer {@code x} on the
 * stack of a later search needs a path from {@code w} to {@code x}, so
 * {@code x} was walked by the earlier search and would be a dead end, not
 * on the stack: no such cycle exists. A dead end is off the stack, so
 * Tarjan's algorithm does not lower a low link through it, and the later
 * search runs on a subgraph whose components are components of the graph.
 * <p>
 * A search walks a group as one node, its representative (Tarjan's
 * algorithm on the graph with each group condensed), through the group's
 * boundary: the out edges of its members to pointers outside it, cached
 * per group and built again (or extended, see kept boundaries below) after a
 * merge or after an edge or a transfer
 * was added to a member ({@link #outEdgesChanged}, called by the solver's
 * one way to add them), so a walk costs the boundary, not every member's
 * edges. Exactness: every member of a group holds the group's set at
 * every poll boundary, and the members have equal least-fixpoint sets
 * (L2 below: the cycle that formed the group stays, edges are never
 * removed and pfg-transfer-union passes the union of an edge's
 * transfers), so a cycle through the condensed node is a cycle of pointers
 * with equal sets, the members included; a component of the condensed
 * graph unfolds to a strongly connected set of the graph with the groups
 * as nodes. The walk tests each boundary edge again (unfiltered, target
 * without filters and holding the set) as an edge of the pointer, and
 * the cache only leaves out edges that were inside the group, filtered or
 * to a filtered target when it was built; a member edge added later makes
 * the cache built again or extended, a target only gains filters and a group only
 * gains members, so a left-out edge stays one that the search would not
 * take, or one into the group. A merge appends the joined boundaries to
 * the kept one; a pair whose target joined the group since leads the walk
 * back to the group's own node, which does not lower its low link, until
 * a compaction drops it.
 * Equal sets that took their objects in other orders are other set objects
 * and never join a group.
 * <p>
 * <b>Group.</b> Members keep their own edges and their own set field. The
 * representative (the member of the smallest pointer index) takes the polled
 * delta of any member; each member then takes the representative's new set
 * immediately before its own fan-out of the same difference (skipping the
 * unfiltered transfers to members of its own group, which hold that set
 * already) and its own rules and plugin callback. So at most one pointer is
 * ahead of what it has processed at any moment, as without the option.
 * <p>
 * <b>Entries.</b> The solver adds the work for a grouped pointer to the
 * work list entry of its group's representative ({@link #entryOf}), so the
 * deltas that reach several members before a poll merge in one entry and
 * the group runs once for them, not once per member. This changes which
 * entries merge and the order of the work, not what a member takes: a
 * polled entry of a grouped pointer is handled by the group propagation
 * above, which reads only the polled pointer's group and the delta; the
 * representative is a member of its group and of every group that group
 * joins later, so the entry reaches the same group as the member's would;
 * every member then takes the representative's new set and passes the same
 * difference through its own out edges, rules and plugin callback, as
 * before. A grouped pointer has no pointer filters, so no filter of the
 * member is left out. Work added for a pointer before it joins a group
 * stays in its own entry and reaches the group when polled. The work list
 * keys an entry by the pointer's index only (it reads no set), and the
 * entry of a repeated add (a set added again with no poll since) is found
 * under the same pointer, as groups change only between polls.
 * <p>
 * <b>Exactness</b> (at the fixed point only; with a time limit the partial
 * result may differ). L1: an unfiltered transfer passes its whole input. L2:
 * an unfiltered edge s to t gives pt(t) contains pt(s) in every fixed point,
 * since pfg-transfer-union keeps every offered transfer; so the members of a
 * strongly connected set of such edges have equal least-fixpoint sets, and
 * a group never adds an object a member would not get. L3/L4: at every poll
 * boundary every member holds the identical set and has passed every object
 * of it through its out edges, rules and plugin callback; entries of a
 * member are routed to its group, so none is lost. The solve is then a
 * chaotic iteration of the same monotone rules, in another order.
 * <p>
 * L5, phase induction: the solve runs in phases, each ending when the work
 * list is empty, then {@code onPhaseFinish}. Within a phase every rule of the
 * solver and of the accepted plugins is monotone and set-based, so the
 * phase ends at the least fixed point of the constraints known at its start
 * and those its rules add, whatever the order of the work. By induction over
 * the phases, every phase ends with the same points-to sets of the non-mock
 * pointers and the same call edges with and without the option, so the
 * phase-end readers of these facts (such as VarHandlePlugin's opened members
 * or HeldTargets' release) see equal facts and add equal facts. Nothing more
 * is claimed. The exception is {@code call-hubs}: a hub is keyed by the
 * callee set of a call site at its join, which depends on the order, so the
 * PFG edges and the sets of the hubs' mock relay pointers may differ; a
 * phase-end reader must not read them, and the export holds neither. The two
 * order-dependent options of the solver core are refused: the first-wins
 * transfer dedup (pfg-transfer-union off) and the first N classes of
 * {@code reflection-members-lazy}. Member sets take the representative's
 * iteration order; no reader may depend on set order (the export sorts).
 * {@link Pointer#removeEdgesIf} is forbidden with the option on: an edge
 * removed inside a group would leave members that need not hold one set
 * (its one caller in the fork, taint analysis, is refused with the option).
 * <p>
 * The tables are flat: the group of a pointer is one read of an int array
 * by pointer index; no map is read on the propagation path.
 * <p>
 * <b>Kept boundaries</b> ({@link Settings#keepBoundaries}): an edge added to a
 * member is appended to the cached boundary of its group instead of dropping
 * the boundary, which costs a walk over every edge of every member at the
 * next search that visits the group. The kept boundary has every pair a fresh
 * build would have ({@link #keepsBoundary}), so the searches find the same
 * components: the order of the pairs and a pair held twice change the order
 * of a walk, not the strongly connected components of the graph walked.
 * <p>
 * <b>Pace</b> ({@link Settings#freeSteps}): a round that walked many edges is paid
 * for by later propagation before the next round runs. Every edge a round
 * looks at adds {@link #PACE_FACTOR} to a debt, every poll and every out edge
 * of a fan-out takes one off it ({@link #fannedOut}), and no round runs while
 * the debt is above {@link Settings#freeSteps}. The candidates of the polls
 * between wait and are searched in one round, which walks a region once for
 * all of them; at most {@link #MAX_WAITING} wait, a later one is left out.
 * So the detection looks at no more than about a quarter as many edges as the
 * fan-outs pass, but for that allowance and the last round. All of it counts work, never time, so a run repeats. A merge
 * found later, or not at all because the ends of its candidate hold other
 * sets by then, only costs work, as any search left out: exactness (above)
 * asks nothing of the moment at which a group forms.
 */
final class CycleCollapse {

    private static final int[] NO_INTS = new int[0];

    /**
     * The trigger limit: a candidate starts a search only if a set at
     * either end grew by this factor since a search last visited that end
     * (sizes counted plus one).
     */
    private static final int TRIGGER_GROWTH = 2;

    /**
     * With {@link Settings#freeSteps}: the fan-out edges that pay for one edge a
     * round looked at.
     */
    static final int PACE_FACTOR = 4;

    /**
     * With {@link Settings#freeSteps}: the most candidates that wait for a
     * round; leaving one out only misses a merge.
     */
    static final int MAX_WAITING = 1 << 20;

    private static final Comparator<Pointer> BY_INDEX = Comparator.comparingInt(Pointer::getIndex);

    /**
     * The options of the detection; none changes the fixed point.
     *
     * @param keepBoundaries whether an edge added to a member extends the
     *                       cached boundary of its group
     * @param freeSteps      the largest debt at which a round still runs: an
     *                       allowance for all rounds together, used up by
     *                       small rounds too; 0 if no round waits
     * @param counted        whether {@link #stats} counts the detection
     */
    record Settings(boolean keepBoundaries, int freeSteps, boolean counted) {

        static final Settings NONE = new Settings(false, 0, false);

        boolean paced() {
            return freeSteps > 0;
        }
    }

    /**
     * A group of two or more pointers: its id (its slot in {@link #groups})
     * and its members by ascending pointer index, in an array with spare
     * room that a join fills in place (no copy of the members per join).
     * Changed only by {@link #merge}, between two polls.
     */
    static final class Group {

        private final int id;

        private Pointer[] members;

        private int size;

        /**
         * @param sorted two or more pointers by ascending index
         */
        private Group(int id, Pointer[] sorted) {
            this.id = id;
            this.members = sorted;
            this.size = sorted.length;
            checkAscending(sorted, sorted.length);
        }

        int id() {
            return id;
        }

        /**
         * @return the member of the smallest pointer index
         */
        Pointer rep() {
            return members[0];
        }

        int size() {
            return size;
        }

        /**
         * @return the member at the position, by ascending pointer index
         */
        Pointer member(int i) {
            return members[i];
        }

        /**
         * Inserts pointers sorted by index, keeping the members by index:
         * from the end, each newcomer's place is found by a binary search
         * and the members after it move by one block copy.
         *
         * @throws IllegalStateException if a pointer index occurs twice
         */
        private void insertSorted(Pointer[] newcomers) {
            checkAscending(newcomers, newcomers.length);
            int total = size + newcomers.length;
            if (total > members.length) {
                members = Arrays.copyOf(members, Math.max(total, members.length * 2));
            }
            int end = size;
            int free = total;
            for (int j = newcomers.length - 1; j >= 0; --j) {
                Pointer next = newcomers[j];
                int at = firstAbove(next.getIndex(), end);
                if (at > 0 && members[at - 1].getIndex() == next.getIndex()) {
                    throw new IllegalStateException("pointer twice in a group: " + next);
                }
                int move = end - at;
                System.arraycopy(members, at, members, free - move, move);
                free -= move + 1;
                members[free] = next;
                end = at;
            }
            size = total;
        }

        /**
         * @return the first position in {@code [0, end)} of a member whose
         * index is above {@code index}, or {@code end}
         */
        private int firstAbove(int index, int end) {
            int low = 0;
            int high = end;
            while (low < high) {
                int mid = (low + high) >>> 1;
                if (members[mid].getIndex() > index) {
                    high = mid;
                } else {
                    low = mid + 1;
                }
            }
            return low;
        }

        private static void checkAscending(Pointer[] pointers, int length) {
            for (int i = 1; i < length; ++i) {
                if (pointers[i - 1].getIndex() >= pointers[i].getIndex()) {
                    throw new IllegalStateException("pointer twice in a group: " + pointers[i]);
                }
            }
        }

        /**
         * @return a copy of the members, by ascending pointer index
         */
        private Pointer[] copyOfMembers() {
            return Arrays.copyOf(members, size);
        }
    }

    /**
     * The out edges of a group's members that may leave the group, as the
     * pairs of a member and the position of the edge in its out edges, with
     * the edge's target (the out edges of a pointer only grow at their end
     * and the edge at a position keeps its target, so the target stays that
     * of the position). A merge appends the pairs of the joined pointers, so
     * pairs whose target joined the group since stay until {@link #compact}
     * drops them (a walk sees them as edges of the group's node to itself).
     */
    private static final class Boundary {

        private Pointer[] members = new Pointer[16];

        private int[] entries = new int[16];

        private Pointer[] targets = new Pointer[16];

        private int size;

        /** The size after the last {@link #compact}. */
        private int compacted;

        int size() {
            return size;
        }

        Pointer member(int i) {
            return members[i];
        }

        int entry(int i) {
            return entries[i];
        }

        Pointer target(int i) {
            return targets[i];
        }

        void add(Pointer member, int entry, Pointer target) {
            if (size == entries.length) {
                members = Arrays.copyOf(members, size * 2);
                entries = Arrays.copyOf(entries, size * 2);
                targets = Arrays.copyOf(targets, size * 2);
            }
            members[size] = member;
            entries[size] = entry;
            targets[size] = target;
            ++size;
        }

        /**
         * @return whether the pairs at least doubled since the last
         * {@link #compact}, so that compacting now costs O(1) per pair
         * added (amortized)
         */
        boolean worthCompacting() {
            return size > 2 * compacted + 16;
        }

        /**
         * Keeps the pairs whose target is outside the group {@code id}.
         */
        void compact(CycleCollapse tables, int id) {
            int kept = 0;
            for (int i = 0; i < size; ++i) {
                if (tables.groupOf(targets[i]) != id) {
                    members[kept] = members[i];
                    entries[kept] = entries[i];
                    targets[kept] = targets[i];
                    ++kept;
                }
            }
            Arrays.fill(members, kept, size, null);
            Arrays.fill(targets, kept, size, null);
            size = kept;
            compacted = kept;
        }
    }

    private final Type objectType;

    private final Settings settings;

    /** The counters, null unless {@link Settings#counted}. */
    private final @Nullable CycleCollapseStats stats;

    /** The edges and boundary pairs the running round looked at. */
    private long steps;

    /** With {@link Settings#freeSteps}: the work not yet paid for, at least 0. */
    private long debt;

    /**
     * The group id by pointer index, 0 for none; as long as the largest
     * index of a grouped pointer needs.
     */
    private int[] groupOf = NO_INTS;

    /**
     * The groups by id (slot 0 unused); a group joined into another is null.
     */
    private @Nullable Group[] groups = new Group[16];

    /**
     * By group id: the group's boundary, built when a search first visits
     * the group, null until then and again after a merge or a change of a
     * member's out edges that did not extend it ({@link #outEdgesChanged}).
     */
    private @Nullable Boundary[] boundaries = new Boundary[16];

    private int nextGroup = 1;

    private int liveGroups;

    private long liveMembers;

    /**
     * By pointer index: the size plus one of the set the pointer held when a
     * search last visited it, 0 if none did.
     */
    private int[] searchedSize = NO_INTS;

    /**
     * By pointer index, a bit set: whether an unfiltered transfer was ever
     * offered on an edge into the pointer ({@link #transferOffered}).
     */
    private long[] unfilteredIn = new long[0];

    private Pointer[] candidateSources = new Pointer[16];

    private Pointer[] candidateTargets = new Pointer[16];

    private int candidates;

    /** Whether {@link #release} dropped the tables. */
    private boolean released;

    // the scratch of the searches of one round of detect, reused

    /** Pointer index to the search number, for the whole round. */
    private final IndexNumbers numbers = new IndexNumbers();

    /** The search numbers given in this round, the next to give. */
    private int numbered;

    private Pointer[] nodes = new Pointer[64];

    private int[] low = new int[64];

    private boolean[] onStack = new boolean[64];

    private int[] sccStack = new int[64];

    private int sccTop;

    private int[] frameNode = new int[64];

    /** By frame: the position of the next out edge to look at. */
    private int[] framePosition = new int[64];

    /**
     * By frame: the out degree of the frame's pointer, or the length of the
     * boundary of the frame's group.
     */
    private int[] frameEnd = new int[64];

    /** By frame: the boundary walked for a group, null for a pointer. */
    private @Nullable Boundary[] frameBoundary = new Boundary[64];

    /** {@link #isUnfiltered} as a test, made once. */
    private final Predicate<Transfer> unfilteredTest = this::isUnfiltered;

    CycleCollapse(Type objectType) {
        this(objectType, Settings.NONE);
    }

    CycleCollapse(Type objectType, Settings settings) {
        this.objectType = objectType;
        this.settings = settings;
        this.stats = settings.counted() ? new CycleCollapseStats() : null;
    }

    /**
     * @return the counters so far as one line, null if they are off
     */
    @Nullable String statsLine() {
        return stats == null ? null : stats.line(liveGroups, liveMembers, candidates, debt);
    }

    /**
     * Notes that {@code pointer} passed a difference through its out edges
     * (a hook of every fan-out): pays for earlier rounds.
     */
    void fannedOut(Pointer pointer) {
        if (debt != 0) {
            int work = pointer.getOutDegree();
            pay(work);
            if (stats != null) {
                stats.paid(work);
            }
        }
    }

    private void pay(long work) {
        debt = Math.max(0, debt - work);
    }

    /**
     * @return whether the transfer passes every object of a reference type
     * and may be skipped between members of one group
     */
    boolean isUnfiltered(Transfer transfer) {
        return transfer == Identity.INSTANCE
                || (transfer.getClass() == TypeFilter.class
                && ((TypeFilter) transfer).guardType() == objectType);
    }

    /**
     * @return the id of the group of the pointer, 0 if it has none
     */
    int groupOf(Pointer pointer) {
        int i = pointer.getIndex();
        int[] table = groupOf;
        return i < table.length ? table[i] : 0;
    }

    /**
     * @return the group of a non-zero id that {@link #groupOf} gave
     */
    Group group(int id) {
        Group group = groups[id];
        if (group == null) {
            throw new IllegalStateException("group " + id + " was joined into another");
        }
        return group;
    }

    /**
     * Notes a candidate pair (hook in the fan-out): an unfiltered transfer
     * from {@code source} to {@code target}, which holds the identical set.
     */
    void offer(Pointer source, Pointer target) {
        if (released) {
            throw new IllegalStateException("pfg-cycle-collapse: a candidate after the release"
                    + " of the tables: " + source + " -> " + target);
        }
        if (candidates >= MAX_WAITING && settings.paced()) {
            if (stats != null) {
                stats.leaveOut();
            }
            return;
        }
        if (candidates == candidateSources.length) {
            candidateSources = Arrays.copyOf(candidateSources, candidates * 2);
            candidateTargets = Arrays.copyOf(candidateTargets, candidates * 2);
        }
        candidateSources[candidates] = source;
        candidateTargets[candidates] = target;
        ++candidates;
    }

    /**
     * Searches from the candidates and merges the cycles found. Runs only
     * between two polls, where no transfer is half done and every pointer
     * has processed its whole set.
     */
    void detect() {
        if (debt != 0) {
            // only with the pace on: the poll itself pays, too
            pay(1);
            if (debt > settings.freeSteps()) {
                return;
            }
        }
        int n = candidates;
        if (n == 0) {
            return;
        }
        CycleCollapseStats counters = stats;
        long start = counters != null ? System.nanoTime() : 0;
        long membersBefore = liveMembers;
        steps = 0;
        candidates = 0;
        numbers.clear();
        numbered = 0;
        for (int i = 0; i < n; ++i) {
            Pointer source = candidateSources[i];
            Pointer target = candidateTargets[i];
            candidateSources[i] = null;
            candidateTargets[i] = null;
            PointsToSet set = target.getPointsToSet();
            if (set == null || set != source.getPointsToSet() || set.isEmpty()) {
                continue;
            }
            int group = groupOf(source);
            if (group != 0 && group == groupOf(target)) {
                continue;
            }
            if (!target.getFilters().isEmpty() || !source.getFilters().isEmpty()) {
                continue;
            }
            if (!mayHaveUnfilteredIn(source)) {
                // a cycle through the pair ends with an unfiltered edge
                // into the source, and it has none (see the class comment)
                continue;
            }
            int key = set.size() + 1;
            Pointer from = node(source);
            Pointer root = node(target);
            if (searchedRecently(root, key) && searchedRecently(from, key)) {
                continue;
            }
            if (numbers.get(root.getIndex()) < 0) {
                // else a search of this round walked the target: a dead end
                if (counters != null) {
                    counters.beginSearch();
                }
                search(root, set, key);
            }
            markSearched(from, key);
        }
        if (counters != null) {
            counters.endRound(n, numbered, steps, liveMembers - membersBefore,
                    System.nanoTime() - start);
        }
        if (settings.paced()) {
            debt += PACE_FACTOR * steps;
        }
        for (int i = 0; i < numbered; ++i) {
            nodes[i] = null;
        }
    }

    /**
     * @return the pointer whose work list entry takes the work added for
     * {@code pointer}: the representative of its group, or the pointer
     * itself if it has none (see the class comment)
     */
    Pointer entryOf(Pointer pointer) {
        return node(pointer);
    }

    /**
     * @return the search node of the pointer: the representative of its
     * group, or the pointer itself if it has none
     */
    private Pointer node(Pointer pointer) {
        int id = groupOf(pointer);
        return id == 0 ? pointer : group(id).rep();
    }

    /**
     * Notes that the out edges of {@code source} may have changed (an edge
     * or a transfer added): the boundary of its group, if any, is built
     * again when a search next visits the group, or extended by the change
     * ({@link Settings#keepBoundaries}). A hook of every call that adds an
     * edge or a transfer to the pointer flow graph.
     *
     * @param added    the edge that holds the transfer now, as the pointer
     *                 flow graph gave it
     * @param transfer the transfer added
     */
    void outEdgesChanged(Pointer source, PointerFlowEdge added, Transfer transfer) {
        int id = groupOf(source);
        if (id == 0) {
            return;
        }
        Boundary boundary = boundaries[id];
        if (boundary == null) {
            return;
        }
        if (!settings.keepBoundaries() || !keepsBoundary(boundary, id, source, added, transfer)) {
            boundaries[id] = null;
            if (stats != null) {
                stats.dropBoundary();
            }
        }
    }

    /**
     * Extends the cached boundary of group {@code id} by an edge or a
     * transfer just added to the member {@code source}. An entry of the out
     * edges is appended at their end, so a new one is the last entry and
     * gets a pair if a fresh build would give it one. A transfer added to an
     * entry that was there leaves its pair valid, as a walk tests the edge of
     * a pair again; it makes an edge without a pair unfiltered only if the
     * transfer is unfiltered itself ({@link Identity} in the place of a
     * filter). A last entry with the target of {@code added} that holds
     * another edge object may have changed places with the entry of the new
     * edge.
     *
     * @return false if the boundary may miss a pair now
     */
    private boolean keepsBoundary(Boundary boundary, int id, Pointer source,
                                  PointerFlowEdge added, Transfer transfer) {
        int last = source.getOutDegree() - 1;
        PointerFlowEdge edge = source.outEdgeObjectAt(last);
        Pointer target = edge != null ? edge.target() : source.outTargetAt(last);
        if (target != added.target()) {
            return !isUnfiltered(transfer);
        }
        if (edge != null && edge != added) {
            return false;
        }
        addIfLeaving(boundary, source, last, id);
        return true;
    }

    /**
     * Notes a transfer offered to the pointer flow graph on an edge into
     * {@code target} (a hook of the same calls as {@link #outEdgesChanged}):
     * if it is unfiltered, the target may have an unfiltered in edge.
     */
    void transferOffered(Pointer target, Transfer transfer) {
        if (isUnfiltered(transfer)) {
            int i = target.getIndex();
            int word = i >>> 6;
            if (word >= unfilteredIn.length) {
                unfilteredIn = Arrays.copyOf(unfilteredIn, grownLength(unfilteredIn.length, word));
            }
            unfilteredIn[word] |= 1L << i;
        }
    }

    /**
     * @return false only if no unfiltered transfer was ever offered on an
     * edge into the pointer, so that no edge into it is unfiltered
     */
    private boolean mayHaveUnfilteredIn(Pointer pointer) {
        int i = pointer.getIndex();
        int word = i >>> 6;
        return word < unfilteredIn.length && (unfilteredIn[word] & (1L << i)) != 0;
    }

    /**
     * @return whether a search visited the pointer while it held a set of
     * more than 1 / {@link #TRIGGER_GROWTH} of the size {@code key} names
     * (the trigger limit, see the class comment)
     */
    private boolean searchedRecently(Pointer pointer, int key) {
        int searched = searchedSizeOf(pointer);
        return searched != 0 && key < (long) TRIGGER_GROWTH * searched;
    }

    private int searchedSizeOf(Pointer pointer) {
        int i = pointer.getIndex();
        return i < searchedSize.length ? searchedSize[i] : 0;
    }

    private void markSearched(Pointer pointer, int key) {
        int i = pointer.getIndex();
        if (i >= searchedSize.length) {
            searchedSize = Arrays.copyOf(searchedSize, grownLength(searchedSize.length, i));
        }
        searchedSize[i] = key;
    }

    private static int grownLength(int length, int index) {
        long grown = Math.max(64L, (long) length * 2);
        while (grown <= index) {
            grown *= 2;
        }
        return (int) Math.min(grown, Integer.MAX_VALUE - 8);
    }

    /**
     * Tarjan's algorithm, iterative, from {@code root} over unfiltered edges
     * between filter-free pointers that hold {@code set}; merges every
     * component of two or more pointers.
     */
    private void search(Pointer root, PointsToSet set, int key) {
        int count = numbered;
        int depth = 0;
        sccTop = 0;
        count = push(root, key, count, depth++);
        while (depth > 0) {
            int frame = depth - 1;
            int v = frameNode[frame];
            Pointer target = nextSuccessor(frame, nodes[v], set);
            if (target != null) {
                Pointer next = node(target);
                int number = numbers.get(next.getIndex());
                if (number < 0) {
                    count = push(next, key, count, depth++);
                } else if (onStack[number] && number < low[v]) {
                    // a pointer of an earlier search of this round is off
                    // the stack: a dead end (see the class comment)
                    low[v] = number;
                }
            } else {
                frameBoundary[frame] = null;
                --depth;
                if (low[v] == v) {
                    int size = 0;
                    int top = sccTop;
                    while (true) {
                        int w = sccStack[--top];
                        onStack[w] = false;
                        ++size;
                        if (w == v) {
                            break;
                        }
                    }
                    if (size >= 2) {
                        merge(top, sccTop);
                    }
                    sccTop = top;
                }
                if (depth > 0) {
                    int parent = frameNode[depth - 1];
                    if (low[v] < low[parent]) {
                        low[parent] = low[v];
                    }
                }
            }
        }
        numbered = count;
    }

    private int push(Pointer pointer, int key, int number, int frame) {
        if (number == nodes.length) {
            int length = number * 2;
            nodes = Arrays.copyOf(nodes, length);
            low = Arrays.copyOf(low, length);
            onStack = Arrays.copyOf(onStack, length);
            sccStack = Arrays.copyOf(sccStack, length);
        }
        if (frame == frameNode.length) {
            int length = frame * 2;
            frameNode = Arrays.copyOf(frameNode, length);
            framePosition = Arrays.copyOf(framePosition, length);
            frameEnd = Arrays.copyOf(frameEnd, length);
            frameBoundary = Arrays.copyOf(frameBoundary, length);
        }
        markSearched(pointer, key);
        nodes[number] = pointer;
        low[number] = number;
        onStack[number] = true;
        numbers.put(pointer.getIndex(), number);
        sccStack[sccTop++] = number;
        frameNode[frame] = number;
        framePosition[frame] = 0;
        int id = groupOf(pointer);
        if (id == 0) {
            frameBoundary[frame] = null;
            frameEnd[frame] = pointer.getOutDegree();
        } else {
            Boundary boundary = boundaryOf(id);
            frameBoundary[frame] = boundary;
            frameEnd[frame] = boundary.size();
        }
        // the search looks at every edge of a frame once
        steps += frameEnd[frame];
        return number + 1;
    }

    /**
     * Walks the out edges of the frame's pointer, or the boundary of the
     * frame's group, from the frame's position on, by position (no edge
     * views, no allocation; a search adds no edge, so the positions hold),
     * and stops at the next target of an unfiltered edge that has no
     * pointer filters and holds {@code held}.
     *
     * @return that target, or null when the edges are done
     */
    private @Nullable Pointer nextSuccessor(int frame, Pointer pointer, PointsToSet held) {
        int end = frameEnd[frame];
        Boundary boundary = frameBoundary[frame];
        for (int at = framePosition[frame]; at < end; ++at) {
            // a boundary pair whose target does not hold the set is passed
            // without reading the member's edge (the full test needs it)
            Pointer target = boundary == null
                    ? successorAt(pointer, at, held)
                    : boundary.target(at).getPointsToSet() != held
                    ? null
                    : successorAt(boundary.member(at), boundary.entry(at), held);
            if (target != null) {
                framePosition[frame] = at + 1;
                return target;
            }
        }
        framePosition[frame] = end;
        return null;
    }

    /**
     * @return the target of the out edge at the position of the pointer's
     * out edges if the edge is unfiltered and the target has no pointer
     * filters and holds {@code held}, else null
     */
    private @Nullable Pointer successorAt(Pointer pointer, int entry, PointsToSet held) {
        PointerFlowEdge edge = pointer.outEdgeObjectAt(entry);
        Pointer target = edge != null ? edge.target() : pointer.outTargetAt(entry);
        return target != pointer && target.getPointsToSet() == held
                && target.getFilters().isEmpty() && isUnfilteredAt(pointer, edge, entry)
                ? target : null;
    }

    /**
     * @param edge the edge object at the position, null if it has none
     * @return whether the out edge at the position holds a transfer and
     * every transfer it holds is unfiltered
     */
    private boolean isUnfilteredAt(Pointer pointer, @Nullable PointerFlowEdge edge, int entry) {
        return edge != null
                ? edge.allTransfersMatch(unfilteredTest)
                : isUnfiltered(pointer.outTransferAt(entry));
    }

    /**
     * @return the boundary of the group: every out edge of a member whose
     * target is outside the group and has no pointer filters and whose
     * transfers are all unfiltered, now; built if it is not cached
     */
    private Boundary boundaryOf(int id) {
        Boundary cached = boundaries[id];
        if (cached != null) {
            return cached;
        }
        Boundary built = new Boundary();
        Group group = group(id);
        long before = steps;
        for (int i = 0; i < group.size(); ++i) {
            addLeavingEdges(built, group.member(i), id);
        }
        boundaries[id] = built;
        if (stats != null) {
            stats.buildBoundary(steps - before);
        }
        return built;
    }

    /**
     * Adds the out edges of the pointer that would be in the boundary of
     * group {@code id}: to a target outside it without pointer filters,
     * with only unfiltered transfers.
     */
    private void addLeavingEdges(Boundary boundary, Pointer pointer, int id) {
        int degree = pointer.getOutDegree();
        steps += degree;
        for (int entry = 0; entry < degree; ++entry) {
            addIfLeaving(boundary, pointer, entry, id);
        }
    }

    /**
     * Adds the out edge at the position if it is one of
     * {@link #addLeavingEdges}.
     */
    private void addIfLeaving(Boundary boundary, Pointer pointer, int entry, int id) {
        PointerFlowEdge edge = pointer.outEdgeObjectAt(entry);
        Pointer target = edge != null ? edge.target() : pointer.outTargetAt(entry);
        if (groupOf(target) != id && target.getFilters().isEmpty()
                && isUnfilteredAt(pointer, edge, entry)) {
            boundary.add(pointer, entry, target);
        }
    }

    /**
     * Makes one group of the component {@code sccStack[from, to)} and of the
     * groups its members belong to (whose members all hold the same set).
     * The largest of those groups keeps its id and takes the others' members
     * and the ungrouped pointers into its own array, in place
     * ({@link Group#insertSorted}), so a join costs the sort of the
     * newcomers and a block move of the members, and only the newcomers'
     * entries of {@link #groupOf} are written. The result is the same set of
     * members by ascending index, the representative the smallest index, as
     * a fresh group of the union would have.
     */
    private void merge(int from, int to) {
        if (stats != null) {
            stats.merged();
        }
        int keep = 0;
        int keepSize = 0;
        for (int i = from; i < to; ++i) {
            int id = groupOf(nodes[sccStack[i]]);
            if (id != 0 && group(id).size() > keepSize) {
                keep = id;
                keepSize = group(id).size();
            }
        }
        List<Pointer> incoming = new ArrayList<>();
        List<Pointer> scan = new ArrayList<>();
        List<Boundary> parts = new ArrayList<>();
        for (int i = from; i < to; ++i) {
            Pointer pointer = nodes[sccStack[i]];
            int id = groupOf(pointer);
            if (id == 0) {
                incoming.add(pointer);
                scan.add(pointer);
            } else if (id != keep && groups[id] != null) {
                Group joined = groups[id];
                List<Pointer> members = Arrays.asList(joined.copyOfMembers());
                incoming.addAll(members);
                groups[id] = null;
                Boundary part = boundaries[id];
                if (part != null) {
                    parts.add(part);
                } else {
                    scan.addAll(members);
                }
                boundaries[id] = null;
                --liveGroups;
                liveMembers -= joined.size();
            }
        }
        Pointer[] newcomers = incoming.toArray(new Pointer[0]);
        Arrays.sort(newcomers, BY_INDEX);
        int id = keep;
        if (id == 0) {
            id = nextGroup++;
            if (id == groups.length) {
                groups = Arrays.copyOf(groups, id * 2);
                boundaries = Arrays.copyOf(boundaries, id * 2);
            }
            ++liveGroups;
            groups[id] = new Group(id, newcomers);
        } else {
            group(keep).insertSorted(newcomers);
        }
        Boundary keptBoundary = keep != 0 ? boundaries[keep] : null;
        liveMembers += newcomers.length;
        int last = newcomers[newcomers.length - 1].getIndex();
        if (last >= groupOf.length) {
            groupOf = Arrays.copyOf(groupOf, grownLength(groupOf.length, last));
        }
        for (Pointer member : newcomers) {
            groupOf[member.getIndex()] = id;
        }
        if (keep != 0 && keptBoundary == null) {
            // built when a search next visits the group
            boundaries[id] = null;
        } else {
            // the joined boundaries are valid (no member edge changed since
            // they were built or last extended), so their pairs and the leaving edges of the
            // members without one make the boundary a fresh build would
            // give, but for pairs now inside the group (dropped by compact)
            Boundary joined = keptBoundary != null ? keptBoundary : new Boundary();
            for (Boundary part : parts) {
                for (int i = 0; i < part.size(); ++i) {
                    joined.add(part.member(i), part.entry(i), part.target(i));
                }
            }
            for (Pointer pointer : scan) {
                addLeavingEdges(joined, pointer, id);
            }
            if (joined.worthCompacting()) {
                joined.compact(this, id);
            }
            boundaries[id] = joined;
        }
    }

    /**
     * Drops the tables after the fixed point. Afterwards every pointer is
     * ungrouped ({@link #groupOf} gives 0), {@link #detect} has nothing to
     * do and {@link #offer} throws an {@link IllegalStateException}.
     */
    void release() {
        released = true;
        groupOf = NO_INTS;
        groups = new Group[1];
        boundaries = new Boundary[1];
        searchedSize = NO_INTS;
        unfilteredIn = new long[0];
        candidateSources = new Pointer[0];
        candidateTargets = new Pointer[0];
        candidates = 0;
        debt = 0;
        numbers.release();
        numbered = 0;
        nodes = new Pointer[0];
        low = NO_INTS;
        onStack = new boolean[0];
        sccStack = NO_INTS;
        frameNode = NO_INTS;
        frameEnd = NO_INTS;
        frameBoundary = new Boundary[0];
        framePosition = NO_INTS;
    }

    /**
     * @return the number of groups now (logged once after the solve, and for tests)
     */
    int groupCount() {
        return liveGroups;
    }

    /**
     * @return the number of grouped pointers now (logged once after the solve, and for tests)
     */
    long memberCount() {
        return liveMembers;
    }

    Settings settingsForTesting() {
        return settings;
    }

    /**
     * @return the members of every group now, for tests
     */
    List<List<Pointer>> groupsForTesting() {
        List<List<Pointer>> all = new ArrayList<>();
        for (Group group : groups) {
            if (group != null) {
                all.add(List.of(group.copyOfMembers()));
            }
        }
        return all;
    }

    /**
     * An int to int map by open addressing, cleared in constant time by an
     * epoch stamp: pointer index to the search number.
     */
    private static final class IndexNumbers {

        private int[] keys = new int[64];

        private int[] values = new int[64];

        private int[] stamps = new int[64];

        private int epoch = 1;

        private int size;

        void clear() {
            size = 0;
            if (++epoch == Integer.MAX_VALUE) {
                Arrays.fill(stamps, 0);
                epoch = 1;
            }
        }

        /**
         * @return the value of the key, -1 if it has none
         */
        int get(int key) {
            int mask = keys.length - 1;
            for (int i = slot(key, mask); stamps[i] == epoch; i = (i + 1) & mask) {
                if (keys[i] == key) {
                    return values[i];
                }
            }
            return -1;
        }

        void put(int key, int value) {
            if ((size + 1) * 2 > keys.length) {
                grow();
            }
            int mask = keys.length - 1;
            int i = slot(key, mask);
            while (stamps[i] == epoch) {
                if (keys[i] == key) {
                    values[i] = value;
                    return;
                }
                i = (i + 1) & mask;
            }
            stamps[i] = epoch;
            keys[i] = key;
            values[i] = value;
            ++size;
        }

        private void grow() {
            int[] oldKeys = keys;
            int[] oldValues = values;
            int[] oldStamps = stamps;
            int length = oldKeys.length * 2;
            keys = new int[length];
            values = new int[length];
            stamps = new int[length];
            int mask = length - 1;
            for (int j = 0; j < oldKeys.length; ++j) {
                if (oldStamps[j] == epoch) {
                    int i = slot(oldKeys[j], mask);
                    while (stamps[i] == epoch) {
                        i = (i + 1) & mask;
                    }
                    stamps[i] = epoch;
                    keys[i] = oldKeys[j];
                    values[i] = oldValues[j];
                }
            }
        }

        void release() {
            keys = new int[2];
            values = new int[2];
            stamps = new int[2];
            size = 0;
        }

        private static int slot(int key, int mask) {
            int h = key * 0x9E3779B9;
            return (h ^ (h >>> 16)) & mask;
        }
    }
}
