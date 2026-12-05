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

import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.language.classes.JMethod;

import java.util.HashSet;
import java.util.Set;

import static pascal.taie.analysis.pta.pts.PointsToSetCensus.BUCKETS;
import static pascal.taie.analysis.pta.pts.PointsToSetCensus.bucket;
import static pascal.taie.analysis.pta.pts.PointsToSetCensus.formatHistogram;

/**
 * The measurement counters of {@link LambdaAnalysis}, kept only when the
 * pointer analysis keeps counters; they read and count, and change no
 * result and no order:
 * <ul>
 *     <li>per path, the dispatches of a receiver type group
 *     ({@code enter} of the grouping visitor) and those that found a
 *     callee: {@link #PATH_CALL} at a lambda invocation, {@link #PATH_NEW_PTS}
 *     for a new points-to set of a receiver variable grouped per
 *     invocation, {@link #PATH_SHARED} grouped once per target method;</li>
 *     <li>the points-to updates of a callee's this variable, and those
 *     repeating a callee already updated in the same event (one lambda
 *     invocation or one new points-to set);</li>
 *     <li>the lambda call edges offered to the solver (handed to it, or
 *     found already in the call graph and not built), those handed to it,
 *     and those the call graph took as new;</li>
 *     <li>the offered edges their event had offered before, which are not
 *     queued ({@link LambdaEventEdges}) and, if the call graph holds them,
 *     not counted as redundant again;</li>
 *     <li>per edge path ({@link #EDGE_PATH_NAMES}), the offered edges found
 *     already in the call graph (redundant); the calls at a lambda
 *     invocation of a call site and source already registered for the
 *     receiver variable (repeated), and those the option
 *     {@code lambda-skip-repeated-call} skipped; the this updates whose receivers the
 *     this variable already points to (redundant);</li>
 *     <li>over all drains of lambda receiver calls: the new targets of a
 *     receiver variable that visited every type (scans), by an index, or
 *     every type because no index can serve them (not indexable); the
 *     groupings of the first two, the indexes built, those built again and
 *     those dropped for size; per grouping and drain its new targets (scans
 *     and by index), in log2 buckets; and the drain with the most new
 *     targets. Those in buckets and the largest drain are counted when a
 *     drain ends, the others at once;</li>
 *     <li>the same for the calls of the call sites themselves, outside of
 *     drains ({@link OwnCallTypeIndexes}): the new targets of a receiver
 *     variable as scans, by an index or not indexable, the dispatches the
 *     indexes left out (skipped), the groupings taken up, the indexes built,
 *     built again, dropped for size and too large to hold, and per grouping
 *     from taken up to given up its new targets (asks), in log2 buckets,
 *     counted when it is given up;</li>
 *     <li>the this updates of a callee whose grouping the event had walked
 *     before, and those of them that did not compare the receivers with the
 *     pending ones;</li>
 *     <li>the new points-to sets compared with the last large one
 *     ({@link LambdaDeltaGroups}) and those that took its grouping, with their
 *     objects; the large ones that did not, of as many objects as the last
 *     one, equal to the one before it (by size and hash), the words copied to
 *     keep them, and the sets beyond the bounds;</li>
 *     <li>per path, the pairs of receivers that a grouping added one after the
 *     other to a callee, of one type (in group) or the last of one type and
 *     the first of another (across groups), and those that went to one callee;
 *     zero if the last callee is not remembered; and the groups of one type
 *     added at once, with their receivers;</li>
 *     <li>at the finish, the receiver variables by their number of
 *     invocation infos, in log2 buckets.</li>
 * </ul>
 */
final class LambdaCounters {

    static final int PATH_CALL = 0;

    static final int PATH_NEW_PTS = 1;

    static final int PATH_SHARED = 2;

    private static final String[] PATH_NAMES = {"call", "new_pts", "shared"};

    private final long[] enters = new long[PATH_NAMES.length];

    private final long[] enterHits = new long[PATH_NAMES.length];

    private long thisUpdates;

    private long repeatedThisUpdates;

    /**
     * The callees whose this variable was updated in the current event.
     */
    private final Set<Callee> eventCallees = new HashSet<>();

    private record Callee(Context context, JMethod method) {
    }

    private long edgesOffered;

    private long edgesHanded;

    private long edgesNew;

    private long edgesRepeatedInEvent;

    private long capturedArgsPasses;

    /**
     * The edge path of a single lambda call edge (a constructor or a static
     * method); the grouped paths are {@link #PATH_CALL},
     * {@link #PATH_NEW_PTS} and {@link #PATH_SHARED}.
     */
    static final int EDGE_PATH_SINGLE = 3;

    private static final String[] EDGE_PATH_NAMES = {"call", "new_pts", "shared", "single"};

    private final long[] redundantEdges = new long[EDGE_PATH_NAMES.length];

    private long ownArgsCalls;

    private long repeatedSiteSourceCalls;

    private long skippedSiteSourceCalls;

    private long largeDeltas;

    private long deltaGroupingsReused;

    private long largeDeltaObjects;

    private long reusedDeltaObjects;

    private long deltaMisses;

    private long deltaMissesOfEqualSize;

    private long deltaMissesEqualBeforeLast;

    private long deltaWordsCopied;

    private long deltasRefused;

    private long redundantThisUpdates;

    private long drains;

    private long drainScans;

    private long drainIndexed;

    private long drainSkipped;

    private long drainScansNotIndexable;

    private long drainGroupings;

    private long drainIndexesBuilt;

    private long drainIndexesRebuilt;

    private long drainIndexesDropped;

    /**
     * The new targets per grouping and drain, in log2 buckets.
     */
    private final long[] drainGroupingScans = new long[BUCKETS];

    /**
     * The new targets, groupings and indexes built of the running drain.
     */
    private long currentScans;

    private long currentGroupings;

    private long currentIndexes;

    /**
     * Those of the drain with the most new targets.
     */
    private long maxScans;

    private long maxScansGroupings;

    private long maxScansIndexes;

    /**
     * Counts a new target in a drain that no index can serve.
     */
    void drainScanNotIndexable() {
        ++drainScansNotIndexable;
    }

    /**
     * Counts a new target in a drain, by an index ({@code indexed}) or by
     * visiting every type.
     */
    void drainScan(boolean indexed) {
        if (indexed) {
            ++drainIndexed;
        } else {
            ++drainScans;
        }
        ++currentScans;
    }

    /**
     * Counts a grouping that a drain asks for the first time.
     */
    void drainGrouping() {
        ++drainGroupings;
        ++currentGroupings;
    }

    /**
     * Counts an index built in a drain, {@code again} if the grouping had
     * one before in the same drain.
     */
    void drainIndexBuilt(boolean again) {
        ++drainIndexesBuilt;
        ++currentIndexes;
        if (again) {
            ++drainIndexesRebuilt;
        }
    }

    void drainIndexesDropped(int count) {
        drainIndexesDropped += count;
    }

    /**
     * Counts a grouping of the ending drain by its new targets.
     */
    void drainGroupingScans(int scans) {
        ++drainGroupingScans[bucket(scans)];
    }

    /**
     * Ends a drain that asked for a grouping.
     */
    void drainEnd() {
        ++drains;
        if (currentScans > maxScans) {
            maxScans = currentScans;
            maxScansGroupings = currentGroupings;
            maxScansIndexes = currentIndexes;
        }
        currentScans = 0;
        currentGroupings = 0;
        currentIndexes = 0;
    }

    long drainScans() {
        return drainScans;
    }

    long drainIndexed() {
        return drainIndexed;
    }

    long drainIndexesRebuilt() {
        return drainIndexesRebuilt;
    }

    long drainIndexesDropped() {
        return drainIndexesDropped;
    }

    /**
     * Counts the dispatches that an index leaves out for a new target in a
     * drain.
     */
    void drainSkipped(int skipped) {
        drainSkipped += skipped;
    }

    long drainSkipped() {
        return drainSkipped;
    }

    private String drainText() {
        return " drain_skipped=" + drainSkipped + " drains=" + drains + " drain_scans=" + drainScans
                + " drain_indexed=" + drainIndexed
                + " drain_not_indexable=" + drainScansNotIndexable
                + " drain_groupings=" + drainGroupings
                + " drain_indexes=" + drainIndexesBuilt
                + " drain_indexes_rebuilt=" + drainIndexesRebuilt
                + " drain_indexes_dropped=" + drainIndexesDropped
                + " drain_max_scans=" + maxScans + "/groupings=" + maxScansGroupings
                + "/indexes=" + maxScansIndexes
                + " drain_current_scans=" + currentScans + "/groupings=" + currentGroupings
                + "/indexes=" + currentIndexes
                + " drain_scans_per_grouping=" + formatHistogram(drainGroupingScans);
    }

    private long ownScans;

    private long ownIndexed;

    private long ownScansNotIndexable;

    private long ownSkipped;

    private long ownGroupings;

    private long ownIndexesBuilt;

    private long ownIndexesRebuilt;

    private long ownIndexesDropped;

    private long ownIndexesTooLarge;

    /**
     * The new targets of own calls per grouping taken up, in log2 buckets.
     */
    private final long[] ownGroupingAsks = new long[BUCKETS];

    /**
     * Counts a new target of an own call that no index can serve.
     */
    void ownScanNotIndexable() {
        ++ownScansNotIndexable;
    }

    /**
     * Counts a new target of an own call that visits every type.
     */
    void ownScan() {
        ++ownScans;
    }

    /**
     * Counts a new target of an own call by an index that leaves out
     * {@code skipped} dispatches.
     */
    void ownIndexed(int skipped) {
        ++ownIndexed;
        ownSkipped += skipped;
    }

    /**
     * Counts a grouping that {@link OwnCallTypeIndexes} takes up.
     */
    void ownGrouping() {
        ++ownGroupings;
    }

    /**
     * Counts an index built for own calls, {@code again} if the grouping had
     * one before since it was taken up.
     */
    void ownIndexBuilt(boolean again) {
        ++ownIndexesBuilt;
        if (again) {
            ++ownIndexesRebuilt;
        }
    }

    void ownIndexDropped() {
        ++ownIndexesDropped;
    }

    void ownIndexTooLarge() {
        ++ownIndexesTooLarge;
    }

    /**
     * Counts a grouping given up by its new targets.
     */
    void ownGroupingAsks(int asks) {
        ++ownGroupingAsks[bucket(asks)];
    }

    long ownIndexed() {
        return ownIndexed;
    }

    long ownSkipped() {
        return ownSkipped;
    }

    private String ownText() {
        return " own_scans=" + ownScans + " own_indexed=" + ownIndexed
                + " own_not_indexable=" + ownScansNotIndexable
                + " own_skipped=" + ownSkipped
                + " own_groupings=" + ownGroupings
                + " own_indexes=" + ownIndexesBuilt
                + " own_indexes_rebuilt=" + ownIndexesRebuilt
                + " own_indexes_dropped=" + ownIndexesDropped
                + " own_indexes_too_large=" + ownIndexesTooLarge
                + " own_asks_per_grouping=" + formatHistogram(ownGroupingAsks);
    }

    private long thisUpdatesAgain;

    private long thisUpdatesSpared;

    /**
     * Counts a this update of a callee whose grouping another invocation of
     * the event had walked before.
     *
     * @param spared whether the receivers were not compared with the pending
     *               ones
     */
    void thisUpdateAgain(boolean spared) {
        ++thisUpdatesAgain;
        if (spared) {
            ++thisUpdatesSpared;
        }
    }

    long thisUpdatesAgain() {
        return thisUpdatesAgain;
    }

    long thisUpdatesSpared() {
        return thisUpdatesSpared;
    }

    /**
     * Counts an offered lambda call edge on {@code path} that the call graph
     * already holds.
     */
    void edgeRedundant(int path) {
        ++redundantEdges[path];
    }

    /**
     * Counts a call at a lambda invocation whose call site and source the
     * receiver variable already has.
     */
    void repeatedSiteSourceCall() {
        ++repeatedSiteSourceCalls;
    }

    /**
     * Counts a repeated call ({@link #repeatedSiteSourceCall}) that the
     * option {@code lambda-skip-repeated-call} skipped.
     */
    void skippedSiteSourceCall() {
        ++skippedSiteSourceCalls;
    }

    /**
     * Counts an offered lambda call edge that is not queued, as its event
     * offered it before.
     */
    void edgeRepeatedInEvent() {
        ++edgesRepeatedInEvent;
    }

    long edgesRepeatedInEvent() {
        return edgesRepeatedInEvent;
    }

    /**
     * Counts a this update whose receivers the this variable already
     * points to.
     */
    void redundantThisUpdate() {
        ++redundantThisUpdates;
    }

    long redundantEdges(int path) {
        return redundantEdges[path];
    }

    long repeatedSiteSourceCalls() {
        return repeatedSiteSourceCalls;
    }

    long skippedSiteSourceCalls() {
        return skippedSiteSourceCalls;
    }

    long redundantThisUpdates() {
        return redundantThisUpdates;
    }

    /**
     * Counts a new points-to set that was compared with the last large one.
     *
     * @param reused  whether it took that one's grouping
     * @param objects the objects of the set
     */
    void largeDelta(boolean reused, int objects) {
        ++largeDeltas;
        largeDeltaObjects += objects;
        if (reused) {
            ++deltaGroupingsReused;
            reusedDeltaObjects += objects;
        }
    }

    /**
     * Counts a large new points-to set that differs from the kept one and
     * is kept in its place.
     *
     * @param equalSize       whether the kept one had as many objects
     * @param equalBeforeLast whether the set kept before that one has as many
     *                        objects and words of the same hash
     * @param words           the words copied
     */
    void deltaMiss(boolean equalSize, boolean equalBeforeLast, int words) {
        ++deltaMisses;
        if (equalSize) {
            ++deltaMissesOfEqualSize;
        }
        if (equalBeforeLast) {
            ++deltaMissesEqualBeforeLast;
        }
        deltaWordsCopied += words;
    }

    /**
     * Counts a large new points-to set beyond the bounds of those kept.
     */
    void deltaRefused() {
        ++deltasRefused;
    }

    /**
     * @return the counts of the reuse of delta groupings
     */
    String deltasText() {
        return " large_deltas=" + largeDeltas + '/' + deltaGroupingsReused
                + " large_delta_objects=" + largeDeltaObjects + '/' + reusedDeltaObjects
                + " delta_misses=" + deltaMisses
                + " delta_misses_equal_size=" + deltaMissesOfEqualSize
                + " delta_misses_equal_before_last=" + deltaMissesEqualBeforeLast
                + " delta_words_copied=" + deltaWordsCopied
                + " deltas_refused=" + deltasRefused;
    }

    long largeDeltas() {
        return largeDeltas;
    }

    long deltaGroupingsReused() {
        return deltaGroupingsReused;
    }

    private final long[] calleeInGroup = new long[PATH_NAMES.length];

    private final long[] calleeInGroupSame = new long[PATH_NAMES.length];

    private final long[] calleeAcrossGroups = new long[PATH_NAMES.length];

    private final long[] calleeAcrossGroupsSame = new long[PATH_NAMES.length];

    /**
     * Counts a receiver added to a callee by a grouping that added another
     * one before it.
     *
     * @param inGroup whether both are of one type
     * @param same    whether both went to one callee
     */
    void calleeReceiver(int path, boolean inGroup, boolean same) {
        ++(inGroup ? calleeInGroup : calleeAcrossGroups)[path];
        if (same) {
            ++(inGroup ? calleeInGroupSame : calleeAcrossGroupsSame)[path];
        }
    }

    private final long[] calleeFreeGroups = new long[PATH_NAMES.length];

    private final long[] calleeFreeObjects = new long[PATH_NAMES.length];

    /**
     * Counts a group of {@code objects} receivers of one type that a grouping
     * added at once, as their callee does not depend on the receiver, and
     * its pairs of receivers, which went to one callee.
     */
    void calleeFreeGroup(int path, int objects) {
        ++calleeFreeGroups[path];
        calleeFreeObjects[path] += objects;
        calleeInGroup[path] += objects - 1;
        calleeInGroupSame[path] += objects - 1;
    }

    long calleeFreeGroups(int path) {
        return calleeFreeGroups[path];
    }

    long calleeFreeObjects(int path) {
        return calleeFreeObjects[path];
    }

    long calleeInGroup(int path) {
        return calleeInGroup[path];
    }

    long calleeInGroupSame(int path) {
        return calleeInGroupSame[path];
    }

    long calleeAcrossGroups(int path) {
        return calleeAcrossGroups[path];
    }

    long calleeAcrossGroupsSame(int path) {
        return calleeAcrossGroupsSame[path];
    }

    /**
     * @return per path, the consecutive receivers of one callee and all
     * consecutive receivers, within a type group and across two, as
     * {@code " callee_in_group_<path>=same/all"} items, and the groups added
     * at once and their receivers.
     */
    private String calleeRunsText() {
        StringBuilder text = new StringBuilder();
        for (int p = 0; p < PATH_NAMES.length; ++p) {
            text.append(" callee_in_group_").append(PATH_NAMES[p]).append('=')
                    .append(calleeInGroupSame[p]).append('/').append(calleeInGroup[p])
                    .append(" callee_across_groups_").append(PATH_NAMES[p]).append('=')
                    .append(calleeAcrossGroupsSame[p]).append('/').append(calleeAcrossGroups[p])
                    .append(" callee_free_").append(PATH_NAMES[p]).append('=')
                    .append(calleeFreeGroups[p]).append('/').append(calleeFreeObjects[p]);
        }
        return text.toString();
    }

    void enter(int path, boolean hit) {
        ++enters[path];
        if (hit) {
            ++enterHits[path];
        }
    }

    /**
     * Starts an event: the this updates that follow repeat only callees
     * updated after this call.
     */
    void startEvent() {
        eventCallees.clear();
    }

    /**
     * Counts a points-to update of the this variable of {@code callee}
     * under {@code context}; keyed by the pair, so that counting creates no
     * context-sensitive method.
     */
    void thisUpdate(Context context, JMethod callee) {
        ++thisUpdates;
        if (!eventCallees.add(new Callee(context, callee))) {
            ++repeatedThisUpdates;
        }
    }

    /**
     * @return the redundant edges per path, as {@code " edges_redundant_<path>=n"}
     * items.
     */
    private String redundantEdgesText() {
        StringBuilder text = new StringBuilder();
        for (int p = 0; p < EDGE_PATH_NAMES.length; ++p) {
            text.append(" edges_redundant_").append(EDGE_PATH_NAMES[p]).append('=')
                    .append(redundantEdges[p]);
        }
        return text.toString();
    }

    void edgeOffered() {
        ++edgesOffered;
    }

    /**
     * Counts an offered lambda call edge that is built and handed to the
     * solver (not skipped by the prefilter).
     */
    void edgeHanded() {
        ++edgesHanded;
    }

    void edgeNew() {
        ++edgesNew;
    }

    /**
     * Counts a pass of captured variables to a callee under the option
     * {@code lambda-shared-edges}: one per source and callee, or with
     * {@code lambda-shared-captured-passes} one per invokedynamic, context
     * and callee.
     */
    void capturedArgsPassed() {
        ++capturedArgsPasses;
    }

    long capturedArgsPasses() {
        return capturedArgsPasses;
    }

    /**
     * Counts a call through a method reference, repeated or not, that the
     * option {@code lambda-own-args-direct} makes a call of a direct source.
     */
    void ownArgsCall() {
        ++ownArgsCalls;
    }

    long ownArgsCalls() {
        return ownArgsCalls;
    }

    long enters(int path) {
        return enters[path];
    }

    long enterHits(int path) {
        return enterHits[path];
    }

    long thisUpdates() {
        return thisUpdates;
    }

    long repeatedThisUpdates() {
        return repeatedThisUpdates;
    }

    long edgesOffered() {
        return edgesOffered;
    }

    long edgesHanded() {
        return edgesHanded;
    }

    long edgesNew() {
        return edgesNew;
    }

    /**
     * @param infoCounts the number of invocation infos of each receiver
     *                   variable
     * @return the counters in one line, with the histogram of
     * {@code infoCounts}.
     */
    String line(Iterable<Integer> infoCounts) {
        StringBuilder line = new StringBuilder();
        for (int p = 0; p < PATH_NAMES.length; ++p) {
            line.append("enter_").append(PATH_NAMES[p]).append('=').append(enters[p])
                    .append('/').append(enterHits[p]).append(' ');
        }
        long[] histogram = new long[BUCKETS];
        long vars = 0;
        for (int n : infoCounts) {
            ++histogram[bucket(n)];
            ++vars;
        }
        return line.append("this_updates=").append(thisUpdates)
                .append(" this_updates_repeated=").append(repeatedThisUpdates)
                .append(" edges_offered=").append(edgesOffered)
                .append(" edges_new=").append(edgesNew)
                .append(" edges_handed=").append(edgesHanded)
                .append(" edges_repeated_in_event=").append(edgesRepeatedInEvent)
                .append(" captured_args_passes=").append(capturedArgsPasses)
                .append(deltasText())
                .append(redundantEdgesText())
                .append(" site_source_calls_repeated=").append(repeatedSiteSourceCalls)
                .append(" site_source_calls_skipped=").append(skippedSiteSourceCalls)
                .append(" this_updates_redundant=").append(redundantThisUpdates)
                .append(" this_updates_again=").append(thisUpdatesAgain)
                .append('/').append(thisUpdatesSpared)
                .append(calleeRunsText())
                .append(" site_args_calls=").append(ownArgsCalls)
                .append(ownText())
                .append(drainText())
                .append(" receiver_vars=").append(vars)
                .append(" infos_per_receiver_var=").append(formatHistogram(histogram))
                .toString();
    }
}
