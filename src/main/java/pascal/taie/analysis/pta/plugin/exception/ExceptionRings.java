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

package pascal.taie.analysis.pta.plugin.exception;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CallHub;
import pascal.taie.util.collection.BitSetInterner;
import pascal.taie.util.collection.SetEx;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Set;
import java.util.function.Function;
import java.util.function.IntConsumer;
import java.util.function.Predicate;
import java.util.function.Supplier;
import java.util.stream.Stream;

/**
 * The uncaught exceptions of the methods under option {@code exception-rings}.
 * <p>
 * <b>Rings.</b> A call outside of every handler of its method lets out
 * whatever its callee does not catch. So methods that call each other in a
 * circle of such calls let out the same exceptions, and share one set: they
 * are a ring (a strongly connected component of these calls). A call that a
 * handler covers is no part of any ring: it is a filter of its own between
 * two rings ({@link Filters}), also if both are the same one.
 * A call hub is a node between its targets and its members, so a call site
 * with many targets reads one set.
 * <p>
 * <b>Passes.</b> A pass visits the rings, callees first, and adds to each the
 * sets of the rings it calls that changed since the pass before; then come
 * the covered calls. Passes run until none changes a set. The order only
 * saves passes.
 * <p>
 * <b>New edges.</b> Call edges are only added in a solve, never removed, so
 * rings join and never split. A few new edges are links of their own until
 * the next time the rings are found ({@link #build}): methods that they would
 * join then keep sets of their own that end up equal. So rings that are out of
 * date cost time, and no exception.
 */
final class ExceptionRings {

    /**
     * The rings are found anew once more than this many edges came, and more
     * than one for {@link #EDGES_PER_NEW_ONE} the rings were found from.
     */
    private static final int FEW_EDGES = 1024;

    private static final int EDGES_PER_NEW_ONE = 8;

    /**
     * Receives what a covered call site may throw.
     */
    @FunctionalInterface
    interface Handlers {

        /**
         * Adds the exceptions to those of {@code callSite}, hands the new ones
         * to the handlers that cover it, and what these let through to
         * {@link #add(CSMethodThrowResult, Set)}.
         */
        void thrown(CSCallSite callSite, Set<CSObj> exceptions);
    }

    private final Supplier<SetEx<CSObj>> setFactory;

    private final Function<CSMethod, CSMethodThrowResult> resultOf;

    private final Handlers handlers;

    /**
     * Tells which methods take exceptions from the methods they call.
     */
    private final Predicate<CSMethod> takes;

    private final BitSetInterner interner;

    /**
     * Whether edges came that {@link #newSites} does not hold.
     */
    private boolean isStale = true;

    /**
     * Whether a set changed or an edge came since the last pass.
     */
    private boolean isDirty;

    /**
     * The edges that came after the rings were found, those that no pass
     * looked at yet: {@link #newCallees} at the same index calls.
     */
    private final List<CSCallSite> newSites = new ArrayList<>();

    private final List<CSMethod> newCallees = new ArrayList<>();

    /**
     * How many edges came after the rings were found.
     */
    private long lateEdges;

    /**
     * How many links the rings were found from.
     */
    private long builtLinks;

    /**
     * The methods by their number ({@link CSMethodThrowResult#getNode});
     * null at the numbers of hubs.
     */
    private CSMethod[] methods = new CSMethod[0];

    /**
     * The hubs by their number ({@link CallHub#getExceptionNode}).
     */
    private CallHub[] hubs = new CallHub[0];

    private int nodeCount;

    /**
     * Per node its ring.
     */
    private int[] ringOf = new int[0];

    private int ringCount;

    /**
     * How many rings {@link #build} found; those from here on hold one method
     * that came later.
     */
    private int builtRings;

    /**
     * Per ring its uncaught exceptions; that object is also the set of the
     * throw result of each method in it.
     */
    private SetEx<CSObj>[] sets = newSets(0);

    /**
     * Per ring the last pass that found its set changed.
     */
    private int[] changedIn = new int[0];

    /**
     * Per ring of {@link #build} where its callees begin in {@link #callees}.
     */
    private int[] calleesFrom = new int[1];

    private int[] callees = new int[0];

    /**
     * The links between rings of edges that came later: ring
     * {@code lateCallers[i]} calls ring {@code lateCallees[i]}.
     */
    private int[] lateCallers = new int[16];

    private int[] lateCallees = new int[16];

    private int lateCount;

    private final Set<Long> lateLinks = Sets.newSet();

    private final Filters filters = new Filters();

    private int pass = 1;

    // counters
    private int builds;

    private long pulls;

    private int largestRing;

    /**
     * The calls that a handler covers, with the ring each of them calls.
     */
    private static final class Filters {

        private CSCallSite[] sites = new CSCallSite[16];

        private int[] callees = new int[16];

        private int count;

        private void add(CSCallSite site, int callee) {
            if (count == sites.length) {
                sites = Arrays.copyOf(sites, count + (count >> 1));
                callees = Arrays.copyOf(callees, sites.length);
            }
            sites[count] = site;
            callees[count++] = callee;
        }

        private void clear() {
            Arrays.fill(sites, 0, count, null);
            count = 0;
        }
    }

    ExceptionRings(Supplier<SetEx<CSObj>> setFactory,
                   Function<CSMethod, CSMethodThrowResult> resultOf,
                   Handlers handlers, Predicate<CSMethod> takes,
                   BitSetInterner interner) {
        this.setFactory = setFactory;
        this.resultOf = resultOf;
        this.handlers = handlers;
        this.takes = takes;
        this.interner = interner;
    }

    @SuppressWarnings("unchecked")
    private static SetEx<CSObj>[] newSets(int length) {
        return (SetEx<CSObj>[]) new SetEx<?>[length];
    }

    /**
     * For each new call edge that hands exceptions on.
     */
    void onNewEdge(CSCallSite callSite, CSMethod callee) {
        if (!takes.test(callSite.getContainer())) {
            return;
        }
        isDirty = true;
        if (isStale) {
            return;
        }
        if (++lateEdges > Math.max(FEW_EDGES, builtLinks / EDGES_PER_NEW_ONE)) {
            isStale = true;
            newSites.clear();
            newCallees.clear();
            return;
        }
        newSites.add(callSite);
        newCallees.add(callee);
    }

    /**
     * Adds exceptions to those that the method of {@code result}, and so its
     * ring, does not catch.
     */
    void add(CSMethodThrowResult result, Set<CSObj> exceptions) {
        SetEx<CSObj> own = result.uncaughtSet();
        if (addTo(own, exceptions)) {
            interner.intern(own);
            isDirty = true;
            int node = result.getNode();
            if (!isStale && node >= 0) {
                changedIn[ringOf[node]] = pass;
            } // else all rings are visited after they are found, or this one is
              // when it gets its number
        }
    }

    private boolean addTo(SetEx<CSObj> own, Set<CSObj> exceptions) {
        if (own == exceptions || own.containsAll(exceptions)) {
            return false;
        }
        interner.beforeChange(own);
        own.addAll(exceptions);
        return true;
    }

    /**
     * Brings the sets of all rings up to date.
     *
     * @param reachable the methods of the call graph
     * @return whether there was anything to do
     */
    boolean propagate(Supplier<Stream<CSMethod>> reachable) {
        if (!isDirty) {
            return false;
        }
        if (isStale) {
            build(reachable.get());
        } else {
            takeNewEdges();
        }
        while (isDirty) {
            isDirty = false;
            ++pass;
            // callers were numbered first
            for (int ring = builtRings - 1; ring >= 0; --ring) {
                boolean changed = false;
                for (int i = calleesFrom[ring]; i < calleesFrom[ring + 1]; ++i) {
                    changed |= pull(ring, callees[i]);
                }
                if (changed) {
                    changed(ring);
                }
            }
            for (int i = 0; i < lateCount; ++i) {
                if (pull(lateCallers[i], lateCallees[i])) {
                    changed(lateCallers[i]);
                }
            }
            for (int i = 0; i < filters.count; ++i) {
                int callee = filters.callees[i];
                if (changedIn[callee] >= pass - 1) {
                    ++pulls;
                    handlers.thrown(filters.sites[i], sets[callee]);
                }
            }
        }
        return true;
    }

    /**
     * Adds to {@code ring} what {@code callee} got in this pass or the one
     * before: a ring visited later in the pass before changed too late for it.
     */
    private boolean pull(int ring, int callee) {
        if (changedIn[callee] < pass - 1) {
            return false;
        }
        ++pulls;
        return addTo(sets[ring], sets[callee]);
    }

    private void changed(int ring) {
        interner.intern(sets[ring]);
        changedIn[ring] = pass;
        isDirty = true;
    }

    /**
     * Makes links of the edges that came since the last pass.
     */
    private void takeNewEdges() {
        for (int i = 0; i < newSites.size(); ++i) {
            CSCallSite site = newSites.get(i);
            int callee = ringOf(newCallees.get(i));
            if (isCovered(site)) {
                filters.add(site, callee);
                handlers.thrown(site, sets[callee]);
                continue;
            }
            int caller = ringOf(site.getContainer());
            if (caller != callee && lateLinks.add((long) caller << Integer.SIZE | callee)) {
                if (lateCount == lateCallers.length) {
                    lateCallers = Arrays.copyOf(lateCallers, 2 * lateCount);
                    lateCallees = Arrays.copyOf(lateCallees, 2 * lateCount);
                }
                lateCallers[lateCount] = caller;
                lateCallees[lateCount++] = callee;
                if (addTo(sets[caller], sets[callee])) {
                    changed(caller);
                }
            }
        }
        newSites.clear();
        newCallees.clear();
    }

    /**
     * @return the ring of {@code method}: a new one if the method came after
     * the rings were found
     */
    private int ringOf(CSMethod method) {
        CSMethodThrowResult result = resultOf.apply(method);
        int node = result.getNode();
        if (node < 0) {
            node = number(method, result);
            if (ringCount == sets.length) {
                int length = Math.max(16, ringCount + (ringCount >> 1));
                sets = Arrays.copyOf(sets, length);
                changedIn = Arrays.copyOf(changedIn, length);
            }
            if (ringOf.length < methods.length) {
                ringOf = Arrays.copyOf(ringOf, methods.length);
            }
            ringOf[node] = ringCount;
            sets[ringCount] = result.uncaughtSet();
            changedIn[ringCount++] = pass;
        }
        return ringOf[node];
    }

    private boolean isCovered(CSCallSite site) {
        return resultOf.apply(site.getContainer()).catchersOf(site.getCallSite()) != null;
    }

    private int number(CSMethod method, CSMethodThrowResult result) {
        int node = newNode();
        methods[node] = method;
        result.setNode(node);
        return node;
    }

    private int newNode() {
        if (nodeCount == methods.length) {
            int length = Math.max(1024, nodeCount + (nodeCount >> 1));
            methods = Arrays.copyOf(methods, length);
            hubs = Arrays.copyOf(hubs, length);
        }
        return nodeCount++;
    }

    /**
     * @return the node of {@code method} during {@link #build}, which may meet
     * it here first
     */
    private int nodeOf(CSMethod method) {
        CSMethodThrowResult result = resultOf.apply(method);
        int node = result.getNode();
        return node < 0 ? number(method, result) : node;
    }

    /**
     * Finds the rings from all call edges there are, and makes the methods of
     * each share one set of what any of them had. All sets count as changed.
     */
    private void build(Stream<CSMethod> reachable) {
        ++builds;
        for (int node = 0; node < nodeCount; ++node) {
            if (methods[node] != null) {
                resultOf.apply(methods[node]).setNode(-1);
            } else {
                hubs[node].setExceptionNode(-1);
            }
        }
        Arrays.fill(methods, 0, nodeCount, null);
        Arrays.fill(hubs, 0, nodeCount, null);
        nodeCount = 0;
        filters.clear();
        lateCount = 0;
        lateLinks.clear();
        lateEdges = 0;
        reachable.forEach(this::nodeOf);
        // the list grows while it is walked: hubs, and callers not seen yet
        List<CSCallSite> covered = new ArrayList<>();
        int[] coveredCallees = new int[16];
        builtLinks = 0;
        for (int node = 0; node < nodeCount; ++node) {
            int links = linkCount(node);
            builtLinks += links;
            for (int i = 0; i < links; ++i) {
                CSCallSite site = siteOf(node, i);
                if (site != null && isCovered(site)) {
                    if (covered.size() == coveredCallees.length) {
                        coveredCallees = Arrays.copyOf(coveredCallees, 2 * coveredCallees.length);
                    }
                    coveredCallees[covered.size()] = node;
                    covered.add(site);
                }
                link(node, i);
            }
        }
        findRings();
        shareSets();
        linkRings();
        for (int i = 0; i < covered.size(); ++i) {
            filters.add(covered.get(i), ringOf[coveredCallees[i]]);
        }
        isStale = false;
        isDirty = true;
    }

    /**
     * @return the number of links of {@code node} to its callers, for
     * {@link #link}: the edges that a method holds itself and its hubs, or the
     * members of a hub
     */
    private int linkCount(int node) {
        CSMethod method = methods[node];
        return method == null
                ? hubs[node].memberCount()
                : method.getDirectEdgeCount() + method.getHubCount();
    }

    /**
     * @return the call site of a link, or null if it leads to a hub or hands
     * no exception on
     */
    private @Nullable CSCallSite siteOf(int node, int i) {
        CSMethod method = methods[node];
        CSCallSite site = method == null ? hubs[node].member(i)
                : i < method.getDirectEdgeCount() ? method.exceptionCallSiteAt(i) : null;
        return site != null && takes.test(site.getContainer()) ? site : null;
    }

    /**
     * @return the node that link {@code i} of {@code node} leads to, or -1 if
     * a handler covers the call or it hands no exception on
     */
    private int link(int node, int i) {
        CSCallSite site = siteOf(node, i);
        if (site != null) {
            return isCovered(site) ? -1 : nodeOf(site.getContainer());
        }
        CSMethod method = methods[node];
        if (method == null || i < method.getDirectEdgeCount()) {
            return -1;
        }
        CallHub hub = method.getHub(i - method.getDirectEdgeCount());
        int known = hub.getExceptionNode();
        if (known < 0) {
            known = newNode();
            hubs[known] = hub;
            hub.setExceptionNode(known);
        }
        return known;
    }

    /**
     * Tarjan's algorithm on the links from callees to callers: a ring gets its
     * number after all rings that call it.
     */
    private void findRings() {
        int[] index = new int[nodeCount];
        int[] low = new int[nodeCount];
        int[] next = new int[nodeCount];
        int[] stack = new int[nodeCount];
        int[] path = new int[nodeCount];
        ringOf = new int[methods.length];
        Arrays.fill(ringOf, -1);
        ringCount = 0;
        largestRing = 0;
        int stacked = 0;
        int time = 0;
        for (int root = 0; root < nodeCount; ++root) {
            if (index[root] != 0) {
                continue;
            }
            int depth = 0;
            path[0] = root;
            index[root] = low[root] = ++time;
            stack[stacked++] = root;
            while (depth >= 0) {
                int node = path[depth];
                if (next[node] < linkCount(node)) {
                    int to = link(node, next[node]++);
                    if (to < 0) {
                        continue;
                    }
                    if (index[to] == 0) {
                        index[to] = low[to] = ++time;
                        stack[stacked++] = to;
                        path[++depth] = to;
                    } else if (ringOf[to] < 0) {
                        low[node] = Math.min(low[node], index[to]);
                    }
                    continue;
                }
                if (low[node] == index[node]) {
                    int before = stacked;
                    int one;
                    do {
                        one = stack[--stacked];
                        ringOf[one] = ringCount;
                    } while (one != node);
                    largestRing = Math.max(largestRing, before - stacked);
                    ++ringCount;
                }
                if (--depth >= 0) {
                    low[path[depth]] = Math.min(low[path[depth]], low[node]);
                }
            }
        }
        builtRings = ringCount;
    }

    private void shareSets() {
        sets = newSets(ringCount);
        for (int node = 0; node < nodeCount; ++node) {
            if (methods[node] == null) {
                continue;
            }
            CSMethodThrowResult result = resultOf.apply(methods[node]);
            SetEx<CSObj> shared = sets[ringOf[node]];
            if (shared == null) {
                sets[ringOf[node]] = result.uncaughtSet();
            } else if (shared != result.uncaughtSet()) {
                addTo(shared, result.uncaughtSet());
                result.shareUncaught(shared);
            }
        }
        changedIn = new int[ringCount];
        for (int ring = 0; ring < ringCount; ++ring) {
            if (sets[ring] == null) { // a hub alone
                sets[ring] = setFactory.get();
            } else if (!sets[ring].isEmpty()) {
                interner.intern(sets[ring]);
                changedIn[ring] = pass;
            }
        }
    }

    /**
     * Fills {@link #callees} with each pair of rings once.
     */
    private void linkRings() {
        int[] nodes = nodesByRing();
        int[] lastCallee = new int[ringCount];
        calleesFrom = new int[ringCount + 1];
        Arrays.fill(lastCallee, -1);
        for (int node : nodes) {
            forEachCaller(node, lastCallee, caller -> ++calleesFrom[caller + 1]);
        }
        for (int ring = 0; ring < ringCount; ++ring) {
            calleesFrom[ring + 1] += calleesFrom[ring];
        }
        callees = new int[calleesFrom[ringCount]];
        int[] end = Arrays.copyOf(calleesFrom, ringCount);
        Arrays.fill(lastCallee, -1);
        for (int node : nodes) {
            int callee = ringOf[node];
            forEachCaller(node, lastCallee, caller -> callees[end[caller]++] = callee);
        }
    }

    /**
     * @param lastCallee per ring the last ring that was found to be called by
     *                   it: the nodes come ring by ring
     */
    private void forEachCaller(int node, int[] lastCallee, IntConsumer action) {
        int callee = ringOf[node];
        int links = linkCount(node);
        for (int i = 0; i < links; ++i) {
            int to = link(node, i);
            if (to >= 0) {
                int caller = ringOf[to];
                if (caller != callee && lastCallee[caller] != callee) {
                    lastCallee[caller] = callee;
                    action.accept(caller);
                }
            }
        }
    }

    private int[] nodesByRing() {
        int[] from = new int[ringCount + 1];
        for (int node = 0; node < nodeCount; ++node) {
            ++from[ringOf[node] + 1];
        }
        for (int ring = 0; ring < ringCount; ++ring) {
            from[ring + 1] += from[ring];
        }
        int[] nodes = new int[nodeCount];
        for (int node = 0; node < nodeCount; ++node) {
            nodes[from[ringOf[node]]++] = node;
        }
        return nodes;
    }

    /**
     * @return the largest number of nodes (methods and hubs) of one ring
     */
    int largestRing() {
        return largestRing;
    }

    /**
     * @return how many times the rings were found
     */
    int builds() {
        return builds;
    }

    @Override
    public String toString() {
        return "found " + builds + " times, the last time " + builtRings + " from "
                + nodeCount + " methods and hubs over " + builtLinks + " links, largest "
                + largestRing + "; links between rings " + callees.length + " and "
                + lateCount + " later ones, covered calls " + filters.count
                + "; passes " + pass + ", sets read " + pulls;
    }
}
