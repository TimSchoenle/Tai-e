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
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

/**
 * The verify mode of the pta option {@code pfg-transfer-union}: records every
 * edge offered to the pointer flow graph, before the graph sees it, and
 * checks at the fixed point, for each pair of pointers and class of edges,
 * that
 * <ul>
 *     <li>each offered transfer is stored, or is a {@link TypeFilter} next
 *     to a stored {@link Identity};
 *     <li>each offered {@link Identity} and {@link TypeFilter}, applied to
 *     the set of the source, gives only objects that the target holds or
 *     refuses (other transfers are not applied: they may have effects, and
 *     may read the edge);
 *     <li>no edge and no transfer is stored that was not offered;
 *     <li>the stored kinds are the offered ones;
 *     <li>there is one edge.
 * </ul>
 * Of the points-to sets it checks the inclusion only: that none misses what
 * the offers pass. An object that no offer passes is not seen; that the
 * result is the least one shows by comparing the results of several orders.
 * Removals of edges (interactive taint analysis) are not followed: the check
 * then fails.
 */
final class TransferUnionVerifier {

    /**
     * What a pair of pointers was offered in edges of one class, or what is
     * stored for it. The first kind and the first transfer are fields, as
     * most pairs have one of each.
     */
    private static final class Flow {

        private int edges;

        private final FlowKind kind;

        private @Nullable Set<FlowKind> moreKinds;

        private @Nullable Transfer transfer;

        private @Nullable Set<Transfer> moreTransfers;

        private Flow(FlowKind kind) {
            this.kind = kind;
        }

        private void addKind(FlowKind added) {
            if (added != kind) {
                if (moreKinds == null) {
                    moreKinds = new HashSet<>(2);
                }
                moreKinds.add(added);
            }
        }

        private void addTransfer(Transfer added) {
            if (transfer == null) {
                transfer = added;
            } else if (!transfer.equals(added)) {
                if (moreTransfers == null) {
                    moreTransfers = new HashSet<>(2);
                }
                moreTransfers.add(added);
            }
        }

        private Set<FlowKind> kinds() {
            Set<FlowKind> kinds = new HashSet<>();
            kinds.add(kind);
            if (moreKinds != null) {
                kinds.addAll(moreKinds);
            }
            return kinds;
        }

        private Set<Transfer> transfers() {
            Set<Transfer> transfers = new HashSet<>();
            if (transfer != null) {
                transfers.add(transfer);
            }
            if (moreTransfers != null) {
                transfers.addAll(moreTransfers);
            }
            return transfers;
        }
    }

    /**
     * The key of a pair's edges of a class other than
     * {@link PointerFlowEdge} itself; the key of those is the target.
     */
    private record Key(Pointer target, Class<?> edgeClass) {

        private static Object of(PointerFlowEdge edge) {
            return edge.getClass() == PointerFlowEdge.class ? edge.target()
                    : new Key(edge.target(), edge.getClass());
        }

        private static Pointer targetOf(Object key) {
            return key instanceof Pointer target ? target : ((Key) key).target;
        }
    }

    /**
     * The offers of each source, by {@link Key}.
     */
    private final Map<Pointer, Map<Object, Flow>> offers = new HashMap<>();

    /**
     * Offers that added a transfer to a pair.
     */
    private long united;

    private long pairs;

    private long unchecked;

    private long checkedTransfers;

    /**
     * Records an offer. To be called before the graph gets the edge.
     *
     * @return whether the pair was offered an edge of this class before
     */
    boolean offered(PointerFlowEdge edge, Transfer transfer) {
        Flow flow = offers.computeIfAbsent(edge.source(), source -> Maps.newHybridMap())
                .computeIfAbsent(Key.of(edge), key -> new Flow(edge.kind()));
        flow.addKind(edge.kind());
        flow.addTransfer(transfer);
        return ++flow.edges > 1;
    }

    /**
     * Counts an offer that added a transfer to a pair.
     */
    void united() {
        ++united;
    }

    /**
     * Checks the offers on the fixed point.
     *
     * @param pointers the pointers of the graph
     * @throws AnalysisException if an object that a transfer passes is
     *                           missing, or if what is stored is not the
     *                           union of what was offered
     */
    void verify(Stream<? extends Pointer> pointers) {
        pairs = 0;
        unchecked = 0;
        checkedTransfers = 0;
        pointers.filter(source -> !offers.containsKey(source))
                .forEach(source -> verify(source, Map.of()));
        offers.forEach(this::verify);
    }

    private void verify(Pointer source, Map<Object, Flow> offered) {
        Map<Object, Flow> stored = new HashMap<>();
        for (PointerFlowEdge edge : source.getOutEdges()) {
            Object key = Key.of(edge);
            check(offered.containsKey(key), source, key, "was not offered");
            Flow flow = new Flow(edge.kind());
            check(stored.put(key, flow) == null, source, key, "has two edges");
            edge.kinds().forEach(flow::addKind);
            edge.forEachTransfer(flow::addTransfer);
        }
        offered.forEach((key, flow) -> {
            if (flow.edges > 1) {
                ++pairs;
            }
            Flow held = stored.get(key);
            check(held != null, source, key, "has no edge");
            verify(source, key, flow, held);
        });
    }

    private void verify(Pointer source, Object key, Flow offered, Flow held) {
        Set<Transfer> transfers = held.transfers();
        Set<FlowKind> kinds = held.kinds();
        check(offered.transfers().containsAll(transfers), source, key,
                "has a transfer that was not offered");
        check(offered.kinds().equals(kinds), source, key, "has the kinds " + kinds
                + " and was offered " + offered.kinds());
        for (Transfer transfer : offered.transfers()) {
            check(transfers.contains(transfer) || transfer.getClass() == TypeFilter.class
                            && transfers.contains(Identity.INSTANCE),
                    source, key, "lost the transfer " + transfer);
            verify(source, Key.targetOf(key), transfer);
        }
    }

    private static void check(boolean holds, Pointer source, Object key, String what) {
        if (!holds) {
            throw new AnalysisException("[spd] transfer union: " + source + " -> "
                    + key + " " + what);
        }
    }

    private void verify(Pointer source, Pointer target, Transfer transfer) {
        if (transfer != Identity.INSTANCE && transfer.getClass() != TypeFilter.class) {
            // may have effects, may read the edge it was offered with
            ++unchecked;
            return;
        }
        ++checkedTransfers;
        PointsToSet input = source.getPointsToSet();
        if (input == null) {
            return;
        }
        PointsToSet held = target.getPointsToSet();
        // neither transfer reads the edge
        PointerFlowEdge edge = new PointerFlowEdge(FlowKind.OTHER, source, target);
        for (CSObj obj : transfer.apply(edge, input)) {
            if ((held == null || !held.contains(obj))
                    && target.getFilters().stream().allMatch(filter -> filter.test(obj))) {
                throw new AnalysisException("[spd] transfer union: " + obj + " of " + source
                        + " is missing in " + target);
            }
        }
    }

    /**
     * @return the counters: the pairs (of one class of edges) offered more
     * than once, the transfers checked on the sets of all pairs, the
     * transfers that no such check can apply, and the offers that added a
     * transfer to a pair.
     */
    String line() {
        return "pairs=" + pairs + " checked=" + checkedTransfers
                + " unchecked=" + unchecked + " united=" + united;
    }
}
