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

package pascal.taie.analysis.pta.core.cs.element;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetHolder;
import pascal.taie.language.type.Type;
import pascal.taie.util.Indexable;

import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Stream;

/**
 * Represents all pointers (nodes) in context-sensitive
 * pointer analysis (pointer flow graph).
 */
public interface Pointer extends Indexable, PointsToSetHolder {

    /**
     * Retrieves the points-to set associated with this pointer.
     * <p>
     * This method may return {@code null}.
     * We recommend use {@link #getObjects()} and {@link #objects()}
     * for accessing the objects pointed by this pointer after
     * the pointer analysis finishes.
     * <p>
     * With the pta option {@code share-points-to-sets}, the set is an
     * immutable snapshot shared with other pointers (see
     * {@link pascal.taie.analysis.pta.core.solver.Solver#getPointsToSetOf}).
     *
     * @return the points-to set associated with this pointer.
     */
    @Override
    @Nullable PointsToSet getPointsToSet();

    /**
     * Sets the associated points-to set of this pointer.
     */
    @Override
    void setPointsToSet(PointsToSet pointsToSet);

    /**
     * Adds filter to filter out objects pointed to by this pointer.
     */
    void addFilter(Predicate<CSObj> filter);

    /**
     * @return all filters added to this pointer.
     */
    Set<Predicate<CSObj>> getFilters();

    /**
     * Safely retrieves context-sensitive objects pointed to by this pointer.
     *
     * @return an empty set if {@code pointer} has not been associated
     * a {@code PointsToSet}; otherwise, returns set of objects in the
     * {@code PointsToSet}.
     */
    Set<CSObj> getObjects();

    /**
     * Safely retrieves context-sensitive objects pointed to by this pointer.
     *
     * @return an empty stream if {@code pointer} has not been associated
     * a {@code PointsToSet}; otherwise, returns stream of objects in the
     * {@code PointsToSet}.
     */
    Stream<CSObj> objects();

    /**
     * Adds a pointer flow edge and returns the edge in the PFG.
     * If the edge to add already exists, then
     * <ul>
     *     <li>if the edge is of {@link FlowKind#OTHER},
     *     returns the existing edge;
     *     <li>otherwise, returns {@code null}, meaning that the edge
     *     does not need to be processed again.
     * </ul>
     */
    PointerFlowEdge addEdge(PointerFlowEdge edge);

    /**
     * Adds a pointer flow edge with a transfer as
     * {@link #addEdge(PointerFlowEdge)} followed by
     * {@link PointerFlowEdge#addTransfer(Transfer)} on the returned edge.
     * An implementation may store the edge without the edge object: the
     * caller must not change the given edge after this call (a transfer
     * added to it later may not reach the PFG), and {@link #getOutEdges()}
     * then returns a new, equal edge object for it on each call.
     *
     * @return an edge holding the transfer, equal to the edge in the PFG,
     * if the transfer is new on that edge; otherwise {@code null}.
     */
    default @Nullable PointerFlowEdge addEdge(PointerFlowEdge edge, Transfer transfer) {
        PointerFlowEdge added = addEdge(edge);
        return added != null && added.addTransfer(transfer) ? added : null;
    }

    /**
     * Adds a transfer and a kind to a pair of pointers (with or without an
     * edge): the pair's edge of the class of the given edge then has the kind
     * of the given edge too, and passes what any of its transfers passes. As
     * in {@link #addEdge(PointerFlowEdge, Transfer)}, the caller must not
     * change the given edge afterwards.
     *
     * @param edge an edge without transfers
     * @return an edge holding the transfer, equal to the edge in the PFG,
     * if the pair had no transfer known to pass whatever this one passes;
     * otherwise {@code null}.
     */
    default @Nullable PointerFlowEdge uniteEdge(PointerFlowEdge edge, Transfer transfer) {
        throw new UnsupportedOperationException();
    }

    /**
     * Applies the action to each transfer of each out edge of this pointer,
     * in the order of {@link #getOutEdges()} and of
     * {@link PointerFlowEdge#forEachTransfer} per edge. The action must not
     * add or remove out edges of this pointer: whether the rest of the walk
     * sees such a change depends on the size of the out-edge store.
     */
    default void forEachOutTransfer(TransferAction action) {
        for (PointerFlowEdge edge : getOutEdges()) {
            Pointer target = edge.target();
            edge.forEachTransfer(transfer -> action.accept(edge, target, transfer));
        }
    }

    /**
     * An action on one transfer of an out edge.
     */
    @FunctionalInterface
    interface TransferAction {

        /**
         * @param edge     the edge, or {@code null} for an edge stored
         *                 without an edge object, whose transfer is
         *                 {@link pascal.taie.analysis.pta.core.solver.Identity}
         *                 or a {@link pascal.taie.analysis.pta.core.solver.TypeFilter}
         *                 (neither reads the edge)
         * @param target   the target of the edge
         * @param transfer the transfer
         */
        void accept(@Nullable PointerFlowEdge edge, Pointer target, Transfer transfer);
    }

    /**
     * Removes out edges of this pointer if they satisfy the filter.
     * <p>
     * <strong>Note:</strong> This method should not be called outside of
     * {@link pascal.taie.analysis.pta.plugin.Plugin#onPhaseFinish()},
     * otherwise it may break the monotonicity of pointer analysis.
     * The filter must not add or remove out edges of this pointer: what
     * becomes of them depends on the size of the out-edge store.
     * It must not be called with the option {@code pfg-cycle-collapse} on,
     * whose groups rest on edges that are never removed.
     * </p>
     */
    void removeEdgesIf(Predicate<PointerFlowEdge> filter);

    /**
     * @return out edges of this pointer in pointer flow graph.
     */
    Set<PointerFlowEdge> getOutEdges();

    /**
     * @return out degree of this pointer in pointer flow graph.
     */
    int getOutDegree();

    /**
     * Reads the out edge at a position of the order of {@link #getOutEdges()}
     * without allocating. Positions stay valid while no out edge is added
     * or removed.
     *
     * @param entry a position, {@code 0 <= entry < getOutDegree()}
     * @return the edge object of the entry, or {@code null} for an edge
     * stored without one (see {@link #addEdge(PointerFlowEdge, Transfer)}):
     * then {@link #outTargetAt} and {@link #outTransferAt} give its target
     * and its one transfer. The default supports no positional reads.
     */
    default @Nullable PointerFlowEdge outEdgeObjectAt(int entry) {
        throw new UnsupportedOperationException();
    }

    /**
     * @param entry a position, {@code 0 <= entry < getOutDegree()}
     * @return the target of the out edge at the position (see
     * {@link #outEdgeObjectAt})
     */
    default Pointer outTargetAt(int entry) {
        throw new UnsupportedOperationException();
    }

    /**
     * @param entry a position, {@code 0 <= entry < getOutDegree()}, whose
     *              edge {@link #outEdgeObjectAt} gives as {@code null}
     * @return the one transfer of the edge stored without an edge object at
     * the position
     */
    default Transfer outTransferAt(int entry) {
        throw new UnsupportedOperationException();
    }

    /**
     * Releases the state that only deduplicates new out edges, after the
     * solver has reached its fixed point. The out edges stay readable; a
     * pointer that releases such state refuses new out edges afterwards
     * with an {@link IllegalStateException}. The default keeps the state.
     */
    default void releaseEdgeDedup() {
    }

    /**
     * Drops the out edges of this pointer, after the solver has reached its
     * fixed point and released the dedup state
     * ({@link #releaseEdgeDedup()}). Afterwards {@link #getOutEdges()},
     * {@link #getOutDegree()}, {@link #forEachOutTransfer},
     * {@link #removeEdgesIf} and the addEdge methods throw an
     * {@link IllegalStateException} instead of seeing an empty graph. A
     * pointer created after the release has no out edges and refuses new
     * ones (the solver refuses new work). The default keeps the out edges.
     */
    default void releaseOutEdges() {
    }

    /**
     * @return the type of this pointer
     */
    Type getType();
}
