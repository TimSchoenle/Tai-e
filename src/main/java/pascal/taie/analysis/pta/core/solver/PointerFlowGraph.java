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
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.util.collection.Views;
import pascal.taie.util.graph.Edge;
import pascal.taie.util.graph.Graph;

import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

/**
 * Represents pointer flow graph in context-sensitive pointer analysis.
 */
public class PointerFlowGraph implements Graph<Pointer> {

    private final CSManager csManager;

    /**
     * Whether a pair of pointers keeps the union of the transfers offered
     * for it (option {@code pfg-transfer-union}); else the first one wins
     * for the kinds other than {@link FlowKind#OTHER}.
     */
    private final boolean transferUnion;

    private final @Nullable TransferUnionVerifier verifier;

    /**
     * @param verifier gets every edge offered, null for none; only with
     *                 {@code transferUnion}
     */
    PointerFlowGraph(CSManager csManager, boolean transferUnion,
                     @Nullable TransferUnionVerifier verifier) {
        this.csManager = csManager;
        this.transferUnion = transferUnion;
        this.verifier = verifier;
    }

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
    public PointerFlowEdge addEdge(PointerFlowEdge edge) {
        return edge.source().addEdge(edge);
    }

    /**
     * Adds a pointer flow edge with a transfer, see
     * {@link Pointer#addEdge(PointerFlowEdge, Transfer)}.
     *
     * @return an edge holding the transfer if the transfer is new on the
     * edge in the PFG; otherwise {@code null}. The caller applies the
     * transfer to the whole points-to set of the source.
     */
    public @Nullable PointerFlowEdge addEdge(PointerFlowEdge edge, Transfer transfer) {
        return transferUnion ? unite(edge, transfer) : edge.source().addEdge(edge, transfer);
    }

    /**
     * {@link #addEdge(PointerFlowEdge, Transfer)} with the option
     * {@code pfg-transfer-union}.
     */
    private @Nullable PointerFlowEdge unite(PointerFlowEdge edge, Transfer transfer) {
        boolean other = edge.kind() == FlowKind.OTHER;
        boolean again = verifier != null && verifier.offered(edge, transfer);
        Pointer source = edge.source();
        if (edge instanceof OtherEdge) {
            // only edges of the kind OTHER and of its class join it
            return source.addEdge(edge, transfer);
        }
        // another edge of the kind OTHER would add its transfer to the edge
        // of its pair, covered or not, and without its kind
        PointerFlowEdge united = other ? null : source.addEdge(edge, transfer);
        if (united == null) {
            united = source.uniteEdge(edge, transfer);
            if (again && united != null) {
                verifier.united();
            }
        }
        return united;
    }

    @Override
    public Set<? extends Edge<Pointer>> getInEdgesOf(Pointer node) {
        throw new UnsupportedOperationException();
    }

    @Override
    public Set<PointerFlowEdge> getOutEdgesOf(Pointer pointer) {
        return pointer.getOutEdges();
    }

    public Stream<Pointer> pointers() {
        return csManager.pointers();
    }

    @Override
    public Set<Pointer> getPredsOf(Pointer node) {
        throw new UnsupportedOperationException();
    }

    @Override
    public Set<Pointer> getSuccsOf(Pointer node) {
        return Views.toMappedSet(node.getOutEdges(),
                PointerFlowEdge::target);
    }

    @Override
    public Set<Pointer> getNodes() {
        return pointers().collect(Collectors.toUnmodifiableSet());
    }
}
