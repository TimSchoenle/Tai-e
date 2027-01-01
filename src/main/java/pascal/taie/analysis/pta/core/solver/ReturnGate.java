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

import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;

/**
 * A plugin's hold on the return flow of some call edges (option
 * {@code reflection-getters-model-return}, s119 fx42): while
 * {@link #holds} answers true for a call site and callee, the solver adds
 * the call edge, analyses the callee and passes the arguments, but does not
 * connect the callee's return variables to the call's result. The plugin
 * gives the result itself. When it can no longer, it calls
 * {@link Solver#releaseReturns}, after which {@link #holds} must answer
 * false for that call site: the solver then connects the returns of the
 * edges the call site already has, and every later edge as usual.
 */
public interface ReturnGate {

    /**
     * @return whether the call edge from {@code site} into {@code callee}
     * leaves the callee's return out of the call's result
     */
    boolean holds(CSCallSite site, JMethod callee);

    /**
     * @return whether the call edges of {@code invoke} must stay stored
     * edges, outside call hubs, so that {@link Solver#releaseReturns} finds
     * them among the call site's edges
     */
    boolean covers(Invoke invoke);

    /**
     * Takes an edge into a field that is new in the pointer flow graph.
     */
    default void fieldEdgeAdded(PointerFlowEdge edge) {
    }

    /**
     * @return a gate that holds what {@code first} or {@code second} holds
     */
    static ReturnGate either(ReturnGate first, ReturnGate second) {
        return new ReturnGate() {
            @Override
            public boolean holds(CSCallSite site, JMethod callee) {
                return first.holds(site, callee) || second.holds(site, callee);
            }

            @Override
            public boolean covers(Invoke invoke) {
                return first.covers(invoke) || second.covers(invoke);
            }

            @Override
            public void fieldEdgeAdded(PointerFlowEdge edge) {
                first.fieldEdgeAdded(edge);
                second.fieldEdgeAdded(edge);
            }
        };
    }
}
