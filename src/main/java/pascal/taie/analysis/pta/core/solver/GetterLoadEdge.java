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

import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;

/**
 * A pending call edge into a trivial instance field getter in the empty
 * context whose call reads the field at the call site (option
 * {@code getter-inlining}): when polled, the solver stores and announces the
 * equal plain {@link Edge} ({@link #plain()}) and passes no return value
 * along it. Only the work list holds this class.
 */
final class GetterLoadEdge extends Edge<CSCallSite, CSMethod> {

    GetterLoadEdge(CallKind kind, CSCallSite callSite, CSMethod callee) {
        super(kind, callSite, callee);
    }

    /**
     * @return the plain edge of the same kind, call site and callee
     */
    Edge<CSCallSite, CSMethod> plain() {
        return new Edge<>(getKind(), getCallSite(), getCallee());
    }
}
