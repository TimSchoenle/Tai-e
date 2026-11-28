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

package pascal.taie.analysis.pta.plugin.reflection;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.OtherEdge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.EdgeSource;
import pascal.taie.analysis.pta.core.cs.element.SourcedEdge;
import pascal.taie.analysis.pta.core.solver.CallBlockProbe;
import pascal.taie.ir.exp.Var;


/**
 * Represents reflective call edges. The call sites and callees hold such an
 * edge as its call site, its callee and the one shared
 * {@link ReflectiveEdgeSource}, which rebuilds it: what else the edge has,
 * its {@link #getArgs() args}, follows from its call site.
 */
class ReflectiveCallEdge extends OtherEdge<CSCallSite, CSMethod>
        implements SourcedEdge, CallBlockProbe.Classified {

    @Override
    public CallBlockProbe.EdgeClass blockProbeClass() {
        return CallBlockProbe.EdgeClass.REFLECTIVE;
    }

    ReflectiveCallEdge(CSCallSite csCallSite, CSMethod callee) {
        super(csCallSite, callee);
    }

    /**
     * @return the variable pointing to the array argument of the reflective
     * call, which contains the arguments for the reflective target method,
     * i.e., args for constructor.newInstance(args)/method.invoke(o, args);
     * null for call edges from Class.newInstance() (see
     * {@link ReflectiveEdgeSource#argsOf}).
     */
    @Nullable Var getArgs() {
        return ReflectiveEdgeSource.argsOf(getCallSite().getCallSite());
    }

    @Override
    public EdgeSource getSource() {
        return ReflectiveEdgeSource.INSTANCE;
    }

    /**
     * @return true: Class.newInstance() rethrows what the constructor
     * throws. Method.invoke and Constructor.newInstance wrap it in an
     * InvocationTargetException, which is not modelled: the unwrapped
     * exception leaves the call site in its place, so a handler of the
     * wrapper's type does not receive it.
     */
    @Override
    public boolean propagatesExceptions() {
        return true;
    }
}
