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
import pascal.taie.analysis.pta.plugin.exception.ExceptionWrappingEdge;
import pascal.taie.ir.exp.Var;


/**
 * Represents reflective call edges. The call sites and callees hold such an
 * edge as its call site, its callee and one of the two shared
 * {@link ReflectiveEdgeSource}s, which rebuilds it: what else the edge has,
 * its {@link #getArgs() args}, follows from its call site.
 */
class ReflectiveCallEdge extends OtherEdge<CSCallSite, CSMethod>
        implements SourcedEdge, CallBlockProbe.Classified, ExceptionWrappingEdge {

    private final ReflectiveEdgeSource source;

    @Override
    public CallBlockProbe.EdgeClass blockProbeClass() {
        return CallBlockProbe.EdgeClass.REFLECTIVE;
    }

    ReflectiveCallEdge(CSCallSite csCallSite, CSMethod callee, ReflectiveEdgeSource source) {
        super(csCallSite, callee);
        this.source = source;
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
        return source;
    }

    /**
     * @return true for an edge of {@link ReflectiveEdgeSource#INSTANCE}:
     * Class.newInstance() rethrows what the constructor throws (and so does
     * every reflective edge without option {@code reflection-ite-wrap});
     * false for one of {@link ReflectiveEdgeSource#WRAPPING}: Method.invoke
     * and Constructor.newInstance throw an InvocationTargetException in its
     * place ({@link #exceptionWrapper()}).
     */
    @Override
    public boolean propagatesExceptions() {
        return source.propagatesExceptions();
    }

    @Override
    public @Nullable String exceptionWrapper() {
        return source.exceptionWrapper();
    }

    /**
     * @return whether {@code o} is a reflective call edge of the same
     * source from the same call site to the same callee
     */
    @Override
    public boolean equals(Object o) {
        return super.equals(o) && source == ((ReflectiveCallEdge) o).source;
    }

    /**
     * @return the {@link pascal.taie.analysis.graph.callgraph.Edge} hash
     * code ({@link ReflectiveEdgeSource#edgeHashCode}): edges equal by
     * {@link #equals} have equal sources
     */
    @Override
    public int hashCode() {
        return super.hashCode();
    }
}
