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
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.EdgeSource;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.util.Hashes;

/**
 * The source of every {@link ReflectiveCallEdge}: such an edge carries
 * nothing beyond its call site and callee, as its {@link #argsOf args}
 * follow from its call site, and how the exceptions of its callee leave the
 * call site, which this source tells. Two instances for all, so the call
 * sites and callees hold a reflective call edge as its callee, respectively
 * call site, and a reference to its source.
 */
final class ReflectiveEdgeSource implements EdgeSource {

    /**
     * The name of the class whose new object {@code Method.invoke} and
     * {@code Constructor.newInstance} throw in place of each throwable of
     * their target (JDK 25 {@code DirectMethodHandleAccessor#invoke},
     * {@code DirectConstructorHandleAccessor#newInstance}: a handler of
     * {@code Throwable} around the target call throws
     * {@code new InvocationTargetException(t)}).
     */
    static final String INVOCATION_TARGET_EXCEPTION =
            "java.lang.reflect.InvocationTargetException";

    /**
     * The source of the edges whose call site rethrows what the callee does
     * not catch: {@code Class.newInstance()} (its JDK 25 body throws the
     * target exception of the InvocationTargetException it catches, by
     * {@code Unsafe.throwException}), and every reflective edge without
     * option {@code reflection-ite-wrap}.
     */
    static final ReflectiveEdgeSource INSTANCE = new ReflectiveEdgeSource(false);

    /**
     * The source of the edges of {@code Method.invoke} and
     * {@code Constructor.newInstance} under option {@code reflection-ite-wrap}:
     * their call site throws an InvocationTargetException holding what the
     * callee does not catch, never that exception itself.
     */
    static final ReflectiveEdgeSource WRAPPING = new ReflectiveEdgeSource(true);

    private final boolean wraps;

    private ReflectiveEdgeSource(boolean wraps) {
        this.wraps = wraps;
    }

    /**
     * @return the name of the wrapper class of the exceptions of the edges
     * of this source, null if their call site rethrows them
     */
    @Nullable String exceptionWrapper() {
        return wraps ? INVOCATION_TARGET_EXCEPTION : null;
    }

    /**
     * @return the array argument of a reflective call site, which holds the
     * arguments for the reflective target method: the last argument of the
     * invocation, as {@code Constructor.newInstance(Object[])} has it at
     * index 0 and {@code Method.invoke(Object, Object[])} at index 1; null
     * for {@code Class.newInstance()}, which has no argument.
     */
    static @Nullable Var argsOf(Invoke callSite) {
        InvokeExp exp = callSite.getInvokeExp();
        int count = exp.getArgCount();
        return count == 0 ? null : exp.getArg(count - 1);
    }

    @Override
    public Edge<CSCallSite, CSMethod> edge(CSCallSite callSite, CSMethod callee) {
        return new ReflectiveCallEdge(callSite, callee, this);
    }

    /**
     * @return the hash code of {@code edge(callSite, callee)}: the
     * {@link Edge} hash code of an {@link CallKind#OTHER} edge from
     * {@code callSite} to {@code callee}, as {@link ReflectiveCallEdge}
     * keeps it (its equality adds the source).
     */
    @Override
    public int edgeHashCode(CSCallSite callSite, CSMethod callee) {
        return Hashes.hash(CallKind.OTHER, callSite, callee);
    }

    /**
     * @return whether the call site of every edge of this source rethrows
     * what the callee does not catch: true for {@link #INSTANCE}, false for
     * {@link #WRAPPING}, whose exceptions leave the call site wrapped
     * ({@link ReflectiveCallEdge#propagatesExceptions}).
     */
    @Override
    public boolean propagatesExceptions() {
        return !wraps;
    }

    @Override
    public String toString() {
        return wraps ? "ReflectiveEdgeSource(wrapping)" : "ReflectiveEdgeSource";
    }
}
