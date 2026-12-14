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

/**
 * A call edge whose call site may throw, in place of each exception that
 * the callee does not catch, a new object of a wrapper class that holds it
 * as its cause. Such an edge propagates no exception as it is
 * ({@link pascal.taie.analysis.pta.core.cs.element.CSMethod#propagatesExceptions});
 * {@link ExceptionAnalysis} throws one wrapper object per call site (and
 * its context) there once the callee does not catch an exception, and adds
 * every such exception to the field that the wrapper's constructor
 * {@code <init>(java.lang.Throwable)} stores its parameter in.
 */
public interface ExceptionWrappingEdge {

    /**
     * @return the name of the wrapper class, or null if the edge neither
     * wraps nor propagates exceptions in this way (the edge's
     * {@code propagatesExceptions} then decides alone).
     */
    @Nullable String exceptionWrapper();
}
