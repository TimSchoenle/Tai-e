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

package pascal.taie.analysis.pta.core.cs.selector;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.ContextFactory;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.heap.NewObj;

/**
 * K-limiting context selector.
 *
 * @param <T> type of context elements.
 */
abstract class KLimitingSelector<T> extends AbstractContextSelector<T> {

    /**
     * Limit of context length.
     */
    protected final int limit;

    /**
     * Limit of heap context length.
     */
    protected final int hLimit;

    /**
     * @param k  k-limit for method contexts.
     * @param hk k-limit for heap contexts.
     */
    KLimitingSelector(int k, int hk) {
        this.limit = k;
        this.hLimit = hk;
    }

    @Override
    protected Context selectNewObjContext(CSMethod method, NewObj obj) {
        return factory.makeLastK(method.getContext(), hLimit);
    }

    /**
     * What a subclass may answer in {@link #selectLambdaBodyContext}. The
     * subclass must override that itself, since only it knows the callees
     * that take no context of this factory: for each callee that it always
     * puts under the empty context (outside of its scope, an effect-free
     * leaf) it must answer null.
     *
     * @return the context of the one element {@code creation}, or null unless
     * limit 1 and heap limit 0 hold: only then does no context but a static
     * callee's read another one.
     */
    @Nullable
    protected final Context lambdaCreationContext(LambdaCreation creation) {
        if (limit != 1 || hLimit != 0) {
            return null;
        }
        // a context holds elements of any class, and no selector of this
        // package that limits its contexts reads them back as T
        @SuppressWarnings("unchecked")
        ContextFactory<Object> elements = (ContextFactory<Object>) factory;
        return elements.make((Object) creation);
    }
}
