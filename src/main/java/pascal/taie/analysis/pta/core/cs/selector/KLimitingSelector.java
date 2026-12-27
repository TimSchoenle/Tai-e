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
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.heap.Obj;

/**
 * K-limiting context selector.
 *
 * @param <T> type of context elements.
 */
public abstract class KLimitingSelector<T> extends AbstractContextSelector<T> {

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
    protected KLimitingSelector(int k, int hk) {
        this.limit = k;
        this.hLimit = hk;
    }

    @Override
    protected Context selectNewObjContext(CSMethod method, NewObj obj) {
        return factory.makeLastK(method.getContext(), hLimit);
    }

    /**
     * For {@link #isInstanceContextReceiverExact} of an object-context rule
     * whose instance context is {@code recv}'s heap context with its object
     * appended, cut to {@code limit} ({@code factory.append(recv.getContext(),
     * recv.getObject(), limit)}): whether that context is not empty and holds
     * all of {@code recv}, and no other CS object gets it. That holds when
     * every CS object of the abstract object has a heap context of at most
     * {@code limit - 1} elements, so nothing is cut from it, and a CS object
     * with the same context has the same object and heap context:
     * <ul>
     * <li>for an allocation-site object ({@link NewObj}) when the heap limit
     * is below the method limit: the solver makes its CS objects only at its
     * allocation, with a heap context this selector selects, of at most
     * {@code hLimit} elements (a subclass that overrides
     * {@link #selectHeapContext} must keep that bound); the plugins make CS
     * objects of mock objects only;</li>
     * <li>for an entry object (a {@link MockObj} of
     * {@link Descriptor#ENTRY_DESC}: an entry point's receiver, parameter,
     * field or element object): the solver makes its CS objects only for
     * the entry points, under the empty context.</li>
     * </ul>
     *
     * @param recv the receiver object
     * @return whether the object context of {@code recv} is {@code recv}
     * whole
     */
    protected final boolean isReceiverWholeInContext(CSObj recv) {
        if (limit < 1) {
            return false;
        }
        Obj obj = recv.getObject();
        if (obj instanceof NewObj) {
            return hLimit <= limit - 1 && recv.getContext().getLength() <= limit - 1;
        }
        return obj instanceof MockObj mock
                && Descriptor.ENTRY_DESC.equals(mock.getDescriptor())
                && recv.getContext().getLength() == 0;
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
