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
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.classes.JMethod;

import java.util.function.Predicate;

/**
 * Selective context selector which applies context sensitivity
 * for part of methods and objects.
 */
class SelectiveSelector implements ContextSelector {

    /**
     * Delegate context selector.
     */
    private final ContextSelector delegate;

    /**
     * Predicate for whether a method should be analyzed with context sensitivity.
     */
    private final Predicate<JMethod> isCSMethod;

    /**
     * Predicate for whether an object should be analyzed with context sensitivity.
     */
    private final Predicate<Obj> isCSObj;

    SelectiveSelector(ContextSelector delegate,
                      Predicate<JMethod> isCSMethod, Predicate<Obj> isCSObj) {
        this.delegate = delegate;
        this.isCSMethod = isCSMethod;
        this.isCSObj = isCSObj;
    }

    @Override
    public Context getEmptyContext() {
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        return isCSMethod.test(callee) ?
                delegate.selectContext(callSite, callee) :
                delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return isCSMethod.test(callee) ?
                delegate.selectContext(callSite, recv, callee) :
                delegate.getEmptyContext();
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        return isCSObj.test(obj) ?
                delegate.selectHeapContext(method, obj) :
                delegate.getEmptyContext();
    }

    /**
     * The choice between the delegate and the empty context reads only the
     * callee, so the call site matters exactly when it does to the delegate.
     */
    @Override
    public boolean isInstanceContextCallSiteFree() {
        return delegate.isInstanceContextCallSiteFree();
    }

    /**
     * A callee outside the context-sensitive methods gets the empty context
     * for every receiver object; any other callee's context is the
     * delegate's.
     */
    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return !isCSMethod.test(callee)
                || delegate.isInstanceContextReceiverFree(callSite, callee);
    }

    /**
     * A callee outside the context-sensitive methods gets the empty context;
     * any other callee's context is the delegate's, and a heap context is the
     * delegate's or the empty one, both within the delegate's heap limit.
     */
    @Override
    public boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                  JMethod callee) {
        return isCSMethod.test(callee)
                && delegate.isInstanceContextReceiverExact(callSite, recv, callee);
    }

    /**
     * A body outside the context-sensitive methods stays under the empty
     * context; any other body's context is the delegate's.
     */
    @Nullable
    @Override
    public Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return isCSMethod.test(callee)
                ? delegate.selectLambdaBodyContext(creation, callee)
                : null;
    }
}
