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
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.language.classes.JMethod;

/**
 * Object sensitivity with call-site contexts for the static calls of an
 * object-less context (hybrid object sensitivity).
 * <p>
 * An instance call is analysed under its receiver object, as
 * {@link KObjSelector} does. A static call inherits its caller's context, as
 * there, unless that context is empty: then its call site becomes the
 * context. Under plain object sensitivity every caller without a receiver
 * object (an entry, a class initializer, and every static method they call)
 * shares the one empty context, so a static helper called from two of them
 * merges the values both pass in; here each of these call sites keeps its own.
 * <p>
 * Only the first static call gets a call site. The static calls inside its
 * callee inherit that context, as every call of a caller with a context does,
 * so two of them that go to one helper still merge there, whatever k is.
 */
public final class KHybridSelector extends KLimitingSelector<Object> {

    public KHybridSelector(int k, int hk) {
        super(k, hk);
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        Context caller = callSite.getContext();
        return caller.getLength() == 0
                ? factory.append(caller, callSite.getCallSite(), limit) : caller;
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return factory.append(recv.getContext(), recv.getObject(), limit);
    }

    /**
     * The context of an instance call reads the receiver object alone.
     */
    @Override
    public boolean isInstanceContextCallSiteFree() {
        return true;
    }

    /**
     * The creation context of every body under limit 1 and heap limit 0: this
     * selector puts no callee under the empty context by the callee, a static
     * callee inherits a context that is not empty, and an instance callee's
     * context reads the receiver object alone.
     */
    @Override
    public @Nullable Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return lambdaCreationContext(creation);
    }
}
