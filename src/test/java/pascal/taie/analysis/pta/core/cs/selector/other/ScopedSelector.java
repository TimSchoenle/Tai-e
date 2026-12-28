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

package pascal.taie.analysis.pta.core.cs.selector.other;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.selector.KLimitingSelector;
import pascal.taie.language.classes.JMethod;

/**
 * Hybrid contexts for the methods outside the JRE only: an instance method
 * runs under its receiver, a static one under its caller's context or else
 * its call site, a lambda body under its creation. Every method of the JRE
 * runs under the empty context, so a small program stays small.
 */
public final class ScopedSelector extends KLimitingSelector<Object> {

    public ScopedSelector(int k, int hk) {
        super(k, hk);
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        if (!callee.isApplication()) {
            return getEmptyContext();
        }
        Context caller = callSite.getContext();
        return caller.getLength() == 0
                ? factory.append(caller, callSite.getCallSite(), limit) : caller;
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return callee.isApplication()
                ? factory.append(recv.getContext(), recv.getObject(), limit)
                : getEmptyContext();
    }

    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return !callee.isApplication();
    }

    @Override
    public @Nullable Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return callee.isApplication() ? lambdaCreationContext(creation) : null;
    }
}
