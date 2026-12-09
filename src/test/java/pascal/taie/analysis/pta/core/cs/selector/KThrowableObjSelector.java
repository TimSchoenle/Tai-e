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

import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.classes.JMethod;

import java.util.Set;

/**
 * A test selector, option value {@code cs:1-throwableObj}: the instance
 * methods declared in {@link #SCOPED} take the context of {@code cs:1-obj}
 * (their receiver object), every other method the empty context, as under
 * {@code cs:ci}. It gives a call of {@code getCause()} the per-receiver
 * precision of {@code cs:1-obj} without that selector's cost on the whole
 * JDK, which a test with {@code only-app:false} cannot afford.
 */
public class KThrowableObjSelector extends KLimitingSelector<Obj> {

    /**
     * The classes whose instance methods are analysed per receiver.
     */
    private static final Set<String> SCOPED = Set.of(
            "java.lang.Throwable", "java.lang.reflect.InvocationTargetException");

    public KThrowableObjSelector(int k, int hk) {
        super(k, hk);
    }

    private static boolean isScoped(JMethod method) {
        return SCOPED.contains(method.getDeclaringClass().getName());
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        return getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return isScoped(callee)
                ? factory.append(recv.getContext(), recv.getObject(), limit)
                : getEmptyContext();
    }

    @Override
    public boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                  JMethod callee) {
        return isScoped(callee) && isReceiverWholeInContext(recv);
    }
}
