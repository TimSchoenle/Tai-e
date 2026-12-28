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

import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.selector.KLimitingSelector;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.Set;

/**
 * Object contexts for the instance methods of a few classes of the fixtures
 * {@code pta/splits}, the call site for the static methods of another, the
 * empty context for every other method.
 */
public final class FewSelector extends KLimitingSelector<Object> {

    private static final Set<String> OBJECT = Set.of("Owners$Player", "Owners$Creature",
            "Makes$Player", "Makes$Creature");

    public FewSelector(int k, int hk) {
        super(k, hk);
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        return callee.getDeclaringClass().getName().equals("Callbacks")
                ? factory.append(callSite.getContext(), callSite.getCallSite(), limit)
                : getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        JClass declaring = callee.getDeclaringClass();
        return OBJECT.contains(declaring.getName())
                ? factory.append(recv.getContext(), recv.getObject(), limit) : getEmptyContext();
    }

    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return !OBJECT.contains(callee.getDeclaringClass().getName());
    }
}
