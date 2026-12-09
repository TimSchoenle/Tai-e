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
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.classes.JMethod;

import java.util.Set;

/**
 * Contexts like the consumer's scope hybrid selector (option
 * {@code cs:k-scopeLike}) for the fixture {@code getterinline}: object
 * contexts (hybrid: a static callee inherits its caller's context, or takes
 * its call site out of an empty one) for the methods of the scoped classes,
 * call-site contexts for those of class {@code Cell}, the empty context for
 * every other method; heap contexts for the objects allocated in methods of
 * either, the empty one for all others.
 */
public class KScopeLikeSelector extends KLimitingSelector<Object> {

    private static final Set<String> SCOPED = Set.of("GinMain", "Use", "Box", "Base", "Sub1",
            "Sub2", "Ignored", "Ent", "GinA", "GinB", "GinC", "GinD");

    private static final String FURTHER = "Cell";

    private enum Kind {
        SCOPED, FURTHER, EMPTY
    }

    public KScopeLikeSelector(int k, int hk) {
        super(k, hk);
    }

    private static Kind kindOf(JMethod method) {
        String owner = method.getDeclaringClass().getName();
        if (SCOPED.contains(owner)) {
            return Kind.SCOPED;
        }
        return owner.equals(FURTHER) ? Kind.FURTHER : Kind.EMPTY;
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        return switch (kindOf(callee)) {
            case SCOPED -> callSite.getContext().getLength() == 0
                    ? factory.append(callSite.getContext(), callSite.getCallSite(), limit)
                    : callSite.getContext();
            case FURTHER -> factory.append(callSite.getContext(), callSite.getCallSite(), limit);
            case EMPTY -> getEmptyContext();
        };
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return switch (kindOf(callee)) {
            case SCOPED -> factory.append(recv.getContext(), recv.getObject(), limit);
            case FURTHER -> factory.append(callSite.getContext(), callSite.getCallSite(), limit);
            case EMPTY -> getEmptyContext();
        };
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        return obj.getContainerMethod().filter(m -> kindOf(m) != Kind.EMPTY).isPresent()
                ? super.selectHeapContext(method, obj)
                : getEmptyContext();
    }

    @Override
    public boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                  JMethod callee) {
        return switch (kindOf(callee)) {
            case SCOPED -> isReceiverWholeInContext(recv);
            case FURTHER, EMPTY -> false;
        };
    }
}
