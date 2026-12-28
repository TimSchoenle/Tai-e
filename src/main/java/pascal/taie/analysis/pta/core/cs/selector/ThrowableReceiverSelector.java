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

import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

/**
 * The state every throwable inherits, apart per throwable (pta option
 * {@code throwable-receiver-contexts}): the instance methods that
 * {@code java.lang.Throwable} declares and the constructors of all throwables
 * are analysed under the receiver object, a context of one element. Without
 * it a selector that analyses them once gives every throwable the messages
 * and causes of all others.
 */
public final class ThrowableReceiverSelector extends SplittingSelector {

    private final ClassHierarchy hierarchy;

    private final JClass throwable;

    public ThrowableReceiverSelector(ContextSelector delegate) {
        super(delegate);
        this.hierarchy = World.get().getClassHierarchy();
        this.throwable = hierarchy.getJREClass(ClassNames.THROWABLE);
    }

    private boolean isCovered(JMethod callee) {
        return !callee.isStatic()
                && (callee.getDeclaringClass() == throwable
                || callee.isConstructor()
                && hierarchy.isSubclass(throwable, callee.getDeclaringClass()));
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return isCovered(callee)
                ? split(callee, factory.make(recv.getObject()))
                : delegate.selectContext(callSite, recv, callee);
    }

    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return !isCovered(callee) && delegate.isInstanceContextReceiverFree(callSite, callee);
    }
}
