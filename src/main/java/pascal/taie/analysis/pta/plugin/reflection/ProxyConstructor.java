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

package pascal.taie.analysis.pta.plugin.reflection;

import pascal.taie.ir.IR;
import pascal.taie.ir.IRBuildHelper;
import pascal.taie.ir.exp.InvokeSpecial;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.MethodBody;

import java.util.List;

/**
 * The body of the constructor of a proxy class ({@link ProxyClasses}): it
 * hands the handler to the constructor of {@code Proxy}.
 *
 * @param above the constructor of {@code Proxy}
 */
record ProxyConstructor(JMethod above) implements MethodBody {

    @Override
    public IR build(JMethod container) {
        IRBuildHelper helper = new IRBuildHelper(container);
        return helper.build(List.of(
                new Invoke(container, new InvokeSpecial(above.getRef(),
                        helper.getThisVar(), List.of(helper.getParam(0)))),
                helper.newReturn()));
    }
}
