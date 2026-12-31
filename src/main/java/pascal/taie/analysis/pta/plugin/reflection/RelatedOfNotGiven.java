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

import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.stmt.Invoke;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * The object of a call left without its classes
 * ({@link MetaObjHelper#getClassNotGiven}) stands for the classes related to
 * them, too.
 */
public class RelatedOfNotGiven extends AnalysisModelPlugin {

    RelatedOfNotGiven(Solver solver) {
        super(solver);
    }

    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.Class getComponentType()>",
            "<java.lang.Class: java.lang.Class componentType()>",
            "<java.lang.Class: java.lang.Class getSuperclass()>",
            "<java.lang.Class: java.lang.Class getDeclaringClass()>",
            "<java.lang.Class: java.lang.Class getEnclosingClass()>",
            "<java.lang.Class: java.lang.Class getNestHost()>"}, argIndexes = {BASE})
    public void relatedClass(Context context, Invoke invoke, PointsToSet classes) {
        if (invoke.getResult() != null) {
            for (CSObj given : classes) {
                if (MetaObjHelper.isClassNotGiven(given.getObject())) {
                    solver.addVarPointsTo(context, invoke.getResult(), given.getObject());
                }
            }
        }
    }
}
