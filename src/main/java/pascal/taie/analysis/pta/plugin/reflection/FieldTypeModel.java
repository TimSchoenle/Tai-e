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
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JField;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * Option {@code reflection-field-types}: {@code Field.getType} called in a
 * class outside the JDK gives the Class object of the declared type of each
 * field that the reflection models know there (no premise, adds facts only).
 * Without it the call gives nothing, as the object of a field has no
 * contents, so a library that looks up the constants of an enum or makes an
 * array by the type of a field makes nothing. A type that is not in the
 * world gives the unknown class.
 * <p>
 * Left out, both open as before: the calls in the JDK, whose results meet in
 * few places that serve every caller, and {@code getParameterTypes} of a
 * method or constructor.
 */
public final class FieldTypeModel extends AnalysisModelPlugin {

    static final String OPTION = "reflection-field-types";

    private final MetaObjHelper helper;

    FieldTypeModel(Solver solver, MetaObjHelper helper) {
        super(solver);
        this.helper = helper;
    }

    @InvokeHandler(signature = "<java.lang.reflect.Field: java.lang.Class getType()>", argIndexes = {BASE})
    public void fieldType(Context context, Invoke invoke, PointsToSet fields) {
        Var result = invoke.getResult();
        if (result == null || isInJdk(invoke)) {
            return;
        }
        for (CSObj field : fields) {
            MemberObjs.forEachMember(context, invoke, field, member -> {
                if (member instanceof JField known) {
                    solver.addVarPointsTo(context, result, helper.getClassObjOf(known.getType()));
                }
            });
        }
    }

    private static boolean isInJdk(Invoke invoke) {
        return EncapsulatedFields.isJdk(invoke.getContainer().getDeclaringClass());
    }
}
