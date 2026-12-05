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

package pascal.taie.analysis.pta.core.cs.context;

import pascal.taie.ir.stmt.Invoke;

/**
 * The creation of a lambda, as a context element: the invokedynamic that
 * creates the lambda objects and the context under which their captured
 * variables are read, which is the empty context if there are none. A
 * creation context consists of this one element; the lambda's body is
 * analysed under it with the pta option {@code lambda-creation-contexts}.
 *
 * @param site    the invokedynamic
 * @param context the context of the captured variables
 */
public record LambdaCreation(Invoke site, Context context) {

    /**
     * @return whether {@code context} is a creation context.
     */
    public static boolean isContext(Context context) {
        return context.getLength() == 1
                && context.getElementAt(0) instanceof LambdaCreation;
    }

    @Override
    public String toString() {
        return "creation " + site.getContainer() + "[" + site.getIndex() + "] in " + context;
    }
}
