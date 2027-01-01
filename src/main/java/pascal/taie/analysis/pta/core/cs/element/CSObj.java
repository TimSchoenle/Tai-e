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

package pascal.taie.analysis.pta.core.cs.element;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.util.Indexable;

/**
 * Represents context-sensitive objects.
 */
public class CSObj extends AbstractCSElement implements Indexable {

    private final Obj obj;

    private final int index;

    /**
     * The array index pointer of this object in the manager that made this
     * object, once it was asked for: array loads ask for it again and again.
     */
    private @Nullable ArrayIndex arrayIndex;

    CSObj(Obj obj, Context context, int index) {
        super(context);
        this.obj = obj;
        this.index = index;
    }

    /**
     * @return the abstract object (without context).
     */
    public Obj getObject() {
        return obj;
    }

    /**
     * @return the array index pointer of this object, null before the first
     * time it was asked for
     */
    @Nullable ArrayIndex getArrayIndex() {
        return arrayIndex;
    }

    void setArrayIndex(ArrayIndex arrayIndex) {
        this.arrayIndex = arrayIndex;
    }

    @Override
    public int getIndex() {
        return index;
    }

    @Override
    public String toString() {
        return context + ":" + obj;
    }
}
