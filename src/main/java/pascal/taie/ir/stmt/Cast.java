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

package pascal.taie.ir.stmt;

import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.Var;

/**
 * Representation of cast statement, e.g., a = (T) b.
 */
public class Cast extends AssignStmt<Var, CastExp> {

    /**
     * Whether no instruction of the program makes this cast.
     */
    private final boolean inserted;

    public Cast(Var lvalue, CastExp rvalue) {
        this(lvalue, rvalue, false);
    }

    public Cast(Var lvalue, CastExp rvalue, boolean inserted) {
        super(lvalue, rvalue);
        this.inserted = inserted;
    }

    /**
     * @return {@code true} if no instruction of the program makes this cast:
     * a frontend added it where the type it inferred for a variable does not
     * fit the use of the variable, or a model of a method uses it to filter
     * objects. A run does not make the cast, so it lets every value through.
     */
    public boolean isInserted() {
        return inserted;
    }

    @Override
    public <T> T accept(StmtVisitor<T> visitor) {
        return visitor.visit(this);
    }
}
