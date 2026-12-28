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

import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Binary;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.InstanceOf;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Monitor;
import pascal.taie.ir.stmt.Nop;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.ir.stmt.Unary;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ReferenceType;

import java.util.IdentityHashMap;
import java.util.Map;

/**
 * The methods no object leaves: they have a body, return no object, and only
 * read, compute and branch. They call nothing, allocate nothing, store
 * nothing and throw nothing explicitly, so a context would only split
 * variables whose objects flow nowhere else, at a cost for each receiver
 * object or call site.
 */
final class LeafMethods {

    private final Map<JMethod, Boolean> leaves = new IdentityHashMap<>();

    boolean isLeaf(JMethod method) {
        Boolean answer = leaves.get(method);
        if (answer == null) {
            answer = !method.isAbstract() && !method.isNative()
                    && !(method.getReturnType() instanceof ReferenceType)
                    && method.getIR().stmts().allMatch(LeafMethods::keepsObjects);
            leaves.put(method, answer);
        }
        return answer;
    }

    private static boolean keepsObjects(Stmt stmt) {
        return stmt instanceof Copy || stmt instanceof Cast
                || stmt instanceof LoadField || stmt instanceof LoadArray
                || stmt instanceof AssignLiteral
                || stmt instanceof Binary || stmt instanceof Unary
                || stmt instanceof InstanceOf
                || stmt instanceof If || stmt instanceof SwitchStmt
                || stmt instanceof Goto || stmt instanceof Nop
                || stmt instanceof Return
                || stmt instanceof Monitor || stmt instanceof Catch;
    }
}
