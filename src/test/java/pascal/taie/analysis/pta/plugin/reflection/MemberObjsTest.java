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

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link MemberObjs#isMemberObj}: true for a concrete member object and for
 * a lazy member placeholder, false for any other object.
 */
class MemberObjsTest {

    private static final Context EMPTY = new TrieContext.Factory<>().getEmptyContext();

    private static Invoke getDeclaredMethod;

    private static JClass lnA;

    @BeforeAll
    static void buildWorld() {
        Main.buildWorld("-cp", "src/test/resources/pta", "-cp", "src/test/resources/pta/reflsound",
                "-m", "LazyNamed");
        JClass main = World.get().getClassHierarchy().getClass("LazyNamed");
        getDeclaredMethod = main.getDeclaredMethod("methods").getIR().invokes(false)
                .filter(invoke -> invoke.getMethodRef().getName().equals("getDeclaredMethod"))
                .findFirst()
                .orElseThrow();
        lnA = World.get().getClassHierarchy().getClass("LnA");
    }

    @Test
    void aConcreteMemberObjectIsAMemberObject() {
        JMethod member = lnA.getDeclaredMethods().iterator().next();
        assertTrue(MemberObjs.isMemberObj(object(member, 0)));
    }

    @Test
    void aLazyMemberPlaceholderIsAMemberObject() {
        MemberSummary summary = new MemberSummary(getDeclaredMethod, EMPTY,
                (clazz, name) -> clazz.getDeclaredMethods().stream(), true, 0, s -> {
                    throw new AssertionError("the check makes no placeholder object");
                }, null);
        assertTrue(MemberObjs.isMemberObj(object(summary, 1)));
    }

    @Test
    void aPlainObjectIsNoMemberObject() {
        assertFalse(MemberObjs.isMemberObj(object(StringLiteral.get("a"), 2)));
    }

    private static CSObj object(Object allocation, int index) {
        return TestElements.object(new MockObj(() -> "member-obj-test", allocation,
                lnA.getType(), null, false), index);
    }
}
