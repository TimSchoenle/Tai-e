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
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Reflections;

import java.util.ArrayList;
import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

class MethodLookupMemoTest {

    private static JClass lnA;

    @BeforeAll
    static void buildWorld() {
        Main.buildWorld("-cp", "src/test/resources/pta", "-cp", "src/test/resources/pta/reflsound",
                "-m", "LazyNamed");
        lnA = World.get().getClassHierarchy().getClass("LnA");
    }

    /**
     * The uncached answer, as {@code InferenceModel.methods} gives it.
     */
    private static List<JMethod> walk(boolean declared, JClass clazz, String name) {
        return (declared ? Reflections.getDeclaredMethods(clazz, name)
                : Reflections.getMethods(clazz, name)).toList();
    }

    @Test
    void looksUpEachKeyOnce() {
        List<String> calls = new ArrayList<>();
        MethodLookupMemo<JMethod> memo = new MethodLookupMemo<>((declared, clazz, name) -> {
            calls.add(declared + " " + clazz.getName() + " " + name);
            return walk(declared, clazz, name);
        });
        // LnA declares a(); Object's public wait overloads are inherited, in their order
        assertFalse(walk(true, lnA, "a").isEmpty());
        assertTrue(walk(false, lnA, "wait").size() > 1);
        for (int i = 0; i < 3; ++i) {
            assertEquals(walk(true, lnA, "a"), memo.get(true, lnA, "a"));
            assertEquals(walk(false, lnA, "wait"), memo.get(false, lnA, "wait"));
            assertEquals(walk(true, lnA, "b"), memo.get(true, lnA, "b"));
        }
        assertEquals(List.of("true LnA a", "false LnA wait", "true LnA b"), calls);
        assertSame(memo.get(true, lnA, "a"), memo.get(true, lnA, "a"));
    }

    @Test
    void keepsGetMethodAndGetDeclaredMethodApart() {
        List<String> calls = new ArrayList<>();
        MethodLookupMemo<JMethod> memo = new MethodLookupMemo<>((declared, clazz, name) -> {
            calls.add(declared + " " + name);
            return walk(declared, clazz, name);
        });
        // LnA inherits hashCode from Object: getMethod finds it, getDeclaredMethod does not
        List<JMethod> declared = memo.get(true, lnA, "hashCode");
        List<JMethod> inherited = memo.get(false, lnA, "hashCode");
        assertTrue(declared.isEmpty(), declared::toString);
        assertFalse(inherited.isEmpty());
        assertEquals(walk(false, lnA, "hashCode"), inherited);
        assertEquals(List.of(), memo.get(true, lnA, "hashCode"));
        assertEquals(List.of("true hashCode", "false hashCode"), calls);
    }
}
