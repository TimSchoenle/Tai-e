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
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Reflections;
import pascal.taie.util.collection.Sets;

import java.util.Comparator;
import java.util.List;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

class MethodLookupMemoTest {

    private static JClass lnA;

    private static JClass object;

    /**
     * The first classes of the world by name, interfaces and the JDK included.
     */
    private static List<JClass> classes;

    @BeforeAll
    static void buildWorld() {
        Main.buildWorld("-cp", "src/test/resources/pta", "-cp", "src/test/resources/pta/reflsound",
                "-m", "LazyNamed");
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        lnA = hierarchy.getClass("LnA");
        object = hierarchy.getJREClass("java.lang.Object");
        classes = hierarchy.allClasses()
                .sorted(Comparator.comparing(JClass::getName))
                .limit(300)
                .toList();
    }

    /**
     * The answer without the memo, as {@code InferenceModel.methods} gives it.
     */
    private static List<JMethod> walk(boolean declared, JClass clazz, String name) {
        return (declared ? Reflections.getDeclaredMethods(clazz, name)
                : Reflections.getMethods(clazz, name)).toList();
    }

    /**
     * The getMethod answer from {@link Reflections#getMethods(JClass)}, which walks the
     * supertypes on every call instead of reading the per-class index the memo reads
     * (constructors and static initializers are filtered there; not for those names).
     */
    private static List<JMethod> publicWalk(JClass clazz, String name) {
        return Reflections.getMethods(clazz).filter(m -> m.getName().equals(name)).toList();
    }

    /**
     * The names of the methods {@code clazz} declares, each once.
     */
    private static Set<String> declaredNames(JClass clazz) {
        Set<String> names = Sets.newSet();
        clazz.getDeclaredMethods().forEach(m -> names.add(m.getName()));
        return names;
    }

    @Test
    void answersAsTheWalkForEveryNameOfEveryClass() {
        MethodLookupMemo memo = new MethodLookupMemo();
        for (JClass clazz : classes) {
            Set<String> names = declaredNames(clazz);
            Reflections.getMethods(clazz).forEach(m -> names.add(m.getName()));
            names.add("<init>");
            names.add("absent$name");
            for (String name : names) {
                for (boolean declared : new boolean[]{true, false}) {
                    List<JMethod> answer = memo.get(declared, clazz, name);
                    assertEquals(walk(declared, clazz, name), answer, () -> clazz + "." + name);
                    assertSame(answer, memo.get(declared, clazz, name));
                }
                if (!name.equals("<init>") && !name.equals("<clinit>")) {
                    assertEquals(publicWalk(clazz, name), memo.get(false, clazz, name),
                            () -> clazz + "." + name);
                }
            }
        }
    }

    @Test
    void absentNamesStoreNothing() {
        MethodLookupMemo memo = new MethodLookupMemo();
        for (JClass clazz : classes) {
            for (int i = 0; i < 200; ++i) {
                assertTrue(memo.get(false, clazz, "absent" + i).isEmpty());
            }
        }
        // getMethod answers come from the index Reflections keeps, which stores the
        // public method names only; nothing is stored here for them
        assertEquals(0, memo.storedNames());
        int expected = 0;
        for (JClass clazz : classes) {
            for (int i = 0; i < 200; ++i) {
                assertTrue(memo.get(true, clazz, "absent" + i).isEmpty());
            }
            expected += declaredNames(clazz).size();
            assertEquals(expected, memo.storedNames(), clazz::toString);
        }
        assertTrue(expected > 0);
    }

    @Test
    void keepsOverloadsInDeclarationOrder() {
        MethodLookupMemo memo = new MethodLookupMemo();
        // Object declares wait() and its overloads, LnA inherits them as public methods
        List<JMethod> declaredWaits = walk(true, object, "wait");
        assertTrue(declaredWaits.size() > 1, declaredWaits::toString);
        assertEquals(declaredWaits, memo.get(true, object, "wait"));
        List<JMethod> inheritedWaits = walk(false, lnA, "wait");
        assertTrue(inheritedWaits.size() > 1, inheritedWaits::toString);
        assertEquals(inheritedWaits, memo.get(false, lnA, "wait"));
    }

    @Test
    void keepsGetMethodAndGetDeclaredMethodApart() {
        MethodLookupMemo memo = new MethodLookupMemo();
        // LnA inherits hashCode from Object: getMethod finds it, getDeclaredMethod does not
        List<JMethod> declared = memo.get(true, lnA, "hashCode");
        List<JMethod> inherited = memo.get(false, lnA, "hashCode");
        assertTrue(declared.isEmpty(), declared::toString);
        assertFalse(inherited.isEmpty());
        assertEquals(walk(false, lnA, "hashCode"), inherited);
        assertFalse(walk(true, lnA, "a").isEmpty());
        assertEquals(walk(true, lnA, "a"), memo.get(true, lnA, "a"));
    }
}
