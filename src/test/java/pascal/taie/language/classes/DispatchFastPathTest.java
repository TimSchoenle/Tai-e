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

package pascal.taie.language.classes;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.frontend.java.classes.PhantomClassBuilder;
import pascal.taie.frontend.java.classes.PhantomClassSource;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.type.VoidType;

import java.util.ArrayList;
import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The cache of option {@code perf-dispatch-fastpath}: it answers only the pair it was given, by identity, never
 * differently from what it was given, and nothing after a clear; the hierarchy fills it with its answers and
 * clears it wherever it drops them.
 */
class DispatchFastPathTest {

    @BeforeAll
    static void buildWorld() {
        Main.buildWorld("-cp", "src/test/resources/world", "--input-classes", "Hierarchy");
    }

    private static JClass worldClass(String name) {
        JClass c = World.get().getClassHierarchy().getClass(name);
        assertNotNull(c, name);
        return c;
    }

    private static MethodRef ref(JClass declaringClass, String name) {
        return MethodRef.get(declaringClass, name, List.of(), VoidType.VOID, false);
    }

    @Test
    void answersOnlyThePairByIdentityUntilCleared() {
        JClass c = worldClass("C");
        JClass d = worldClass("D");
        MethodRef bar = ref(c, "bar");
        MethodRef equalBar = ref(c, "bar");
        assertEquals(bar, equalBar);
        assertNotSame(bar, equalBar);
        Object answer = new Object();
        DispatchFastPath fastPath = new DispatchFastPath();
        assertNull(fastPath.get(c, bar));
        fastPath.put(c, bar, answer);
        assertSame(answer, fastPath.get(c, bar));
        assertNull(fastPath.get(d, bar), "another receiver class");
        assertNull(fastPath.get(c, equalBar), "an equal reference of another instance");
        fastPath.clear();
        assertNull(fastPath.get(c, bar), "cleared");
        Object next = new Object();
        fastPath.put(c, bar, next);
        assertSame(next, fastPath.get(c, bar), "filled again after the clear");
    }

    /**
     * More pairs than slots: each lookup misses or gives the last answer put for its own pair.
     */
    @Test
    void neverAnswersAnotherPair() {
        List<JClass> classes = World.get().getClassHierarchy().allClasses().toList();
        List<MethodRef> refs = new ArrayList<>();
        int perClass = 2 * (1 << DispatchFastPath.BITS) / classes.size() + 1;
        for (int i = 0; i < perClass; i++) {
            refs.add(ref(classes.get(i % classes.size()), "m" + i));
        }
        DispatchFastPath fastPath = new DispatchFastPath();
        Object[][] answers = new Object[classes.size()][refs.size()];
        for (int i = 0; i < classes.size(); i++) {
            for (int j = 0; j < refs.size(); j++) {
                answers[i][j] = new Object();
                fastPath.put(classes.get(i), refs.get(j), answers[i][j]);
            }
        }
        int hits = 0;
        int misses = 0;
        for (int i = 0; i < classes.size(); i++) {
            for (int j = 0; j < refs.size(); j++) {
                Object got = fastPath.get(classes.get(i), refs.get(j));
                if (got == null) {
                    misses++;
                } else {
                    assertSame(answers[i][j], got, classes.get(i) + " " + refs.get(j));
                    hits++;
                }
            }
        }
        assertTrue(hits > 0 && misses > 0, "hits " + hits + ", misses " + misses);
    }

    @Test
    void hierarchyChangeClearsIt() {
        JClass c = worldClass("C");
        MethodRef bar = ref(c, "bar");
        ClassHierarchyImpl hierarchy = new ClassHierarchyImpl();
        assertNull(hierarchy.dispatchFastPath(), "off by default");
        hierarchy.setDispatchFastPath(true);
        DispatchFastPath fastPath = hierarchy.dispatchFastPath();
        assertNotNull(fastPath);
        JMethod target = hierarchy.dispatch(c, bar);
        assertNotNull(target);
        assertSame(target, fastPath.get(c, bar), "a dispatch fills it");

        String name = "DispatchFastPathTest$Added";
        JClass added = new JClass(World.get().getClassHierarchy().getBootstrapClassLoader(), name, (String) null);
        new PhantomClassBuilder(World.get().getTypeSystem(), new PhantomClassSource(name, true)).build(added);
        hierarchy.addClass(added);
        assertNull(fastPath.get(c, bar), "addClass clears it");

        assertSame(target, hierarchy.dispatch(c, bar));
        hierarchy.setDefaultClassLoader(World.get().getClassHierarchy().getDefaultClassLoader());
        assertNull(fastPath.get(c, bar), "setDefaultClassLoader clears it");

        assertSame(target, hierarchy.dispatch(c, bar));
        hierarchy.setBootstrapClassLoader(World.get().getClassHierarchy().getBootstrapClassLoader());
        assertNull(fastPath.get(c, bar), "setBootstrapClassLoader clears it");

        assertSame(target, hierarchy.dispatch(c, bar));
        hierarchy.setDispatchFastPath(false);
        assertNull(hierarchy.dispatchFastPath(), "turned off");
        assertSame(target, hierarchy.dispatch(c, bar));
    }
}
