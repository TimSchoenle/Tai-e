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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.VoidType;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * {@link ReceiverTargets#remapKnown} and {@link ReceiverTargets#sortKnown}:
 * a variable that joins a grouping with its keys in other slots keeps the
 * keys of its known slots, and its known slots are ascending and distinct
 * again after the sort. The tables: every target is found by reference and
 * by its declaring class, in the order of addition, across their growth.
 */
class ReceiverTargetsTest {

    private static final String[] CLASS_NAMES = {
            "C", "D", "E", "F", "G", "H", "I", "II", "III", "IIII"};

    private static JClass declaringClass;

    @BeforeAll
    static void buildWorld() {
        Main.buildWorld("-cp", "src/test/resources/world", "--input-classes", "Hierarchy");
        declaringClass = jclass("C");
    }

    private static JClass jclass(String name) {
        JClass c = World.get().getClassHierarchy().getClass(name);
        assertNotNull(c, name);
        return c;
    }

    private static MethodRef ref(String name) {
        return ref(declaringClass, name);
    }

    private static MethodRef ref(JClass c, String name) {
        return MethodRef.get(c, name, List.of(), VoidType.VOID, false);
    }

    /**
     * @return the grouping of {@code objs} by their first letter
     */
    private static ReceiverGroups<String, String> group(String... objs) {
        return ReceiverGroups.group(List.of(objs), o -> o.substring(0, 1));
    }

    private static int[] known(ReceiverTargets.Target target) {
        return Arrays.copyOf(target.knownSlots(), target.knownCount());
    }

    /**
     * The old grouping has the keys b, a, c in slots 0, 1, 2; the joined one
     * a, c, d, b in slots 0, 1, 2, 3. A known slot keeps its key, slots added
     * unordered after the remap (the new key d, a repeated slot) are allowed,
     * and the sort makes each list ascending and distinct.
     */
    @Test
    void remapKeepsTheKeysOfTheKnownSlotsAndSortRestoresTheOrder() {
        ReceiverGroups<String, String> from = group("b1", "a1", "c1");
        ReceiverGroups<String, String> to = group("a1", "c1", "d1", "b1", "a2");
        ReceiverTargets targets = new ReceiverTargets();
        ReceiverTargets.Target bc = targets.add(ref("bc"));
        bc.addKnown(from.slotOf("b"));
        bc.addKnown(from.slotOf("c"));
        ReceiverTargets.Target a = targets.add(ref("a"));
        a.addKnown(from.slotOf("a"));
        ReceiverTargets.Target none = targets.add(ref("none"));

        targets.remapKnown(from, to);

        assertArrayEquals(new int[]{to.slotOf("b"), to.slotOf("c")}, known(bc));
        assertArrayEquals(new int[]{to.slotOf("a")}, known(a));
        assertArrayEquals(new int[]{}, known(none));

        // the new type d of the difference, below b's slot 3
        bc.addKnown(to.slotOf("d"));
        // a's slot 0 again after a higher one
        a.addKnown(to.slotOf("b"));
        a.addKnown(to.slotOf("a"));
        targets.sortKnown();

        assertArrayEquals(new int[]{1, 2, 3}, known(bc));
        assertArrayEquals(new int[]{0, 3}, known(a));
        assertArrayEquals(new int[]{}, known(none));
        // ordered again
        assertThrows(IllegalStateException.class, () -> bc.addKnown(0));
    }

    /**
     * A known slot whose key the new grouping lacks would lose that key's
     * receivers: the remap refuses it.
     */
    @Test
    void remapRefusesAKeyMissingFromTheNewGrouping() {
        ReceiverGroups<String, String> from = group("a1", "b1");
        ReceiverGroups<String, String> to = group("a1", "c1");
        ReceiverTargets targets = new ReceiverTargets();
        targets.add(ref("b")).addKnown(from.slotOf("b"));
        assertThrows(IllegalStateException.class, () -> targets.remapKnown(from, to));
    }

    /**
     * Without a remap, a slot below the last one is refused; the last slot
     * again is dropped.
     */
    @Test
    void orderedListRefusesALowerSlot() {
        ReceiverTargets targets = new ReceiverTargets();
        ReceiverTargets.Target target = targets.add(ref("t"));
        target.addKnown(2);
        target.addKnown(2);
        assertArrayEquals(new int[]{2}, known(target));
        assertThrows(IllegalStateException.class, () -> target.addKnown(1));
        target.addDelta(7, 3);
        target.addDelta(7, 3);
        assertEquals(1, target.deltaCount(7));
        assertThrows(IllegalStateException.class, () -> target.addDelta(7, 1));
        // a new event drops the delta slots of the old one
        target.addDelta(8, 0);
        assertEquals(1, target.deltaCount(8));
        assertEquals(0, target.deltaCount(7));
        assertEquals(0, target.deltaSlots()[0]);
    }

    /**
     * 200 targets over ten declaring classes, past several growths of both
     * tables: each is found by its reference, each class lists its own
     * targets in the order of addition, a class without targets lists none,
     * and a second addition is refused.
     */
    @Test
    void tablesFindEveryTargetByReferenceAndByClassInAdditionOrder() {
        ReceiverTargets targets = new ReceiverTargets();
        Map<JClass, List<ReceiverTargets.Target>> byClass = new LinkedHashMap<>();
        List<ReceiverTargets.Target> all = new ArrayList<>();
        for (int i = 0; i < 200; ++i) {
            JClass c = jclass(CLASS_NAMES[(i * 7) % CLASS_NAMES.length]);
            ReceiverTargets.Target target = targets.add(ref(c, "m" + i));
            byClass.computeIfAbsent(c, k -> new ArrayList<>()).add(target);
            all.add(target);
        }
        for (ReceiverTargets.Target target : all) {
            assertSame(target, targets.get(target.ref()));
        }
        assertNull(targets.get(ref("absent")));
        for (Map.Entry<JClass, List<ReceiverTargets.Target>> e : byClass.entrySet()) {
            List<ReceiverTargets.Target> chain = new ArrayList<>();
            for (ReceiverTargets.Target t = targets.declaredIn(e.getKey());
                    t != null; t = t.nextInClass()) {
                chain.add(t);
            }
            assertEquals(e.getValue(), chain, e.getKey().getName());
        }
        assertEquals(CLASS_NAMES.length, byClass.size());
        assertNull(targets.declaredIn(jclass("Hierarchy")));
        // the remap and the sort reach every target of the grown table
        ReceiverGroups<String, String> from = group("b1", "a1");
        ReceiverGroups<String, String> to = group("a1", "c1", "b1");
        for (int i = 0; i < all.size(); ++i) {
            all.get(i).addKnown(from.slotOf(i % 2 == 0 ? "a" : "b"));
        }
        targets.remapKnown(from, to);
        targets.sortKnown();
        for (int i = 0; i < all.size(); ++i) {
            assertArrayEquals(new int[]{to.slotOf(i % 2 == 0 ? "a" : "b")}, known(all.get(i)),
                    "remapped target " + i);
        }
        MethodRef first = all.get(0).ref();
        assertThrows(IllegalStateException.class, () -> targets.add(first));
    }
}
