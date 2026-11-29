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
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.frontend.java.classes.DefaultClassLoader;
import pascal.taie.frontend.java.classes.PhantomClassBuilder;
import pascal.taie.frontend.java.classes.PhantomClassSource;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JClassLoader;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.IntType;
import pascal.taie.language.type.NullType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.VoidType;
import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.EnumSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Random;
import java.util.Set;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The slots {@link ReceiverTypeIndexes} gives a declaring class are a
 * superset of those whose type answers a target of it, ascending, and
 * visiting them gives the answers of visiting every type; an index is built
 * after the given number of scans, belongs to one
 * grouping, follows its growth and is dropped when the indexes outgrow
 * their bound.
 */
class ReceiverTypeIndexesTest {

    private static ClassHierarchy hierarchy;

    private static JClass objectClass;

    private static JClass phantom;

    private static JClass belowPhantom;

    private static JClass lambda;

    @BeforeAll
    static void buildWorld() {
        Main.buildWorld("-cp", "src/test/resources/world", "--input-classes", "Hierarchy");
        hierarchy = World.get().getClassHierarchy();
        objectClass = Objects.requireNonNull(hierarchy.getJREClass(ClassNames.OBJECT));
        phantom = build("lns.Phantom", List.of(), EnumSet.noneOf(Modifier.class), true);
        belowPhantom = build("lns.BelowPhantom", List.of(phantom, jclass("II")),
                EnumSet.noneOf(Modifier.class), false);
        lambda = build("pascal.taie.lambda.Lambda$lns", List.of(jclass("IIII")),
                EnumSet.of(Modifier.PUBLIC, Modifier.FINAL, Modifier.SYNTHETIC), false);
        hierarchy.addClass(phantom);
        hierarchy.addClass(belowPhantom);
        hierarchy.addClass(lambda);
    }

    /**
     * Makes the hierarchy compute its subtypes again, as any subclass check
     * does: while it has none, no index is used.
     */
    @BeforeEach
    void computeSubtypes() {
        hierarchy.isSubclass(jclass("C"), jclass("D"));
        assertTrue(hierarchy.hasUsableSubtypeIndex());
    }

    /**
     * @return a class of the given shape, not added to the hierarchy
     */
    private static JClass build(String name, List<JClass> interfaces, Set<Modifier> modifiers,
                                boolean isPhantom) {
        PhantomClassSource source = new PhantomClassSource(name, false);
        JClassLoader loader = new DefaultClassLoader(List.of(source));
        JClass jclass = loader.loadClass(name);
        ClassType type = World.get().getTypeSystem().getClassType(loader, name);
        jclass.build(new PhantomClassBuilder(World.get().getTypeSystem(), source) {

            @Override
            public ClassType getClassType() {
                return type;
            }

            @Override
            public Collection<JClass> getInterfaces() {
                return interfaces;
            }

            @Override
            public Set<Modifier> getModifiers() {
                return modifiers;
            }

            @Override
            public boolean isPhantom() {
                return isPhantom;
            }
        });
        return jclass;
    }

    private static JClass jclass(String name) {
        return Objects.requireNonNull(hierarchy.getClass(name), name);
    }

    private static ReceiverGroups<Type, String> groups(String... classNames) {
        ReceiverGroups<Type, String> groups = new ReceiverGroups<>();
        for (String name : classNames) {
            groups.add(jclass(name).getType(), name);
        }
        return groups;
    }

    private static ReceiverTypeIndexes eager() {
        return new ReceiverTypeIndexes(hierarchy, objectClass, 0, 0, Long.MAX_VALUE, null);
    }

    private static int[] slots(ReceiverTypeIndexes indexes, ReceiverGroups<Type, ?> groups,
                               JClass declaringClass) {
        ReceiverTypeIndexes.Slots slots = indexes.slotsFor(groups, declaringClass);
        assertNotNull(slots, "no index for " + declaringClass);
        return Arrays.copyOf(slots.slots(), slots.count());
    }

    /**
     * Reference model: what {@link LambdaAnalysis} asks of a type for a
     * target. Over random groupings with phantom, synthetic lambda, array,
     * null and primitive types, the slots of a declaring class are a
     * superset of those whose type answers, ascending, so visiting them
     * gives the same answers, in the same order, as visiting every type.
     */
    @Test
    void slotsCoverTheTypesThatAnswerAndVisitingThemGivesTheSameAnswers() {
        List<JClass> classes = hierarchy.allClasses().filter(c -> !c.equals(objectClass)).toList();
        assertTrue(classes.size() > 100, "few classes: " + classes.size());
        Map<String, Integer> answered = Maps.newMap();
        for (int seed = 0; seed < 4; ++seed) {
            Random random = new Random(seed);
            List<Type> types = new ArrayList<>();
            for (int i = 0; i < 300; ++i) {
                JClass c = classes.get(random.nextInt(classes.size()));
                types.add(c.getType());
                if (random.nextInt(8) == 0) {
                    types.add(new ArrayType(c.getType(), 1, c.getType()));
                }
            }
            types.addAll(List.of(new ArrayType(IntType.INT, 1, IntType.INT), NullType.NULL,
                    IntType.INT, objectClass.getType(), phantom.getType(),
                    belowPhantom.getType(), lambda.getType(), jclass("G").getType(),
                    jclass("IIII").getType()));
            Collections.shuffle(types, random);
            ReceiverGroups<Type, String> groups = new ReceiverGroups<>();
            types.forEach(t -> groups.add(t, "o"));
            Set<JClass> declaring = new LinkedHashSet<>(List.of(phantom, belowPhantom,
                    lambda, jclass("I"), jclass("II"), jclass("III"), jclass("C")));
            for (int i = 0; i < 60; ++i) {
                declaring.add(classes.get(random.nextInt(classes.size())));
                if (types.get(random.nextInt(types.size())) instanceof ClassType t) {
                    declaring.addAll(t.getJClass().getInterfaces());
                }
            }
            ReceiverTypeIndexes indexes = eager();
            for (JClass d : declaring) {
                MethodRef ref = anyMethod(d);
                int[] every = IntStream.range(0, groups.keyCount()).toArray();
                int[] slots = slots(indexes, groups, d);
                for (int i = 1; i < slots.length; ++i) {
                    assertTrue(slots[i - 1] < slots[i], "not ascending for " + d);
                }
                List<String> expected = answers(groups, every, ref);
                assertEquals(expected, answers(groups, slots, ref), "declaring class " + d);
                for (String answer : expected) {
                    answered.merge(answer.contains("LAMBDA") ? "lambda" : "dispatch",
                            1, Integer::sum);
                }
            }
        }
        assertTrue(answered.getOrDefault("lambda", 0) > 0, answered.toString());
        assertTrue(answered.getOrDefault("dispatch", 0) > 0, answered.toString());
    }

    private static MethodRef anyMethod(JClass c) {
        for (JMethod m : c.getDeclaredMethods()) {
            if (!m.isStatic() && !m.isConstructor()) {
                return MethodRef.get(c, m.getName(), m.getParamTypes(), m.getReturnType(), false);
            }
        }
        return MethodRef.get(c, "m", List.of(), VoidType.VOID, false);
    }

    /**
     * @return the slots of {@code slots} with an answer, and the answer
     */
    private static List<String> answers(ReceiverGroups<Type, ?> groups, int[] slots,
                                        MethodRef ref) {
        List<String> answers = new ArrayList<>();
        for (int slot : slots) {
            Type type = groups.keyAt(slot);
            JMethod callee = hierarchy.dispatch(type, ref);
            if (callee != null) {
                answers.add(slot + " " + callee);
            } else if (type instanceof ClassType t
                    && (t.getJClass().isInterface() || LambdaClasses.isLambdaClass(t.getJClass()))
                    && hierarchy.isSubclass(ref.getDeclaringClass(), t.getJClass())) {
                answers.add(slot + " LAMBDA");
            }
        }
        return answers;
    }

    /**
     * Below a phantom superinterface the index has more slots than the
     * subclass check accepts: a superset, not the same set.
     */
    @Test
    void phantomSuperinterfaceGivesMoreSlotsThanTheSubclassCheck() {
        ReceiverGroups<Type, String> groups = new ReceiverGroups<>();
        groups.add(belowPhantom.getType(), "o");
        assertArrayEquals(new int[]{0}, slots(eager(), groups, phantom));
        assertFalse(hierarchy.isSubclass(phantom, belowPhantom));
    }

    /**
     * A missing class makes the grouping one to scan, so that the visit
     * fails on that type as without an index.
     */
    @Test
    void groupingWithAMissingClassIsScanned() {
        ReceiverGroups<Type, String> groups = groups("D", "G");
        groups.add(new ClassType(new DefaultClassLoader(List.of()), "lns.Missing"), "o");
        ReceiverTypeIndexes indexes = eager();
        assertNull(indexes.slotsFor(groups, jclass("C")));
        assertNull(indexes.slotsFor(groups, jclass("C")));
    }

    /**
     * A class that the hierarchy does not have has index -1 until it is
     * added: its grouping is scanned, before and after.
     */
    @Test
    void groupingWithAClassOutsideTheHierarchyIsScanned() {
        JClass late = build("lns.Late", List.of(jclass("I")), EnumSet.noneOf(Modifier.class),
                false);
        JClass other = build("lns.Other", List.of(), EnumSet.noneOf(Modifier.class), false);
        assertEquals(-1, late.getIndex());
        ReceiverGroups<Type, String> groups = groups("D", "G");
        ReceiverGroups<Type, String> without = groups("D", "G");
        groups.add(late.getType(), "o");
        ReceiverTypeIndexes indexes = eager();
        assertNull(indexes.slotsFor(groups, late));
        assertNull(indexes.slotsFor(groups, jclass("I")));
        // a declaring class without an index, not a supertype of any type
        assertArrayEquals(new int[]{}, slots(indexes, without, other));
        hierarchy.addClass(late);
        computeSubtypes();
        assertNull(indexes.slotsFor(groups, late));
    }

    /**
     * Classes whose indexes meet at one place of the table, and indexes far
     * above its length.
     */
    @Test
    void classesThatShareAPlaceOfTheTableKeepTheirOwnSlots() {
        List<JClass> classes = hierarchy.allClasses()
                .filter(c -> c.getIndex() % 64 == 5 && !c.equals(objectClass)).toList();
        assertTrue(classes.size() > 20, "few classes: " + classes.size());
        ReceiverGroups<Type, String> groups = new ReceiverGroups<>();
        classes.forEach(c -> groups.add(c.getType(), "o"));
        ReceiverTypeIndexes indexes = eager();
        for (int i = 0; i < classes.size(); ++i) {
            int slot = i;
            assertTrue(Arrays.stream(slots(indexes, groups, classes.get(i)))
                    .anyMatch(x -> x == slot), "no slot of " + classes.get(i));
        }
    }

    /**
     * Superinterfaces of superclasses count, and a diamond (G implements II
     * both through E and through IIII) gives its slot once.
     */
    @Test
    void superinterfacesOfSuperclassesAndDiamondsGiveTheSlotOnce() {
        ReceiverGroups<Type, String> groups = groups("D", "G", "F", "H", "C");
        ReceiverTypeIndexes indexes = eager();
        assertArrayEquals(new int[]{1, 2, 3}, slots(indexes, groups, jclass("II")));
        assertArrayEquals(new int[]{1, 2, 3}, slots(indexes, groups, jclass("III")));
        assertArrayEquals(new int[]{1}, slots(indexes, groups, jclass("IIII")));
        assertArrayEquals(new int[]{0, 1, 4}, slots(indexes, groups, jclass("C")));
        assertArrayEquals(new int[]{2, 3}, slots(indexes, groups, jclass("F")));
        assertArrayEquals(new int[]{}, slots(indexes, groups, jclass("Hierarchy")));
    }

    @Test
    void indexComesAfterTheScansAndNeverForObjectOrFewTypes() {
        ReceiverGroups<Type, String> groups = groups("D", "G", "C");
        ReceiverTypeIndexes indexes =
                new ReceiverTypeIndexes(hierarchy, objectClass, 2, 3, Long.MAX_VALUE, null);
        assertNull(indexes.slotsFor(groups, objectClass));
        assertNull(indexes.slotsFor(groups, jclass("C")));
        assertNull(indexes.slotsFor(groups, jclass("E")));
        assertArrayEquals(new int[]{1}, slots(indexes, groups, jclass("E")));
        assertNull(indexes.slotsFor(groups, objectClass));
        ReceiverGroups<Type, String> few = groups("D", "C");
        for (int i = 0; i < 5; ++i) {
            assertNull(indexes.slotsFor(few, jclass("C")));
        }
        assertEquals(1, indexes.size());
        assertNotNull(groups.drainEntry);
        indexes.clear();
        assertEquals(0, indexes.size());
        assertNull(groups.drainEntry, "the grouping holds its entry after the drain");
        assertNull(indexes.slotsFor(groups, jclass("E")));
    }

    @Test
    void indexBelongsToItsGroupingAndFollowsItsGrowth() {
        ReceiverGroups<Type, String> first = groups("D", "G");
        ReceiverGroups<Type, String> second = groups("G", "D");
        ReceiverTypeIndexes indexes = eager();
        assertArrayEquals(new int[]{0}, slots(indexes, first, jclass("D")));
        assertArrayEquals(new int[]{1}, slots(indexes, second, jclass("D")));
        first.appendAll(groups("H", "C", "E"));
        assertArrayEquals(new int[]{1, 4}, slots(indexes, first, jclass("E")));
        assertArrayEquals(new int[]{2}, slots(indexes, first, jclass("H")));
        assertArrayEquals(new int[]{0}, slots(indexes, second, jclass("E")));
    }

    @Test
    void outgrownIndexesAreDroppedButTheNewest() {
        ReceiverGroups<Type, String> first = groups("D", "G");
        ReceiverGroups<Type, String> second = groups("G", "D");
        LambdaCounters counters = new LambdaCounters();
        ReceiverTypeIndexes indexes = new ReceiverTypeIndexes(hierarchy, objectClass, 1, 0, 1, counters);
        assertNull(indexes.slotsFor(first, jclass("D")));
        assertNull(indexes.slotsFor(second, jclass("D")));
        assertArrayEquals(new int[]{0}, slots(indexes, first, jclass("D")));
        assertEquals(1, indexes.indexCount());
        // the second grouping has had its scan: its index drops the first's,
        // and the first starts over
        assertArrayEquals(new int[]{1}, slots(indexes, second, jclass("D")));
        assertEquals(1, indexes.indexCount());
        assertEquals(2, indexes.size());
        assertArrayEquals(new int[]{0, 1}, slots(indexes, second, jclass("C")));
        assertNull(indexes.slotsFor(first, jclass("D")));
        assertArrayEquals(new int[]{0}, slots(indexes, first, jclass("D")));
        assertEquals(1, indexes.indexCount());
        assertEquals(2, counters.drainIndexesDropped());
        assertEquals(1, counters.drainIndexesRebuilt());
        assertNull(indexes.slotsFor(second, jclass("D")));
        indexes.clear();
        assertNull(first.drainEntry);
        assertNull(second.drainEntry);
    }

    /**
     * The bound counts the indexes held: an index that replaces one of the
     * same grouping counts once, and small ones together stay below it.
     */
    @Test
    void aReplacedIndexCountsOnce() {
        ReceiverTypeIndexes indexes =
                new ReceiverTypeIndexes(hierarchy, objectClass, 0, 0, 4096, null);
        ReceiverGroups<Type, String> first = groups("D");
        ReceiverGroups<Type, String> second = groups("G");
        slots(indexes, second, jclass("C"));
        for (String name : List.of("G", "F", "H", "C", "E", "I", "II", "III", "IIII")) {
            first.add(jclass(name).getType(), name);
            slots(indexes, first, jclass("C"));
        }
        assertEquals(2, indexes.indexCount());
    }
}
