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
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.VoidType;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.List;
import java.util.Objects;
import java.util.Random;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Visiting the slots of {@link OwnCallTypeIndexes} gives the answers of
 * visiting every type, while groupings grow, alternate and are given up and
 * classes are built; the indexes keep their bounds in number and size.
 */
class OwnCallTypeIndexesTest {

    private static ClassHierarchy hierarchy;

    private static JClass objectClass;

    @BeforeAll
    static void buildWorld() {
        Main.buildWorld("-cp", "src/test/resources/world", "--input-classes", "Hierarchy");
        hierarchy = World.get().getClassHierarchy();
        objectClass = Objects.requireNonNull(hierarchy.getJREClass(ClassNames.OBJECT));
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

    private static JClass newClass(String name) {
        return new DefaultClassLoader(List.of(new PhantomClassSource(name, false)))
                .loadClass(name);
    }

    private static void build(JClass jclass, List<JClass> interfaces, Runnable before) {
        JClassLoader loader = jclass.getClassLoader();
        // not from the type system, which has one type per class name
        ClassType type = new ClassType(loader, jclass.getName());
        jclass.build(new PhantomClassBuilder(World.get().getTypeSystem(),
                new PhantomClassSource(jclass.getName(), false)) {

            @Override
            public ClassType getClassType() {
                return type;
            }

            @Override
            public Collection<JClass> getInterfaces() {
                before.run();
                return interfaces;
            }

            @Override
            public boolean isPhantom() {
                return false;
            }
        });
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

    private static OwnCallTypeIndexes indexes(int buildAfter, long maxBytes,
                                              LambdaCounters counters) {
        return new OwnCallTypeIndexes(hierarchy, objectClass, buildAfter, 0, maxBytes, counters);
    }

    private static int[] slots(OwnCallTypeIndexes indexes, ReceiverGroups<Type, ?> groups,
                               JClass declaringClass) {
        ReceiverTypeIndexes.Slots slots = indexes.slotsFor(groups, declaringClass);
        assertNotNull(slots, "no index for " + declaringClass);
        return Arrays.copyOf(slots.slots(), slots.count());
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
     * Reference model: the scan of every type. Random asks of seven
     * groupings, more than are held, that grow between the asks in place,
     * with classes built and added, types of them added to groupings, and
     * the indexes given up from time to time.
     */
    @Test
    void indexedAnswersEqualTheScanWhileEverythingChanges() {
        List<JClass> classes = new ArrayList<>(hierarchy.allClasses()
                .filter(c -> !c.equals(objectClass)).toList());
        assertTrue(classes.size() > 100, "few classes: " + classes.size());
        for (long maxBytes : new long[]{Long.MAX_VALUE, 20_000, 0}) {
            LambdaCounters counters = new LambdaCounters();
            OwnCallTypeIndexes indexes = indexes(2, maxBytes, counters);
            Random random = new Random(maxBytes);
            List<ReceiverGroups<Type, String>> all = new ArrayList<>();
            for (int i = 0; i < 7; ++i) {
                all.add(new ReceiverGroups<>());
                for (int j = 0; j < 40; ++j) {
                    all.get(i).add(classes.get(random.nextInt(classes.size())).getType(), "o");
                }
            }
            int answered = 0;
            long skipped = 0;
            int grouping = 0;
            for (int step = 0; step < 4000; ++step) {
                if (random.nextInt(6) == 0) {
                    grouping = random.nextInt(all.size());
                }
                ReceiverGroups<Type, String> groups = all.get(grouping);
                switch (random.nextInt(60)) {
                    case 0, 1, 2 -> {
                        JClass c = classes.get(random.nextInt(classes.size()));
                        ReceiverGroups<Type, String> more = new ReceiverGroups<>();
                        more.add(random.nextBoolean() ? c.getType()
                                : new ArrayType(c.getType(), 1, c.getType()), "o");
                        groups.appendAll(more);
                    }
                    case 3 -> {
                        JClass late = newClass("lnx.Late" + maxBytes + "_" + step);
                        build(late, List.of(jclass("IIII")), () -> {
                        });
                        hierarchy.addClass(late);
                        classes.add(late);
                        groups.add(late.getType(), "o");
                    }
                    case 4 -> indexes.clear();
                    default -> {
                        // nothing changes before this ask
                    }
                }
                JClass declaring;
                Type key = groups.keyAt(random.nextInt(groups.keyCount()));
                if (random.nextInt(3) > 0 && key instanceof ClassType t) {
                    List<JClass> supers = new ArrayList<>(t.getJClass().getInterfaces());
                    supers.add(t.getJClass());
                    declaring = supers.get(random.nextInt(supers.size()));
                } else {
                    declaring = classes.get(random.nextInt(classes.size()));
                }
                MethodRef ref = anyMethod(declaring);
                int[] every = IntStream.range(0, groups.keyCount()).toArray();
                List<String> expected = answers(groups, every, ref);
                ReceiverTypeIndexes.Slots slots = indexes.slotsFor(groups, declaring);
                if (slots != null) {
                    int[] visited = Arrays.copyOf(slots.slots(), slots.count());
                    for (int i = 1; i < visited.length; ++i) {
                        assertTrue(visited[i - 1] < visited[i], "not ascending");
                    }
                    assertEquals(expected, answers(groups, visited, ref),
                            "step " + step + " declaring class " + declaring);
                    answered += expected.size();
                    skipped += groups.keyCount() - slots.count();
                }
                assertTrue(indexes.groupings().size() <= OwnCallTypeIndexes.MAX_GROUPINGS);
                assertTrue(indexes.bytes() <= maxBytes, "step " + step);
            }
            assertEquals(skipped, counters.ownSkipped());
            if (maxBytes == 0) {
                assertEquals(0, counters.ownIndexed());
            } else {
                assertTrue(answered > 0 && skipped > 0, counters.line(List.of()));
            }
        }
    }

    /**
     * The first build of a class makes the indexes read it: a grouping with
     * a class not built yet is scanned, and served afterwards.
     */
    @Test
    void theFirstBuildOfAClassIsSeen() {
        JClass late = newClass("lnx.First");
        ReceiverGroups<Type, String> groups = groups("D", "G");
        groups.add(World.get().getTypeSystem()
                .getClassType(late.getClassLoader(), "lnx.First"), "o");
        OwnCallTypeIndexes own = indexes(0, Long.MAX_VALUE, null);
        ReceiverTypeIndexes drain =
                new ReceiverTypeIndexes(hierarchy, objectClass, 0, 0, Long.MAX_VALUE, null);
        assertNull(own.slotsFor(groups, jclass("II")));
        assertNull(drain.slotsFor(groups, jclass("II")));
        build(late, List.of(jclass("II")), () -> {
        });
        hierarchy.addClass(late);
        computeSubtypes();
        assertArrayEquals(new int[]{1, 2}, slots(own, groups, jclass("II")));
        assertEquals(2, Objects.requireNonNull(
                drain.slotsFor(groups, jclass("II"))).count());
    }

    /**
     * An index that is out of date starts over with the scans, also in a
     * drain, so that a class build does not bring a build of the index at
     * the next ask.
     */
    @Test
    void anIndexOutOfDateStartsOver() {
        ReceiverGroups<Type, String> groups = groups("D", "G");
        OwnCallTypeIndexes own = indexes(1, Long.MAX_VALUE, null);
        ReceiverTypeIndexes drain =
                new ReceiverTypeIndexes(hierarchy, objectClass, 1, 0, Long.MAX_VALUE, null);
        assertNull(own.slotsFor(groups, jclass("D")));
        assertNull(drain.slotsFor(groups, jclass("D")));
        slots(own, groups, jclass("D"));
        assertNotNull(drain.slotsFor(groups, jclass("D")));
        build(newClass("lnx.Unrelated"), List.of(), () -> {
        });
        assertNull(own.slotsFor(groups, jclass("D")));
        assertNull(drain.slotsFor(groups, jclass("D")));
        assertEquals(0, own.bytes());
        assertEquals(0, drain.indexCount());
        slots(own, groups, jclass("D"));
        assertNotNull(drain.slotsFor(groups, jclass("D")));
        groups.add(jclass("C").getType(), "o");
        assertNull(own.slotsFor(groups, jclass("D")));
        assertNull(drain.slotsFor(groups, jclass("D")));
    }

    /**
     * A class whose superclass is missing (null) has the slots of itself and
     * its interfaces.
     */
    @Test
    void aMissingSuperclassEndsTheWalk() {
        JClass orphan = newClass("lnx.Orphan");
        ClassType type = World.get().getTypeSystem()
                .getClassType(orphan.getClassLoader(), "lnx.Orphan");
        orphan.build(new PhantomClassBuilder(World.get().getTypeSystem(),
                new PhantomClassSource("lnx.Orphan", false)) {

            @Override
            public ClassType getClassType() {
                return type;
            }

            @Override
            public JClass getSuperClass() {
                return null;
            }

            @Override
            public Collection<JClass> getInterfaces() {
                return List.of(jclass("II"));
            }
        });
        hierarchy.addClass(orphan);
        ReceiverGroups<Type, String> groups = groups("D");
        groups.add(type, "o");
        OwnCallTypeIndexes own = indexes(0, Long.MAX_VALUE, null);
        for (JClass d : List.of(orphan, jclass("II"), jclass("C"))) {
            MethodRef ref = anyMethod(d);
            assertEquals(answers(groups, new int[]{0, 1}, ref),
                    answers(groups, slots(own, groups, d), ref));
        }
        assertArrayEquals(new int[]{1}, slots(own, groups, orphan));
        assertArrayEquals(new int[]{1}, slots(own, groups, jclass("II")));
    }

    /**
     * Two classes of one name, from two loaders, are two classes.
     */
    @Test
    void classesOfTwoLoadersKeepTheirOwnSlots() {
        JClass first = newClass("lnx.Twice");
        JClass second = newClass("lnx.Twice");
        build(first, List.of(jclass("I")), () -> {
        });
        build(second, List.of(jclass("II")), () -> {
        });
        hierarchy.addClass(first);
        // until both meet at one place of a table of up to 64
        JClass filler;
        do {
            filler = newClass("lnx.Filler");
            build(filler, List.of(), () -> {
            });
            hierarchy.addClass(filler);
        } while ((filler.getIndex() + 1 - first.getIndex()) % 64 != 0);
        hierarchy.addClass(second);
        computeSubtypes();
        assertEquals(64, second.getIndex() - first.getIndex());
        ReceiverGroups<Type, String> groups = groups("D");
        groups.add(second.getType(), "o");
        groups.add(first.getType(), "o");
        assertEquals(3, groups.keyCount());
        OwnCallTypeIndexes own = indexes(0, Long.MAX_VALUE, null);
        assertArrayEquals(new int[]{2}, slots(own, groups, first));
        assertArrayEquals(new int[]{1}, slots(own, groups, second));
        assertArrayEquals(new int[]{2}, slots(own, groups, jclass("I")));
        assertArrayEquals(new int[]{1}, slots(own, groups, jclass("II")));
    }

    /**
     * An index during whose build a class was built is not used at all.
     */
    @Test
    void anIndexAcrossABuildIsNotUsed() {
        JClass lazy = newClass("lnx.Lazy");
        build(lazy, List.of(), () -> {
        });
        hierarchy.addClass(lazy);
        computeSubtypes();
        JClass other = newClass("lnx.Trigger");
        // the first load of the type's class builds another class
        DefaultClassLoader loader = new DefaultClassLoader(List.of()) {
            private boolean loaded;

            @Override
            public JClass loadClass(String name) {
                if (!loaded) {
                    loaded = true;
                    build(other, List.of(), () -> {
                    });
                }
                return lazy;
            }
        };
        ReceiverGroups<Type, String> groups = groups("D");
        groups.add(new ClassType(loader, "lnx.Lazy"), "o");
        OwnCallTypeIndexes own = indexes(0, Long.MAX_VALUE, null);
        assertNull(own.slotsFor(groups, lazy));
        assertArrayEquals(new int[]{1}, slots(own, groups, lazy));
    }

    @Test
    void indexComesAfterTheScansAndNeverForObjectOrFewTypes() {
        ReceiverGroups<Type, String> groups = groups("D", "G", "C");
        LambdaCounters counters = new LambdaCounters();
        OwnCallTypeIndexes own =
                new OwnCallTypeIndexes(hierarchy, objectClass, 2, 3, Long.MAX_VALUE, counters);
        assertNull(own.slotsFor(groups, objectClass));
        assertTrue(own.groupings().isEmpty());
        assertNull(own.slotsFor(groups("D", "C"), jclass("C")));
        assertTrue(own.groupings().isEmpty());
        assertNull(own.slotsFor(groups, jclass("C")));
        assertNull(own.slotsFor(groups, jclass("E")));
        assertArrayEquals(new int[]{1}, slots(own, groups, jclass("E")));
        assertArrayEquals(new int[]{1}, slots(own, groups, jclass("IIII")));
        assertNull(own.slotsFor(groups, objectClass));
        own.clear();
        assertTrue(own.groupings().isEmpty());
        assertEquals(0, own.bytes());
        assertNull(own.slotsFor(groups, jclass("E")));
        own.clear();
        String line = counters.line(List.of());
        assertTrue(line.contains(" own_scans=3 own_indexed=2 own_not_indexable=3"
                + " own_skipped=4 own_groupings=2 own_indexes=1 own_indexes_rebuilt=0"
                + " own_indexes_dropped=0 own_indexes_too_large=0"
                + " own_asks_per_grouping={[1,1]=1, [4,7]=1} drain_skipped=0 drains="), line);
    }

    /**
     * A grouping is its object, not its content or size, and the one asked
     * for longest ago gives way to a fifth.
     */
    @Test
    void aFifthGroupingReplacesTheOneAskedForLongestAgo() {
        List<ReceiverGroups<Type, String>> all = List.of(groups("D", "G"), groups("G", "D"),
                groups("D", "C"), groups("C", "D"), groups("D", "F"));
        OwnCallTypeIndexes own = indexes(0, Long.MAX_VALUE, null);
        for (int i = 0; i < 4; ++i) {
            slots(own, all.get(i), jclass("D"));
        }
        assertArrayEquals(new int[]{0}, slots(own, all.get(0), jclass("D")));
        assertArrayEquals(new int[]{1}, slots(own, all.get(1), jclass("D")));
        slots(own, all.get(4), jclass("D"));
        assertSameGroupings(List.of(all.get(4), all.get(1), all.get(0), all.get(3)),
                own.groupings());
        slots(own, all.get(2), jclass("D"));
        assertSameGroupings(List.of(all.get(2), all.get(4), all.get(1), all.get(0)),
                own.groupings());
    }

    private static void assertSameGroupings(List<ReceiverGroups<Type, String>> expected,
                                            List<ReceiverGroups<Type, ?>> actual) {
        assertEquals(expected.size(), actual.size());
        for (int i = 0; i < expected.size(); ++i) {
            assertTrue(expected.get(i) == actual.get(i), "another grouping at " + i);
        }
    }

    @Test
    void theBoundDropsTheIndexAskedForLongestAgo() {
        ReceiverGroups<Type, String> first = groups("D", "G");
        ReceiverGroups<Type, String> second = groups("G", "D");
        ReceiverGroups<Type, String> third = groups("G", "D", "C");
        long one = new ReceiverTypeIndexes.Index(first, objectClass).bytes();
        long three = new ReceiverTypeIndexes.Index(third, objectClass).bytes();
        LambdaCounters counters = new LambdaCounters();
        OwnCallTypeIndexes own = indexes(1, one + three, counters);
        for (ReceiverGroups<Type, String> g : List.of(first, second)) {
            assertNull(own.slotsFor(g, jclass("D")));
            slots(own, g, jclass("D"));
        }
        assertTrue(own.bytes() > 0 && own.bytes() <= one + three);
        // first is the one asked for longest ago
        assertNull(own.slotsFor(third, jclass("D")));
        slots(own, third, jclass("D"));
        assertEquals(one + three, own.bytes());
        slots(own, second, jclass("D"));
        // it starts over with a scan
        assertNull(own.slotsFor(first, jclass("D")));
        assertArrayEquals(new int[]{0}, slots(own, first, jclass("D")));
        String line = counters.line(List.of());
        assertTrue(line.contains(" own_indexes=4 own_indexes_rebuilt=1"
                + " own_indexes_dropped=2 own_indexes_too_large=0 "), line);
    }

    /**
     * An index dropped for the bound no longer counts: a smaller one, asked
     * for longer ago, still fits.
     */
    @Test
    void anIndexDroppedForTheBoundMakesRoomForASmallerOne() {
        ReceiverGroups<Type, String> small = groups("D");
        ReceiverGroups<Type, String> large = groups("D", "G", "F", "H");
        ReceiverGroups<Type, String> newest = groups("D", "G", "F", "H", "C", "E");
        long bound = new ReceiverTypeIndexes.Index(newest, objectClass).bytes()
                + new ReceiverTypeIndexes.Index(small, objectClass).bytes();
        long largeBytes = new ReceiverTypeIndexes.Index(large, objectClass).bytes();
        OwnCallTypeIndexes own = indexes(1, bound, null);
        assertNull(own.slotsFor(small, jclass("D")));
        slots(own, small, jclass("D"));
        assertNull(own.slotsFor(large, jclass("D")));
        slots(own, large, jclass("D"));
        assertTrue(own.bytes() > largeBytes, "small and large fit together");
        assertNull(own.slotsFor(newest, jclass("D")));
        slots(own, newest, jclass("D"));
        assertEquals(bound, own.bytes());
        slots(own, small, jclass("D"));
        assertNull(own.slotsFor(large, jclass("D")));
    }

    /**
     * An index larger than the bound is built once and not held, also
     * after the groupings were given up and for a grouping that has grown; a
     * smaller grouping still gets one.
     */
    @Test
    void anIndexAboveTheBoundIsNotHeld() {
        ReceiverGroups<Type, String> groups = groups("D", "G");
        ReceiverGroups<Type, String> small = groups("D");
        long bound = new ReceiverTypeIndexes.Index(small, objectClass).bytes();
        LambdaCounters counters = new LambdaCounters();
        OwnCallTypeIndexes own = indexes(0, bound, counters);
        assertNull(own.slotsFor(groups, jclass("D")));
        assertNull(own.slotsFor(groups, jclass("D")));
        own.clear();
        groups.add(jclass("C").getType(), "o");
        assertNull(own.slotsFor(groups, jclass("D")));
        assertEquals(0, own.bytes());
        assertTrue(own.groupings().isEmpty());
        assertArrayEquals(new int[]{0}, slots(own, small, jclass("D")));
        String line = counters.line(List.of());
        assertTrue(line.contains(" own_scans=3 own_indexed=1 "), line);
        assertTrue(line.contains(" own_indexes=2 own_indexes_rebuilt=0"
                + " own_indexes_dropped=0 own_indexes_too_large=1 "), line);
    }

    /**
     * A class built and added after the last scan and before the ask that
     * builds the index starts the scans over, so that a scan computes the
     * subclasses again, as without an index, which may leave out every type.
     */
    @Test
    void aClassBuiltBetweenTheLastScanAndTheIndexChangesNoAnswer()
            throws ReflectiveOperationException {
        for (boolean inADrain : new boolean[]{false, true}) {
            for (boolean asked : new boolean[]{false, true}) {
                ReceiverGroups<Type, String> groups = groups("D", "G");
                MethodRef ref = anyMethod(jclass("F"));
                OwnCallTypeIndexes own = indexes(3, Long.MAX_VALUE, null);
                ReceiverTypeIndexes drain =
                        new ReceiverTypeIndexes(hierarchy, objectClass, 3, 0, Long.MAX_VALUE, null);
                for (int scan = 0; scan < 3; ++scan) {
                    assertNull(inADrain ? drain.slotsFor(groups, jclass("F"))
                            : own.slotsFor(groups, jclass("F")));
                    answers(groups, new int[]{0, 1}, ref);
                }
                JClass late = newClass("lnx.Between" + inADrain + asked);
                build(late, List.of(jclass("IIII")), () -> {
                });
                hierarchy.addClass(late);
                assertNull(subtypeIndex());
                if (asked) {
                    // what the object of the new class asks in a solve
                    hierarchy.isSubclass(Objects.requireNonNull(
                            hierarchy.getJREClass(ClassNames.THROWABLE)), late);
                    assertNotNull(subtypeIndex());
                }
                ReceiverTypeIndexes.Slots slots = inADrain
                        ? drain.slotsFor(groups, jclass("F"))
                        : own.slotsFor(groups, jclass("F"));
                assertNull(slots, "no scan after the build");
                answers(groups, new int[]{0, 1}, ref);
                assertNotNull(subtypeIndex(), "the scan computes the subclasses again");
                // an ask without the subtype index is none of the scans
                for (int scan = asked ? 1 : 0; scan < 3; ++scan) {
                    assertNull(inADrain ? drain.slotsFor(groups, jclass("F"))
                            : own.slotsFor(groups, jclass("F")));
                }
                slots = inADrain ? drain.slotsFor(groups, jclass("F"))
                        : own.slotsFor(groups, jclass("F"));
                assertEquals(0, Objects.requireNonNull(slots, "no index").count());
                assertEquals(answers(groups, new int[]{0, 1}, ref), List.of());
            }
        }
    }

    /**
     * A class built before the scans and added after them is not seen by
     * the count of builds, but drops the subtype index: the ask is a scan,
     * which computes it again, and then the index answers as the scan.
     */
    @Test
    void aClassAddedWithoutABuildChangesNoAnswer() throws ReflectiveOperationException {
        for (boolean inADrain : new boolean[]{false, true}) {
            JClass late = newClass("lnx.AddedAlone" + inADrain);
            build(late, List.of(jclass("IIII")), () -> {
            });
            ReceiverGroups<Type, String> groups = groups("D", "G");
            OwnCallTypeIndexes own = indexes(1, Long.MAX_VALUE, null);
            ReceiverTypeIndexes drain =
                    new ReceiverTypeIndexes(hierarchy, objectClass, 1, 0, Long.MAX_VALUE, null);
            assertNull(inADrain ? drain.slotsFor(groups, jclass("E"))
                    : own.slotsFor(groups, jclass("E")));
            hierarchy.addClass(late);
            assertNull(subtypeIndex());
            assertNull(inADrain ? drain.slotsFor(groups, jclass("F"))
                    : own.slotsFor(groups, jclass("F")), "no scan after the class was added");
            answers(groups, new int[]{0, 1}, anyMethod(jclass("F")));
            assertNotNull(subtypeIndex(), "the scan computes the subclasses again");
            for (JClass declaring : List.of(jclass("E"), jclass("F"), jclass("IIII"), late)) {
                ReceiverTypeIndexes.Slots slots = Objects.requireNonNull(inADrain
                        ? drain.slotsFor(groups, declaring) : own.slotsFor(groups, declaring));
                MethodRef ref = anyMethod(declaring);
                assertEquals(answers(groups, new int[]{0, 1}, ref), answers(groups,
                        Arrays.copyOf(slots.slots(), slots.count()), ref));
            }
        }
    }

    private static Object subtypeIndex() throws ReflectiveOperationException {
        Field f = hierarchy.getClass().getDeclaredField("subtypeIndex");
        f.setAccessible(true);
        return f.get(hierarchy);
    }
}
