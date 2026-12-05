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

import java.lang.reflect.Field;
import java.lang.reflect.Modifier;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Random;
import java.util.TreeSet;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link ReceiverTargets}, whose delta slots are dropped at the end of each
 * event, against the targets that kept them until the next one.
 */
class ReceiverTargetsModelTest {

    private static JClass declaringClass;

    @BeforeAll
    static void buildWorld() {
        Main.buildWorld("-cp", "src/test/resources/world", "--input-classes", "Hierarchy");
        declaringClass = World.get().getClassHierarchy().getClass("C");
        assertNotNull(declaringClass);
    }

    private static MethodRef ref(String name) {
        return MethodRef.get(declaringClass, name, List.of(), VoidType.VOID, false);
    }

    /**
     * The delta slots as a target kept them in its own fields, and the known
     * slots as a list.
     */
    private static final class OldTarget {

        private int[] deltaSlots = {};

        private int deltaCount;

        private long deltaEvent = -1;

        private List<Integer> known = new ArrayList<>();

        private void addDelta(long event, int slot) {
            if (deltaEvent != event) {
                deltaEvent = event;
                deltaCount = 0;
            }
            if (deltaCount > 0 && deltaSlots[deltaCount - 1] == slot) {
                return;
            }
            if (deltaCount > 0 && deltaSlots[deltaCount - 1] > slot) {
                throw new IllegalStateException();
            }
            if (deltaCount == deltaSlots.length) {
                deltaSlots = Arrays.copyOf(deltaSlots, 2 * deltaCount + 1);
            }
            deltaSlots[deltaCount++] = slot;
        }

        private int[] delta(long event) {
            return deltaEvent == event ? Arrays.copyOf(deltaSlots, deltaCount) : new int[0];
        }
    }

    private static int[] delta(ReceiverTargets.Target target, long event) {
        return Arrays.copyOf(target.deltaSlots(), target.deltaCount(event));
    }

    private static ReceiverGroups<Integer, Integer> grouping(List<Integer> keys) {
        return ReceiverGroups.group(keys, k -> k);
    }

    /**
     * Random events: each adds delta and known slots to some targets, every
     * third joins a grouping with its keys in other slots (remap and sort),
     * some add a target in the middle, and all targets are read for this
     * event and the next one, before and after the end of the event.
     */
    @Test
    void randomEventsReadTheSlotsOfTargetsThatKeepThem() {
        Random random = new Random(7);
        // small, so that lists of equal hash replace each other
        int[][] lists = new int[64][];
        for (int round = 0; round < 60; ++round) {
            ReceiverTargets targets = new ReceiverTargets();
            List<ReceiverTargets.Target> now = new ArrayList<>();
            List<OldTarget> old = new ArrayList<>();
            List<Integer> keys = new ArrayList<>(List.of(0));
            ReceiverGroups<Integer, Integer> groups = grouping(keys);
            for (long event = 1; event <= 30; ++event) {
                if (now.isEmpty() || random.nextBoolean()) {
                    now.add(targets.add(ref("m" + now.size())));
                    old.add(new OldTarget());
                }
                // the keys of the variable's grouping after this event
                List<Integer> joined = new ArrayList<>(keys);
                for (int i = random.nextInt(4); i > 0; --i) {
                    joined.add(joined.size());
                }
                boolean remap = event % 3 == 0;
                if (remap) {
                    Collections.shuffle(joined, random);
                    ReceiverGroups<Integer, Integer> to = grouping(joined);
                    targets.remapKnown(groups, to);
                    for (OldTarget t : old) {
                        List<Integer> moved = new ArrayList<>();
                        for (int slot : t.known) {
                            moved.add(joined.indexOf(keys.get(slot)));
                        }
                        t.known = moved;
                    }
                    groups = to;
                } else {
                    for (int key : joined.subList(keys.size(), joined.size())) {
                        groups.add(key, key);
                    }
                }
                for (int slot = 0; slot < joined.size(); ++slot) {
                    for (int i = 0; i < now.size(); ++i) {
                        if (random.nextInt(4) == 0) {
                            for (int again = random.nextInt(2); again >= 0; --again) {
                                now.get(i).addDelta(event, slot);
                                old.get(i).addDelta(event, slot);
                            }
                            if (joined.get(slot) >= keys.size()) {
                                now.get(i).addKnown(slot);
                                old.get(i).known.add(slot);
                            }
                        }
                    }
                }
                if (remap) {
                    targets.sortKnown();
                }
                keys = joined;
                for (int i = 0; i < now.size(); ++i) {
                    assertEqualSlots(now.get(i), old.get(i), event);
                }
                targets.endEvent(lists, null, 0);
                for (int i = 0; i < now.size(); ++i) {
                    assertEquals(0, now.get(i).deltaCount(event), "dropped");
                    assertEquals(0, now.get(i).deltaSlots().length, "dropped");
                    // proves the event tag only (both answer none for an
                    // event that added nothing); that the slots are dropped
                    // is proved by the two checks above
                    assertArrayEquals(old.get(i).delta(event + 1),
                            delta(now.get(i), event + 1));
                    assertArrayEquals(sorted(old.get(i)), Arrays.copyOf(
                            now.get(i).knownSlots(), now.get(i).knownCount()));
                }
            }
        }
    }

    private static void assertEqualSlots(ReceiverTargets.Target now, OldTarget old, long event) {
        for (long e = event; e <= event + 1; ++e) {
            assertArrayEquals(old.delta(e), delta(now, e), "delta slots of event " + e);
        }
        assertArrayEquals(sorted(old), Arrays.copyOf(now.knownSlots(), now.knownCount()));
    }

    private static int[] sorted(OldTarget target) {
        return new TreeSet<>(target.known).stream().mapToInt(Integer::intValue).toArray();
    }

    private static void assertKnown(OldTarget old, ReceiverTargets.Target... targets) {
        for (ReceiverTargets.Target target : targets) {
            assertArrayEquals(sorted(old),
                    Arrays.copyOf(target.knownSlots(), target.knownCount()));
        }
    }

    private static List<Integer> shuffledUpTo(int count, Random random) {
        List<Integer> keys = new ArrayList<>(IntStream.range(0, count).boxed().toList());
        Collections.shuffle(keys, random);
        return keys;
    }

    private static void remap(ReceiverTargets targets, OldTarget old,
                              List<Integer> from, List<Integer> to) {
        targets.remapKnown(grouping(from), grouping(to));
        old.known = new ArrayList<>(old.known.stream()
                .map(slot -> to.indexOf(from.get(slot))).toList());
    }

    /**
     * Two targets that know every slot but the first, while the keys grow
     * across the length of the longest shared list with a remap at each step:
     * they share one array exactly up to that length, and no remap writes
     * the array that a target of another variable shares.
     */
    @Test
    void growingAcrossTheLongestSharedListKeepsTheSlots() {
        Random random = new Random(11);
        for (int start = 255; start <= 258; ++start) {
            int[][] lists = new int[64][];
            ReceiverTargets targets = new ReceiverTargets();
            ReceiverTargets.Target a = targets.add(ref("a"));
            ReceiverTargets.Target b = targets.add(ref("b"));
            ReceiverTargets otherVariable = new ReceiverTargets();
            ReceiverTargets.Target kept = otherVariable.add(ref("a"));
            OldTarget old = new OldTarget();
            List<Integer> keys = shuffledUpTo(start + 1, random);
            for (int slot = 1; slot <= start; ++slot) {
                a.addKnown(slot);
                b.addKnown(slot);
                kept.addKnown(slot);
                old.known.add(slot);
            }
            int[] first = sorted(old);
            targets.endEvent(lists, null, 0);
            otherVariable.endEvent(lists, null, 0);
            assertEquals(start <= ReceiverTargets.MAX_SHARED_LENGTH,
                    a.knownSlots() == kept.knownSlots());
            for (int count = start; count <= 260; ++count) {
                assertEquals(count <= ReceiverTargets.MAX_SHARED_LENGTH,
                        a.knownSlots() == b.knownSlots(), count + " slots");
                assertEquals(count, a.knownCount());
                List<Integer> joined = shuffledUpTo(count + 2, random);
                remap(targets, old, keys, joined);
                int added = joined.indexOf(count + 1);
                a.addKnown(added);
                b.addKnown(added);
                old.known.add(added);
                targets.sortKnown();
                assertKnown(old, a, b);
                targets.endEvent(lists, null, 0);
                assertKnown(old, a, b);
                keys = joined;
            }
            assertArrayEquals(first, Arrays.copyOf(kept.knownSlots(), kept.knownCount()));
        }
    }

    /**
     * Repeated slots make a list longer than the longest shared one, and
     * sorting makes it shorter again: it is shared, at the sorted length.
     */
    @Test
    void sortingBelowTheLongestSharedListLetsItBeShared() {
        Random random = new Random(12);
        int[][] lists = new int[64][];
        ReceiverTargets targets = new ReceiverTargets();
        ReceiverTargets.Target a = targets.add(ref("a"));
        ReceiverTargets.Target b = targets.add(ref("b"));
        OldTarget old = new OldTarget();
        List<Integer> keys = shuffledUpTo(250, random);
        for (int slot = 0; slot < 250; ++slot) {
            a.addKnown(slot);
            b.addKnown(slot);
            old.known.add(slot);
        }
        targets.endEvent(lists, null, 0);
        List<Integer> joined = shuffledUpTo(254, random);
        remap(targets, old, keys, joined);
        for (ReceiverTargets.Target target : List.of(a, b)) {
            for (int again = 0; again < 2; ++again) {
                for (int key = 250; key < 254; ++key) {
                    target.addKnown(joined.indexOf(key));
                }
            }
            assertTrue(target.knownCount() > ReceiverTargets.MAX_SHARED_LENGTH);
        }
        for (int key = 250; key < 254; ++key) {
            old.known.add(joined.indexOf(key));
        }
        targets.sortKnown();
        assertTrue(a.knownCount() < ReceiverTargets.MAX_SHARED_LENGTH);
        assertKnown(old, a, b);
        targets.endEvent(lists, null, 0);
        assertKnown(old, a, b);
        assertEquals(a.knownCount(), a.knownSlots().length);
        assertSame(a.knownSlots(), b.knownSlots());
        // a grows alone
        a.addKnown(254);
        assertKnown(old, b);
        old.known.add(254);
        assertKnown(old, a);
    }

    /**
     * The slots of an event whose end did not come are not read by the next
     * event, and an event on another variable does not touch them.
     */
    @Test
    void anEventWithoutItsEndLeavesNothingForTheNextEvent() {
        ReceiverTargets targets = new ReceiverTargets();
        ReceiverTargets.Target target = targets.add(ref("a"));
        target.addDelta(1, 5);
        ReceiverTargets other = new ReceiverTargets();
        other.add(ref("a")).addDelta(2, 0);
        other.endEvent(new int[16][], null, 0);
        assertArrayEquals(new int[]{5}, delta(target, 1));
        assertArrayEquals(new int[]{}, delta(target, 2));
        target.addDelta(3, 0);
        assertArrayEquals(new int[]{0}, delta(target, 3));
        assertArrayEquals(new int[]{}, delta(target, 1));
        assertThrows(IllegalStateException.class, () -> {
            target.addDelta(3, 4);
            target.addDelta(3, 2);
        });
    }

    /**
     * A target holds no slot array, count or event number of an event: with
     * them it takes 48 bytes instead of 32 (8 byte header, 16 byte
     * alignment).
     */
    @Test
    void aTargetHoldsOneReferenceForItsEvent() {
        int bytes = 8;
        for (Field field : ReceiverTargets.Target.class.getDeclaredFields()) {
            if (!Modifier.isStatic(field.getModifiers())) {
                Class<?> type = field.getType();
                bytes += type == long.class ? 8 : type == boolean.class ? 1 : 4;
            }
        }
        assertTrue(bytes <= 32, "bytes of a target: " + bytes);
    }
}
