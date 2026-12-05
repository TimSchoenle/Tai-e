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

package pascal.taie.analysis.pta.core.cs.element;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.solver.Identity;
import pascal.taie.analysis.pta.core.solver.OtherEdge;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.language.type.Type;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The transitions of a tag column with codes of two bits (option
 * {@code tag-code-bits}), and arrays with it against arrays without it.
 */
class TagCodeBitsTest {

    private static final FlowKind[] KINDS = FlowKind.values();

    private final Pointer source = TestElements.pointer(100_000);

    private boolean verify;

    @BeforeEach
    void plain() {
        verify = MapBasedCSManager.verifyTagCodes;
        MapBasedCSManager.verifyTagCodes = false;
        MapBasedCSManager.setTagCodeBits(true);
    }

    @AfterEach
    void reset() {
        MapBasedCSManager.verifyTagCodes = verify;
        MapBasedCSManager.setTagCodeBits(false);
    }

    private static Pointer target(int i) {
        return TestElements.pointer(i);
    }

    private PointerFlowEdge object(int target) {
        return new OtherEdge(source, target(target)) {
        };
    }

    /**
     * @return an array of {@code count} entries, entry i with tag number
     * i % tags; every seventh is an edge object.
     */
    private Object[] filled(int count, int tags) {
        Object[] slots = null;
        for (int i = 0; i < count; i++) {
            boolean object = i % 7 == 6;
            slots = OutEdgeArray.append(slots, i, object ? object(i) : target(i),
                    object ? null : KINDS[i % tags]);
        }
        return slots;
    }

    private static void assertFilled(Object[] slots, int count, int tags) {
        assertEquals(count, OutEdgeArray.used(slots));
        for (int i = 0; i < count; i++) {
            if (i % 7 != 6) {
                assertSame(KINDS[i % tags], OutEdgeArray.tag(slots, true, i), "entry " + i);
            }
        }
        assertTrue(OutEdgeArrays.wellFormed(slots));
    }

    private static byte[] raw(Object[] slots) {
        return OutEdgeArrays.rawCodes(slots);
    }

    @Test
    void twoAndThreeTagsTakeTwoBitsAnEntry() {
        assertNull(raw(filled(300, 1)));
        for (int tags = 2; tags <= 3; tags++) {
            Object[] slots = filled(300, tags);
            assertTrue(OutEdgeArrays.isPacked(slots));
            assertEquals(slots.length / 4, raw(slots).length);
            assertEquals(5, OutEdgeArrays.tags(slots).length);
            assertFilled(slots, 300, tags);
        }
    }

    @Test
    void aSecondTagGivesTheEntriesBeforeItTheFirst() {
        Object[] slots = filled(300, 1);
        slots = OutEdgeArray.append(slots, 300, target(300), KINDS[4]);
        assertTrue(OutEdgeArrays.isPacked(slots));
        for (int i = 0; i < 300; i++) {
            assertEquals(i % 7 == 6 ? 0 : 1, OutEdgeArrays.codes(slots)[i], "entry " + i);
        }
        assertEquals(2, OutEdgeArrays.codes(slots)[300]);
        assertTrue(OutEdgeArrays.wellFormed(slots));
    }

    /**
     * The fourth tag makes the codes bytes, in the same column and array,
     * at every position within a byte of packed codes.
     */
    @ParameterizedTest
    @ValueSource(ints = {300, 301, 302, 303})
    void aFourthTagMakesTheCodesBytes(int count) {
        Object[] slots = filled(count, 3);
        assertTrue(count < OutEdgeArray.capacity(slots));
        Object column = slots[0];
        Object[] wide = OutEdgeArray.append(slots, count, target(count), KINDS[3]);
        assertSame(slots, wide);
        assertSame(column, wide[0]);
        assertFalse(OutEdgeArrays.isPacked(wide));
        assertEquals(wide.length - 1, raw(wide).length);
        assertEquals(8, OutEdgeArrays.tags(wide).length);
        assertSame(KINDS[3], OutEdgeArray.tag(wide, true, count));
        assertEquals(4, raw(wide)[count]);
        for (int i = 0; i < count; i++) {
            assertEquals(i % 7 == 6 ? 0 : i % 3 + 1, raw(wide)[i], "entry " + i);
        }
        assertTrue(OutEdgeArrays.wellFormed(wide));
        // and there is no way back: a removal leaves the codes bytes
        boolean[] removed = new boolean[count + 1];
        Arrays.fill(removed, true);
        removed[0] = false;
        OutEdgeArray.remove(wide, removed);
        wide = OutEdgeArray.append(wide, 1, target(1), KINDS[0]);
        assertFalse(OutEdgeArrays.isPacked(wide));
        assertTrue(OutEdgeArrays.wellFormed(wide));
    }

    /**
     * Four or more tags before the array becomes split: bytes from the start
     * of the split array, and the tags in the same order as without the
     * option.
     */
    @ParameterizedTest
    @ValueSource(ints = {2, 3, 4, 5, 8, 9})
    void theFormAfterTheSplitFollowsTheTags(int tags) {
        Object[] slots = filled(260, tags);
        assertEquals(tags <= 3, OutEdgeArrays.isPacked(slots));
        MapBasedCSManager.setTagCodeBits(false);
        Object[] off = filled(260, tags);
        assertFalse(OutEdgeArrays.isPacked(off));
        assertArrayEquals(OutEdgeArrays.codes(off), OutEdgeArrays.codes(slots));
        Object[] offTags = OutEdgeArrays.tags(off);
        Object[] onTags = OutEdgeArrays.tags(slots);
        for (int i = 0; i < Math.max(offTags.length, onTags.length); i++) {
            assertSame(i < offTags.length ? offTags[i] : null,
                    i < onTags.length ? onTags[i] : null);
        }
    }

    /**
     * A column that grows stays as it is in the array it grew out of, in
     * both forms, also when the new one gets a fourth tag.
     */
    @Test
    void growthCopiesTheColumnInItsForm() {
        Object[] slots = filled(300, 3);
        int used = 300;
        while (used < OutEdgeArray.capacity(slots)) {
            slots = OutEdgeArray.append(slots, used, target(used), KINDS[used % 3]);
            used++;
        }
        byte[] rawBefore = raw(slots).clone();
        Object[] tagsBefore = OutEdgeArrays.tags(slots).clone();
        Object[] grown = OutEdgeArray.append(slots, used, target(used), KINDS[1]);
        assertNotSame(slots, grown);
        assertNotSame(slots[0], grown[0]);
        assertTrue(OutEdgeArrays.isPacked(grown));
        assertEquals(grown.length / 4, raw(grown).length);
        OutEdgeArray.setEdge(grown, 1, object(1));
        grown = OutEdgeArray.append(grown, used + 1, target(used + 1), KINDS[3]);
        assertFalse(OutEdgeArrays.isPacked(grown));
        assertArrayEquals(rawBefore, raw(slots));
        assertArrayEquals(tagsBefore, OutEdgeArrays.tags(slots));
        assertTrue(OutEdgeArrays.isPacked(slots));
        assertTrue(OutEdgeArrays.wellFormed(slots));
        assertTrue(OutEdgeArrays.wellFormed(grown));
        // a column of bytes grows as bytes
        Object[] wide = grown;
        int n = used + 2;
        while (wide == grown) {
            wide = OutEdgeArray.append(wide, n, target(n), KINDS[0]);
            n++;
        }
        assertFalse(OutEdgeArrays.isPacked(wide));
        assertEquals(wide.length - 1, raw(wide).length);
        assertTrue(OutEdgeArrays.wellFormed(wide));
    }

    /**
     * The fourth tag comes while the array is walked, in front of, at and
     * behind each entry: the walk sees the tag of every entry.
     */
    @Test
    void aWalkSeesTheTagsWhileTheCodesBecomeBytes() {
        for (int at : new int[]{0, 1, 2, 3, 4, 150, 298, 299}) {
            Pointer walked = new TagCodeBitsPointer(99_999);
            for (int i = 0; i < 300; i++) {
                walked.addEdge(new PointerFlowEdge(KINDS[i % 3], walked, target(i)),
                        Identity.get());
            }
            Object[] slots = edges(walked);
            assertTrue(OutEdgeArrays.isPacked(slots));
            assertTrue(OutEdgeArray.used(slots) < OutEdgeArray.capacity(slots));
            List<Integer> seen = new ArrayList<>();
            walked.forEachOutTransfer((edge, target, transfer) -> {
                assertNull(edge);
                if (target.getIndex() == at) {
                    walked.addEdge(new PointerFlowEdge(KINDS[5], walked, target(300)),
                            Identity.get());
                }
                seen.add(target.getIndex());
            });
            assertSame(slots, edges(walked));
            assertFalse(OutEdgeArrays.isPacked(slots));
            assertEquals(301, seen.size());
            int i = 0;
            for (PointerFlowEdge edge : walked.getOutEdges()) {
                assertEquals(i < 300 ? KINDS[i % 3] : KINDS[5], edge.kind());
                assertEquals(i++, edge.target().getIndex());
            }
        }
    }

    private static final class TagCodeBitsPointer extends AbstractPointer {

        private TagCodeBitsPointer(int index) {
            super(index);
        }

        @Override
        public Type getType() {
            return null;
        }
    }

    private static Object[] edges(Pointer pointer) {
        try {
            Field field = AbstractPointer.class.getDeclaredField("edges");
            field.setAccessible(true);
            return (Object[]) field.get(pointer);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    /**
     * The same random operations on an array without the option, with it,
     * and with it verified: the same entries, tags, codes, lengths, order of
     * tags and moments of replacement.
     */
    @Test
    void randomOperationsGiveTheSameArrayAsBytes() {
        boolean packed = false;
        boolean unpacked = false;
        for (int seed = 0; seed < 300; seed++) {
            Random random = new Random(seed);
            int tags = new int[]{2, 3, 3, 4, 11}[seed % 5];
            Object[][] now = {null, null, null};
            int used = 0;
            for (int step = 0; step < 900; step++) {
                String at = "seed " + seed + " step " + step;
                // a rare late tag: the codes become bytes in the middle
                int tag = random.nextInt(400) == 0 ? random.nextInt(11) : random.nextInt(tags);
                int op = random.nextInt(100);
                Object first = op < 10 ? object(step) : target(step);
                if (op >= 95 && used > 0) {
                    int entry = random.nextInt(used);
                    PointerFlowEdge edge = object(step);
                    for (Object[] slots : now) {
                        OutEdgeArray.setEdge(slots, entry, edge);
                    }
                } else if (op == 94 && step % 5 == 0) {
                    boolean[] removed = new boolean[used];
                    int rest = 0;
                    int mod = 2 + random.nextInt(9);
                    int at0 = random.nextInt(mod);
                    for (int i = 0; i < used; i++) {
                        removed[i] = i % mod == at0;
                        rest += removed[i] ? 0 : 1;
                    }
                    for (Object[] slots : now) {
                        if (slots != null) {
                            OutEdgeArray.remove(slots, removed);
                        }
                    }
                    used = rest;
                } else {
                    boolean replaced = false;
                    for (int form = 0; form < 3; form++) {
                        MapBasedCSManager.setTagCodeBits(form > 0);
                        MapBasedCSManager.verifyTagCodes = form == 2;
                        Object[] slots = OutEdgeArray.append(now[form], used, first,
                                op < 10 ? null : KINDS[tag]);
                        if (form == 0) {
                            replaced = slots != now[form];
                        }
                        assertEquals(replaced, slots != now[form], at);
                        now[form] = slots;
                    }
                    used++;
                }
                if (now[0] != null && (step % 23 == 0 || step > 880)) {
                    assertSameArray(now, used, at);
                }
            }
            packed |= OutEdgeArrays.isPacked(now[1]);
            unpacked |= raw(now[1]) != null && !OutEdgeArrays.isPacked(now[1]);
            assertEquals(OutEdgeArrays.isPacked(now[1]), OutEdgeArrays.isPacked(now[2]));
            assertTrue(!(now[2][0] instanceof OutEdgeArray.TagColumn)
                    || now[2][0] instanceof VerifiedTagColumn);
        }
        assertTrue(packed, "two bits");
        assertTrue(unpacked, "bytes");
    }

    private static void assertSameArray(Object[][] now, int used, String at) {
        Object[] off = now[0];
        boolean split = OutEdgeArray.isSplit(off);
        for (int form = 0; form < 3; form++) {
            Object[] slots = now[form];
            assertTrue(OutEdgeArrays.wellFormed(slots), at);
            assertEquals(off.length, slots.length, at);
            assertEquals(split, OutEdgeArray.isSplit(slots), at);
            assertEquals(used, OutEdgeArray.used(slots), at);
            assertArrayEquals(OutEdgeArrays.codes(off), OutEdgeArrays.codes(slots), at);
            for (int i = 0; i < used; i++) {
                assertSame(OutEdgeArray.get(off, i), OutEdgeArray.get(slots, i), at);
                if (!(OutEdgeArray.get(off, i) instanceof PointerFlowEdge)) {
                    assertSame(OutEdgeArray.tag(off, split, i),
                            OutEdgeArray.tag(slots, split, i), at);
                }
            }
        }
    }

    /**
     * A solve without the option after one with it: new columns have bytes,
     * those of the first solve stay as they are and work on, to bytes with
     * the fourth tag.
     */
    @Test
    void aColumnKeepsItsFormWhenTheOptionGoesOff() {
        Object[] slots = filled(300, 3);
        MapBasedCSManager.setTagCodeBits(false);
        assertFalse(OutEdgeArrays.isPacked(filled(300, 3)));
        Object[] old = slots;
        int used = 300;
        while (slots == old) {
            slots = OutEdgeArray.append(slots, used, target(used), KINDS[used % 3]);
            used++;
        }
        assertTrue(OutEdgeArrays.isPacked(slots));
        for (int i = 0; i < used; i++) {
            if (i % 7 != 6 || i >= 300) {
                assertSame(KINDS[i % 3], OutEdgeArray.tag(slots, true, i));
            }
        }
        assertTrue(OutEdgeArrays.wellFormed(slots));
        slots = OutEdgeArray.append(slots, used, target(used), KINDS[3]);
        assertFalse(OutEdgeArrays.isPacked(slots));
        assertTrue(OutEdgeArrays.wellFormed(slots));
    }

    /**
     * The verification finds a column whose two-bit codes are not those of
     * the column of bytes beside it.
     */
    @Test
    void theVerificationFindsAWrongCode() throws ReflectiveOperationException {
        MapBasedCSManager.verifyTagCodes = true;
        Object[] slots = filled(300, 3);
        assertEquals(VerifiedTagColumn.class, slots[0].getClass());
        raw(slots)[10] ^= 3 << 2;
        assertThrows(IllegalStateException.class, () -> OutEdgeArray.tag(slots, true, 41));
        assertSame(KINDS[40 % 3], OutEdgeArray.tag(slots, true, 40));
    }
}
