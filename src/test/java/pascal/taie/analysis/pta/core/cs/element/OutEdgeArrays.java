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

import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.TypeFilter;

import java.lang.reflect.Field;
import java.util.function.Consumer;

/**
 * Reads the layout of out-edge arrays (see {@link OutEdgeArray}) for tests,
 * from the field values.
 */
public final class OutEdgeArrays {

    private OutEdgeArrays() {
    }

    private static Object field(Object owner, String name) {
        try {
            Field field = owner.getClass().getDeclaredField(name);
            field.setAccessible(true);
            return field.get(owner);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    /**
     * @return the codes of a split array with a tag column, else null.
     */
    public static byte[] codes(Object[] slots) {
        return slots[0] instanceof OutEdgeArray.TagColumn column
                ? (byte[]) field(column, "codes") : null;
    }

    /**
     * @return the tags of a split array with a tag column, else null.
     */
    public static Object[] tags(Object[] slots) {
        return slots[0] instanceof OutEdgeArray.TagColumn column
                ? (Object[]) field(column, "tags") : null;
    }

    private static boolean isTag(Object tag) {
        return tag instanceof TypeFilter.EdgeTag
                || tag instanceof FlowKind kind && kind != FlowKind.OTHER;
    }

    private static boolean isSplit(Object[] slots) {
        return slots[0] != null && !(slots[0] instanceof Pointer)
                && !(slots[0] instanceof PointerFlowEdge);
    }

    /**
     * @return the number of entries the array has room for.
     */
    public static int capacity(Object[] slots) {
        return isSplit(slots) ? slots.length - 1 : slots.length / 2;
    }

    public static boolean wellFormed(Object[] slots) {
        return wellFormed(slots, tag -> { });
    }

    /**
     * @param tags gets the tag of every target
     * @return whether the array is a sequence of entries with nothing after
     * the first unused one. Paired: an edge object and null, or a target and
     * a tag. Split: an edge object with code 0, or a target with the one tag
     * or the code of a tag, the tags being distinct objects.
     */
    public static boolean wellFormed(Object[] slots, Consumer<Object> tags) {
        boolean split = isSplit(slots);
        if (split ? slots.length % 4 != 0 : slots.length % 2 != 0) {
            return false;
        }
        byte[] codes = codes(slots);
        Object[] column = tags(slots);
        if (codes != null && (codes.length != slots.length - 1 || !distinctTags(column))) {
            return false;
        }
        boolean unused = false;
        int capacity = capacity(slots);
        for (int i = 0; i < capacity; i++) {
            Object first = slots[split ? i + 1 : 2 * i];
            boolean target = first instanceof Pointer;
            if (first == null) {
                unused = true;
            } else if (unused || !target && !(first instanceof PointerFlowEdge)) {
                return false;
            }
            if (codes != null && !target && codes[i] != 0) {
                return false;
            }
            Object tag = !split ? slots[2 * i + 1]
                    : !target ? null : codes == null ? slots[0] : column[codes[i] & 0xFF];
            if (target ? !isTag(tag) : tag != null) {
                return false;
            }
            if (target) {
                tags.accept(tag);
            }
        }
        return true;
    }

    private static boolean distinctTags(Object[] tags) {
        if (tags[0] != null) {
            return false;
        }
        for (int i = 1; i < tags.length; i++) {
            if (tags[i] == null) {
                continue;
            }
            if (!isTag(tags[i]) || i > 1 && tags[i - 1] == null) {
                return false;
            }
            for (int j = 1; j < i; j++) {
                if (tags[i] == tags[j]) {
                    return false;
                }
            }
        }
        return true;
    }
}
