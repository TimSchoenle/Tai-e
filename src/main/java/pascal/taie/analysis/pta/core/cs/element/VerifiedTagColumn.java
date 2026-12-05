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

/**
 * A column that starts with codes of two bits and does everything in a
 * column of bytes as well, checking that the answers are the same.
 */
final class VerifiedTagColumn extends OutEdgeArray.TagColumn {

    private final OutEdgeArray.TagColumn bytes;

    private VerifiedTagColumn(int capacity, Object firstTag) {
        super(capacity, firstTag, true);
        bytes = new OutEdgeArray.TagColumn(capacity, firstTag, false);
    }

    private VerifiedTagColumn(VerifiedTagColumn column, int capacity) {
        super(column, capacity);
        bytes = column.bytes.copy(capacity);
    }

    static OutEdgeArray.TagColumn of(int capacity, Object firstTag) {
        return new VerifiedTagColumn(capacity, firstTag);
    }

    @Override
    OutEdgeArray.TagColumn copy(int capacity) {
        VerifiedTagColumn copy = new VerifiedTagColumn(this, capacity);
        for (int entry = 0; entry < capacity; entry++) {
            copy.code(entry);
        }
        return copy;
    }

    @Override
    int code(int entry) {
        int code = super.code(entry);
        check(code == bytes.code(entry));
        return code;
    }

    @Override
    Object tag(int entry) {
        Object tag = super.tag(entry);
        check(tag == bytes.tag(entry));
        return tag;
    }

    @Override
    void setCode(int entry, int code) {
        super.setCode(entry, code);
        bytes.setCode(entry, code);
        // and the entries that may share a byte with it
        int first = entry & ~3;
        for (int i = first; i < first + 4 && i < bytes.byteLength(); i++) {
            code(i);
        }
    }

    @Override
    int codeOf(Object tag, int entry, int capacity) {
        int code = super.codeOf(tag, entry, capacity);
        check(code == bytes.codeOf(tag, entry, capacity));
        return code;
    }

    private static void check(boolean equal) {
        if (!equal) {
            throw new IllegalStateException("tag codes of two bits give another answer");
        }
    }
}
