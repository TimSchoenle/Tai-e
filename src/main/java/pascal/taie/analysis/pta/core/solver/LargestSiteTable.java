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

package pascal.taie.analysis.pta.core.solver;

import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.PriorityQueue;
import java.util.Set;

/**
 * The largest-sites table of the probe snapshot (option {@value #OPTION},
 * read only with {@code probe-snapshot}; a diagnostic, never on in normal
 * runs): at the write, the objects of the N largest points-to sets of all
 * pointers, grouped by allocation key, with the objects and the distinct
 * heap contexts of each group. Allocation keys:
 * <ul>
 *     <li>{@code new}: the allocation site of a {@link NewObj};</li>
 *     <li>{@code meta}: the declaring class of the member of a mock object
 *     whose allocation is a class member (the reflection meta objects),
 *     with the descriptor;</li>
 *     <li>{@code mock}: the descriptor of another mock object, with its
 *     allocation when that is a statement (a site), else with its
 *     type;</li>
 *     <li>{@code other}: the object class and the type (constant and
 *     merged objects).</li>
 * </ul>
 * Nothing is recorded during the solve.
 */
final class LargestSiteTable {

    static final String OPTION = "probe-largest-sites";

    static final String FILE = "largest-sites.tsv";

    static final String HEADER = "rank\tpointer\tpts_size\tkey_kind\tkey\ttype\tobjects\theap_contexts";

    private LargestSiteTable() {
    }

    /**
     * @return the {@code n} pointers with the largest points-to sets, in
     * descending order of size (ties in the order of
     * {@link CSManager#pointers()}); pointers without a set are left out
     */
    static List<Pointer> largest(CSManager csManager, int n) {
        // a min-heap of the n largest seen so far; of two equal sizes the
        // later pointer is the smaller, so the earlier one stays
        PriorityQueue<Ranked> heap = new PriorityQueue<>(Comparator
                .comparingInt(Ranked::size).thenComparing(Ranked::order, Comparator.reverseOrder()));
        long order = 0;
        for (Pointer pointer : (Iterable<Pointer>) csManager.pointers()::iterator) {
            PointsToSet pts = pointer.getPointsToSet();
            if (pts == null) {
                continue;
            }
            Ranked ranked = new Ranked(pointer, pts.size(), order++);
            if (heap.size() < n) {
                heap.add(ranked);
            } else if (n > 0 && heap.comparator().compare(ranked, heap.peek()) > 0) {
                heap.poll();
                heap.add(ranked);
            }
        }
        List<Ranked> ranked = new ArrayList<>(heap);
        ranked.sort(Collections.reverseOrder(heap.comparator()));
        List<Pointer> pointers = new ArrayList<>(ranked.size());
        for (Ranked r : ranked) {
            pointers.add(r.pointer());
        }
        return pointers;
    }

    /**
     * Writes {@value #FILE} into {@code dir}: per pointer of the
     * {@code n} largest points-to sets (rank 1 the largest) its groups by
     * allocation key, in descending order of objects (ties by key). A file
     * that exists already fails the write.
     */
    static void write(Path dir, CSManager csManager, int n) throws IOException {
        try (Writer out = Files.newBufferedWriter(dir.resolve(FILE), StandardCharsets.UTF_8,
                StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
            out.write(HEADER + '\n');
            int rank = 0;
            for (Pointer pointer : largest(csManager, n)) {
                ++rank;
                PointsToSet pts = pointer.getPointsToSet();
                if (pts == null) {
                    continue;
                }
                String prefix = rank + "\t" + FieldWriterTable.clean(pointer.toString())
                        + '\t' + pts.size() + '\t';
                for (Group group : groups(pts)) {
                    out.write(prefix + group.kind + '\t' + FieldWriterTable.clean(group.key)
                            + '\t' + FieldWriterTable.clean(group.type) + '\t' + group.objects
                            + '\t' + group.contexts.size() + '\n');
                }
            }
        }
    }

    private static List<Group> groups(PointsToSet pts) {
        Map<String, Group> groups = Maps.newLinkedHashMap();
        for (CSObj csObj : pts) {
            Obj obj = csObj.getObject();
            String kind = keyKind(obj);
            String key = key(obj);
            String type = obj.getType().getName();
            Group group = groups.computeIfAbsent(kind + '\t' + key + '\t' + type,
                    k -> new Group(kind, key, type));
            ++group.objects;
            group.contexts.add(csObj.getContext());
        }
        List<Group> sorted = new ArrayList<>(groups.values());
        sorted.sort(Comparator.comparingLong((Group g) -> -g.objects)
                .thenComparing(g -> g.kind).thenComparing(g -> g.key).thenComparing(g -> g.type));
        return sorted;
    }

    private static String keyKind(Obj obj) {
        if (obj instanceof NewObj) {
            return "new";
        } else if (obj instanceof MockObj mock) {
            return mock.getAllocation() instanceof ClassMember ? "meta" : "mock";
        } else {
            return "other";
        }
    }

    private static String key(Obj obj) {
        if (obj instanceof NewObj) {
            return obj.toString();
        } else if (obj instanceof MockObj mock) {
            String desc = mock.getDescriptor().string();
            Object alloc = mock.getAllocation();
            if (alloc instanceof ClassMember member) {
                return member.getDeclaringClass().getName() + ' ' + desc;
            } else if (alloc instanceof Stmt stmt) {
                return desc + " at " + MemberDoorTable.siteText(stmt);
            } else {
                return desc;
            }
        } else {
            return obj.getClass().getSimpleName();
        }
    }

    private record Ranked(Pointer pointer, int size, long order) {
    }

    /** One allocation key of one pointer: its objects and heap contexts. */
    private static final class Group {

        private final String kind;

        private final String key;

        private final String type;

        private long objects;

        private final Set<Context> contexts = Sets.newSet();

        private Group(String kind, String key, String type) {
            this.kind = kind;
            this.key = key;
            this.type = type;
        }
    }
}
