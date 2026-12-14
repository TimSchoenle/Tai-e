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

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.Map;

/**
 * The pool-origin table of the probe snapshot (option {@value #OPTION},
 * read only with {@code probe-snapshot}; a diagnostic, never on in normal
 * runs): for a list of owners given at run time, which origins offered
 * objects of which kind to their pointers, and at the write the largest
 * points-to set of all pointers by object kind. Owners:
 * <ul>
 *     <li>{@code owner#field}: the instance-field pointers of the field
 *     (declared in the class or a superclass), any base and context;</li>
 *     <li>{@code array:<type>}: the index pointers of every array object of
 *     that array type ({@code java.lang.Object[]});</li>
 *     <li>{@code mock:<description>}: the mock pointers of that description
 *     ({@code CallHubRelay});</li>
 *     <li>{@value #DEFAULT}: {@value #DEFAULT_OWNERS}.</li>
 * </ul>
 * An object counts for an origin when the origin offers it to an owner
 * pointer that does not hold it yet. Unlike {@link FieldWriterTable} no
 * pending set is kept (one counter map, nothing per object): an object
 * that two origins offer before the pointer is polled counts for both, so
 * the counts are offers of objects new to the pointer, an upper bound of
 * the objects each origin added first. Origins as in
 * {@link FieldWriterTable}: the flow kind of the edge, the site of its
 * source and the code that added the edge, or {@code plugin} with the
 * code of a direct add. Object kinds: {@code Method}, {@code Field},
 * {@code Constructor}, {@code Class} (by the object's type), {@code array}
 * and {@code other}.
 * <p>
 * The solver calls in only when the option is on. With the option
 * {@code perf-lazy-writer-origin} a direct add walks the stack for its adder
 * only when it offers an object new to the pointer, as in
 * {@link FieldWriterTable}.
 */
final class PoolOriginTable {

    private static final Logger logger = LoggerFactory.getLogger(PoolOriginTable.class);

    static final String OPTION = "probe-pool-origins";

    static final String FILE = "pool-origins.tsv";

    static final String HEADER = "owner\tobject_kind\torigin_kind\torigin\tobjects_offered_new";

    static final String DEFAULT = "default";

    static final String DEFAULT_OWNERS = "mock:CallHubRelay|array:java.lang.Object[]|java.lang.Class#signers";

    /** The owner text of the rows of the largest points-to set. */
    static final String LARGEST = "largest";

    private static final String ARRAY_PREFIX = "array:";

    private static final String MOCK_PREFIX = "mock:";

    private static final String DIRECT = "plugin";

    private static final String UNKNOWN = "?";

    /** The object kinds, by index. */
    private static final List<String> KINDS = List.of(
            "Method", "Field", "Constructor", "Class", "array", "other");

    private static final List<String> KIND_TYPES = List.of(
            "java.lang.reflect.Method", "java.lang.reflect.Field",
            "java.lang.reflect.Constructor", "java.lang.Class");

    private static final int ARRAY_KIND = 4;

    private static final int OTHER_KIND = 5;

    /** The origin-kind text of the row of an owner field not in the world. */
    static final String ABSENT = "absent";

    /** The owners as given that resolved, in their order. */
    private final List<String> names;

    /** Per owner: the field, the array type name or the mock text. */
    private final Object[] keys;

    /** The owner fields as given that are not in the world, in their order. */
    private final List<String> absent;

    /** Per owner, per origin, the objects offered new by kind. */
    private final List<Map<Origin, long[]>> origins;

    /** Per edge into an owner pointer, its kind and adder. */
    private final Map<EdgeKey, EdgeInfo> edges = Maps.newMap();

    /** Whether a direct add walks the stack only when it counts. */
    private final boolean lazyOrigin;

    /** The stack walks of direct adds so far. */
    private long directWalks;

    private PoolOriginTable(List<String> names, Object[] keys, List<String> absent,
                            boolean lazyOrigin) {
        this.names = names;
        this.keys = keys;
        this.absent = absent;
        this.lazyOrigin = lazyOrigin;
        this.origins = new ArrayList<>(names.size());
        for (int i = 0; i < names.size(); ++i) {
            origins.add(Maps.newMap());
        }
    }

    /**
     * @param value      the option value: owners separated by {@code |}, or
     *                   {@value #DEFAULT}; null when off
     * @param lazyOrigin the value of {@code perf-lazy-writer-origin}
     * @return the table, null when {@code value} is null; an
     * {@code owner#field} whose instance field is not in the world (the
     * default {@code java.lang.Class#signers} of a JDK 17 world) is left out
     * with one warning and gets the row {@value #ABSENT} in the table
     * @throws IllegalArgumentException if an owner is not of a known form
     */
    static @Nullable PoolOriginTable of(@Nullable String value, ClassHierarchy hierarchy,
                                        boolean lazyOrigin) {
        if (value == null) {
            return null;
        }
        String owners = DEFAULT.equals(value.trim()) ? DEFAULT_OWNERS : value;
        List<String> names = new ArrayList<>();
        List<Object> keys = new ArrayList<>();
        List<String> absent = new ArrayList<>();
        for (String entry : owners.split("\\|")) {
            String name = entry.trim();
            Object key;
            if (name.startsWith(ARRAY_PREFIX) && name.endsWith("[]")) {
                key = name.substring(ARRAY_PREFIX.length());
            } else if (name.startsWith(MOCK_PREFIX) && name.length() > MOCK_PREFIX.length()) {
                key = new MockKey(name.substring(MOCK_PREFIX.length()));
            } else {
                key = resolve(hierarchy, name, value);
                if (key == null) {
                    logger.warn("{}: owner {} left out, no such instance field in the world",
                            OPTION, name);
                    absent.add(name);
                    continue;
                }
            }
            names.add(name);
            keys.add(key);
        }
        return new PoolOriginTable(List.copyOf(names), keys.toArray(), List.copyOf(absent),
                lazyOrigin);
    }

    /**
     * @return the instance field {@code name} names, declared in its class
     * or a superclass, or null when the world has no such field
     * @throws IllegalArgumentException if {@code name} is not owner#field
     */
    private static @Nullable JField resolve(ClassHierarchy hierarchy, String name, String value) {
        int hash = name.indexOf('#');
        if (hash <= 0 || hash == name.length() - 1 || name.indexOf('#', hash + 1) >= 0) {
            throw new IllegalArgumentException(OPTION + ": not owner#field, array:<type>[] or"
                    + " mock:<description>: '" + name + "' in '" + value + "'");
        }
        for (JClass c = hierarchy.getClass(name.substring(0, hash)); c != null;
             c = c.getSuperClass()) {
            JField field = c.getDeclaredField(name.substring(hash + 1));
            if (field != null && !field.isStatic()) {
                return field;
            }
        }
        return null;
    }

    /** Forgets what an earlier solve recorded. */
    void reset() {
        origins.forEach(Map::clear);
        edges.clear();
        directWalks = 0;
    }

    /**
     * @return the index of the first owner of {@code target}, or -1
     */
    private int indexOf(Pointer target) {
        for (int i = 0; i < keys.length; ++i) {
            Object key = keys[i];
            if (key instanceof JField field) {
                if (target instanceof InstanceField f && f.getField() == field) {
                    return i;
                }
            } else if (key instanceof MockKey mock) {
                if (target instanceof MockPointer m
                        && m.getDescriptor().description().equals(mock.description())) {
                    return i;
                }
            } else if (target instanceof ArrayIndex array
                    && array.getArray().getObject().getType().getName().equals(key)) {
                return i;
            }
        }
        return -1;
    }

    /** The pointer flow graph took {@code edge}: keeps its kind and adder. */
    void edgeAdded(PointerFlowEdge edge) {
        if (indexOf(edge.target()) >= 0) {
            edges.computeIfAbsent(new EdgeKey(edge.source(), edge.target()),
                    k -> new EdgeInfo(edge.kind(), FieldWriterTable.adder(PoolOriginTable.class)));
        }
    }

    /**
     * The objects {@code pts} pass from {@code source} to {@code target}.
     *
     * @param edge the edge, null for an edge kept without an edge object
     */
    void offerEdge(@Nullable PointerFlowEdge edge, Pointer source, Pointer target,
                   PointsToSet pts) {
        int index = indexOf(target);
        if (index < 0) {
            return;
        }
        EdgeInfo info = edges.get(new EdgeKey(source, target));
        String kind = edge != null ? edge.kind().name()
                : info != null ? info.kind().name() : UNKNOWN;
        String adder = info != null ? info.adder() : UNKNOWN;
        record(index, target, new Origin("edge:" + kind,
                FieldWriterTable.siteText(FieldWriterTable.siteOf(source)), adder), pts);
    }

    /** The objects {@code pts} are added to {@code target} directly. */
    void offerDirect(Pointer target, PointsToSet pts) {
        int index = indexOf(target);
        if (index >= 0) {
            record(index, target, lazyOrigin ? null : directOrigin(), pts);
        }
    }

    /**
     * @return the origin of a direct add, from a walk of the stack
     */
    private Origin directOrigin() {
        ++directWalks;
        return new Origin(DIRECT, FieldWriterTable.adder(PoolOriginTable.class), "");
    }

    /**
     * @return the stack walks of direct adds since the last reset
     */
    long directWalks() {
        return directWalks;
    }

    /**
     * @param origin the origin of the objects; null for a direct add whose
     *               origin is made only if it counts
     */
    private void record(int index, Pointer target, @Nullable Origin origin, PointsToSet pts) {
        PointsToSet held = target.getPointsToSet();
        long[] counts = null;
        for (CSObj obj : pts) {
            if (held == null || !held.contains(obj)) {
                if (counts == null) {
                    Origin counted = origin != null ? origin : directOrigin();
                    counts = origins.get(index).computeIfAbsent(counted,
                            o -> new long[KINDS.size()]);
                }
                ++counts[kindOf(obj.getObject().getType())];
            }
        }
    }

    static int kindOf(Type type) {
        if (type instanceof ArrayType) {
            return ARRAY_KIND;
        }
        int kind = KIND_TYPES.indexOf(type.getName());
        return kind >= 0 ? kind : OTHER_KIND;
    }

    /**
     * Writes {@value #FILE} into {@code dir}: per owner in the order of the
     * option, its origins and object kinds by objects (descending, ties by
     * text); then one row {@value #ABSENT} per owner field not in the world;
     * then the rows of owner {@value #LARGEST}: the largest points-to
     * set of all pointers, once per object kind, the origin column naming
     * the pointer. A file that exists already fails the write.
     */
    void write(Path dir, CSManager csManager) throws IOException {
        try (Writer out = Files.newBufferedWriter(dir.resolve(FILE), StandardCharsets.UTF_8,
                StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
            out.write(HEADER + '\n');
            for (int i = 0; i < names.size(); ++i) {
                String name = FieldWriterTable.clean(names.get(i));
                List<String[]> rows = new ArrayList<>();
                origins.get(i).forEach((origin, counts) -> {
                    for (int k = 0; k < counts.length; ++k) {
                        if (counts[k] != 0) {
                            rows.add(new String[]{KINDS.get(k), origin.kind(),
                                    FieldWriterTable.clean(origin.text()), Long.toString(counts[k])});
                        }
                    }
                });
                if (rows.isEmpty()) {
                    out.write(name + "\t-\tnone\t-\t0\n");
                    continue;
                }
                rows.sort(Comparator.comparingLong((String[] r) -> -Long.parseLong(r[3]))
                        .thenComparing(r -> r[2]).thenComparing(r -> r[0]));
                for (String[] row : rows) {
                    out.write(name + '\t' + String.join("\t", row) + '\n');
                }
            }
            for (String name : absent) {
                out.write(FieldWriterTable.clean(name) + "\t-\t" + ABSENT + "\t-\t0\n");
            }
            writeLargest(out, csManager);
        }
    }

    private static void writeLargest(Writer out, CSManager csManager) throws IOException {
        Pointer largest = null;
        int size = -1;
        for (Pointer pointer : (Iterable<Pointer>) csManager.pointers()::iterator) {
            PointsToSet pts = pointer.getPointsToSet();
            if (pts != null && pts.size() > size) {
                largest = pointer;
                size = pts.size();
            }
        }
        if (largest == null) {
            out.write(LARGEST + "\t-\tnone\t-\t0\n");
            return;
        }
        long[] counts = new long[KINDS.size()];
        PointsToSet pts = largest.getPointsToSet();
        if (pts != null) {
            pts.forEach(obj -> ++counts[kindOf(obj.getObject().getType())]);
        }
        String text = FieldWriterTable.clean(largest.toString());
        for (int k = 0; k < counts.length; ++k) {
            if (counts[k] != 0) {
                out.write(LARGEST + '\t' + KINDS.get(k) + "\tpointer\t" + text + '\t'
                        + counts[k] + '\n');
            }
        }
    }

    /**
     * An origin: its kind text, the source site text (or the adder of a
     * direct add) and the adder of the edge (empty for a direct add).
     */
    private record Origin(String kind, String site, String adder) {

        String text() {
            return adder.isEmpty() || FieldWriterTable.SOLVER.equals(adder)
                    ? site : site + " by " + adder;
        }
    }

    private record MockKey(String description) {
    }

    private record EdgeKey(Pointer source, Pointer target) {
    }

    private record EdgeInfo(FlowKind kind, String adder) {
    }
}
