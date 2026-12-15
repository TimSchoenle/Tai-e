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

import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.CallHub;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.StaticField;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

/**
 * The escape tables of the probe snapshot (option {@code probe-escape-edges},
 * read only with {@code probe-snapshot}; a diagnostic, never on in normal
 * runs): which pointer flow edges move reflection member objects between
 * pointers of a member type and pointers of another type. A member object is
 * a mock object whose allocation is a {@link ClassMember} and whose type is
 * {@code java.lang.reflect.Method}, {@code Field} or {@code Constructor}; a
 * member type is one of those three classes or an array of one
 * ({@code Executable}, {@code AccessibleObject}, {@code Member},
 * {@code Object} and type variables are not). The declared type of a pointer
 * is the type of its variable or field, the element type of an array index
 * pointer's array object, for a call hub relay the type of the call site's
 * argument (or result) it relays, else the pointer's own type.
 * <ul>
 *     <li>{@value #EDGES}: edges from a member-typed pointer to a pointer of
 *     another declared type;</li>
 *     <li>{@value #RETURNS}: edges from a pointer of another declared type
 *     to a member-typed pointer (casts and loads back);</li>
 *     <li>{@value #ARRAY_EDGES} and {@value #ARRAY_RETURNS}: the same edges
 *     counted by the array objects of a member array type they carry
 *     ({@code Method[]} and the like, whose elements the array store filter
 *     keeps to members);</li>
 *     <li>{@value #SOURCES}: per table its {@link #TOP} source sites by the
 *     largest number one of their rows carried.</li>
 * </ul>
 * An edge carries the member objects that its target holds and its source
 * holds too (the fixed point does not say which edge brought an object
 * first). Rows are per pair of sites (variable, field, array object, relay,
 * mock description; contexts merged) and edge kind: the largest number
 * carried by one CS edge of the pair, the largest target set of those edges
 * and the CS edges that carried any; the {@link #TOP} rows of the largest
 * number carried are written (ties by the row text).
 * <p>
 * Cost: one pass over all pointers and their out edges, then one
 * membership test per counted object: per escape edge one per member object
 * of the source, per return edge one per object of the target. The edges are
 * scanned in descending order of those set sizes; once the tests of a table
 * would pass the cap, the scan of that table stops ({@value #SCAN} says how
 * far each got: source pointers, edges scanned, distinct rows before the
 * cut to {@link #TOP}, tests, cap, whether the scan completed, time). Each
 * table has its own cap.
 */
final class EscapeEdgeTable {

    static final String OPTION = "probe-escape-edges";

    static final String EDGES = "escape-edges.tsv";

    static final String RETURNS = "escape-returns.tsv";

    static final String ARRAY_EDGES = "escape-array-edges.tsv";

    static final String ARRAY_RETURNS = "escape-array-returns.tsv";

    static final String SOURCES = "escape-sources.tsv";

    static final String SCAN = "escape-scan.tsv";

    static final String HEADER = "source\ttarget\tedge_kind\tmember_mocks_carried"
            + "\ttarget_set_size\tcs_edges";

    static final String ARRAY_HEADER = "source\ttarget\tedge_kind\tmember_arrays_carried"
            + "\ttarget_set_size\tcs_edges";

    static final String SOURCES_HEADER = "table\tsource\trows\tmax_carried\tcs_edges";

    static final String SCAN_HEADER = "table\tsource_pointers\tedges_scanned\trows"
            + "\ttests\tcap\tcomplete\tms";

    /** The rows written per table. */
    static final int TOP = 50;

    private static final long NANOS_PER_MS = 1_000_000L;

    private static final Set<String> MEMBER_CLASSES = Set.of(
            ClassNames.METHOD, ClassNames.FIELD, ClassNames.CONSTRUCTOR);

    /** {@link #memberStates}: bits; 0 = not decided yet. */
    private static final byte DECIDED = 1;

    private static final byte MOCK = 2;

    private static final byte ARRAY = 4;

    private final CSManager csManager;

    private final long cap;

    /** Per object index, whether the object is a member object (grows). */
    private byte[] memberStates = new byte[0];

    private EscapeEdgeTable(CSManager csManager, long cap) {
        this.csManager = csManager;
        this.cap = cap;
    }

    /**
     * Writes {@value #EDGES}, {@value #RETURNS}, {@value #ARRAY_EDGES},
     * {@value #ARRAY_RETURNS}, {@value #SOURCES} and {@value #SCAN} into
     * {@code dir} (files that exist already fail the write).
     *
     * @param cap the most membership tests per table, positive
     * @return the scan line for the log
     */
    static String write(Path dir, CSManager csManager, long cap) throws IOException {
        if (cap <= 0) {
            throw new IllegalArgumentException(OPTION + ": the cap must be positive: " + cap);
        }
        EscapeEdgeTable table = new EscapeEdgeTable(csManager, cap);
        List<Scan> scans = new ArrayList<>(4);
        for (boolean arrays : new boolean[]{false, true}) {
            Scan escapes = table.scanEscapes(arrays);
            writeRows(dir, escapes, arrays ? ARRAY_HEADER : HEADER);
            scans.add(escapes);
            Scan returns = table.scanReturns(arrays);
            writeRows(dir, returns, arrays ? ARRAY_HEADER : HEADER);
            scans.add(returns);
        }
        try (Writer out = open(dir.resolve(SOURCES))) {
            out.write(SOURCES_HEADER + '\n');
            for (Scan scan : scans) {
                writeSources(out, scan);
            }
        }
        StringBuilder log = new StringBuilder();
        try (Writer out = open(dir.resolve(SCAN))) {
            out.write(SCAN_HEADER + '\n');
            for (Scan scan : scans) {
                String line = scan.line(cap);
                out.write(line + '\n');
                log.append(log.isEmpty() ? "" : "; ").append(line.replace('\t', ' '));
            }
        }
        return log.toString();
    }

    private Stream<Pointer> allPointers() {
        return Stream.concat(csManager.pointers(), csManager.mockPointers());
    }

    // ---------- the two scans ----------

    private Scan scanEscapes(boolean arrays) {
        long start = System.nanoTime();
        Scan scan = new Scan(arrays ? ARRAY_EDGES : EDGES);
        List<Pointer> sources = new ArrayList<>(allPointers()
                .filter(p -> isMemberType(declaredType(p)) && sizeOf(p) > 0)
                .toList());
        sources.sort(Comparator.comparingInt((Pointer p) -> -sizeOf(p)));
        outer:
        for (Pointer source : sources) {
            CSObj[] members = membersOf(source.getPointsToSet(), arrays);
            if (members.length == 0) {
                continue;
            }
            ++scan.sources;
            for (PointerFlowEdge edge : source.getOutEdges()) {
                Pointer target = edge.target();
                PointsToSet targetSet = target.getPointsToSet();
                if (isMemberType(declaredType(target)) || targetSet == null
                        || targetSet.isEmpty()) {
                    continue;
                }
                if (scan.tests + members.length > cap) {
                    scan.complete = false;
                    break outer;
                }
                scan.tests += members.length;
                ++scan.edges;
                int carried = 0;
                for (CSObj obj : members) {
                    if (targetSet.contains(obj)) {
                        ++carried;
                    }
                }
                scan.add(source, target, edge.kind(), carried, targetSet.size());
            }
        }
        scan.nanos = System.nanoTime() - start;
        return scan;
    }

    private Scan scanReturns(boolean arrays) {
        long start = System.nanoTime();
        Scan scan = new Scan(arrays ? ARRAY_RETURNS : RETURNS);
        List<PointerFlowEdge> candidates = new ArrayList<>();
        allPointers().forEach(source -> {
            if (sizeOf(source) == 0 || isMemberType(declaredType(source))) {
                return;
            }
            ++scan.sources;
            for (PointerFlowEdge edge : source.getOutEdges()) {
                Pointer target = edge.target();
                if (sizeOf(target) > 0 && isMemberType(declaredType(target))) {
                    candidates.add(edge);
                }
            }
        });
        candidates.sort(Comparator.comparingInt((PointerFlowEdge e) -> -sizeOf(e.target())));
        for (PointerFlowEdge edge : candidates) {
            PointsToSet targetSet = edge.target().getPointsToSet();
            PointsToSet sourceSet = edge.source().getPointsToSet();
            int size = targetSet.size();
            if (scan.tests + size > cap) {
                scan.complete = false;
                break;
            }
            scan.tests += size;
            ++scan.edges;
            int carried = 0;
            for (CSObj obj : targetSet) {
                if (isMember(obj, arrays) && sourceSet.contains(obj)) {
                    ++carried;
                }
            }
            scan.add(edge.source(), edge.target(), edge.kind(), carried, size);
        }
        scan.nanos = System.nanoTime() - start;
        return scan;
    }

    private static int sizeOf(Pointer pointer) {
        PointsToSet pts = pointer.getPointsToSet();
        return pts == null ? 0 : pts.size();
    }

    private CSObj[] membersOf(PointsToSet pts, boolean arrays) {
        CSObj[] members = new CSObj[pts.size()];
        int count = 0;
        for (CSObj obj : pts) {
            if (isMember(obj, arrays)) {
                members[count++] = obj;
            }
        }
        return Arrays.copyOf(members, count);
    }

    // ---------- members and declared types ----------

    /**
     * @return whether the object is a member object, decided once per
     * object
     */
    private boolean isMember(CSObj csObj, boolean arrays) {
        Obj obj = csObj.getObject();
        int index = obj.getIndex();
        int state;
        if (index >= 0 && index < memberStates.length && memberStates[index] != 0) {
            state = memberStates[index];
        } else {
            state = DECIDED | (isMemberObj(obj) ? MOCK : 0)
                    | (isMemberArrayObj(obj) ? ARRAY : 0);
            if (index >= 0) {
                if (index >= memberStates.length) {
                    memberStates = Arrays.copyOf(memberStates,
                            Math.max(index + 1, memberStates.length * 2));
                }
                memberStates[index] = (byte) state;
            }
        }
        return (state & (arrays ? ARRAY : MOCK)) != 0;
    }

    /**
     * @return whether the object is an array whose type is a member type
     */
    static boolean isMemberArrayObj(Obj obj) {
        return obj.getType() instanceof ArrayType && isMemberType(obj.getType());
    }

    static boolean isMemberObj(Obj obj) {
        return obj instanceof MockObj
                && obj.getAllocation() instanceof ClassMember
                && MEMBER_CLASSES.contains(obj.getType().getName());
    }

    /**
     * @return whether the type is a member class or an array of one
     */
    static boolean isMemberType(Type type) {
        Type base = type instanceof ArrayType array ? array.baseType() : type;
        return base instanceof ClassType && MEMBER_CLASSES.contains(base.getName());
    }

    static Type declaredType(Pointer pointer) {
        if (pointer instanceof CSVar var) {
            return var.getVar().getType();
        } else if (pointer instanceof InstanceField field) {
            return field.getField().getType();
        } else if (pointer instanceof StaticField field) {
            return field.getField().getType();
        } else if (pointer instanceof ArrayIndex index) {
            Type arrayType = index.getArray().getObject().getType();
            return arrayType instanceof ArrayType array ? array.elementType() : index.getType();
        } else if (pointer instanceof MockPointer mock
                && mock.getAllocation() instanceof CallHub.RelaySlot slot) {
            Invoke invoke = slot.hub().getInvoke();
            Var relayed = slot.position() >= 0
                    ? invoke.getInvokeExp().getArg(slot.position()) : invoke.getResult();
            return relayed != null ? relayed.getType() : pointer.getType();
        } else {
            return pointer.getType();
        }
    }

    // ---------- sites and rows ----------

    /**
     * @return the site of a pointer, without its context: the variable, the
     * field, the array object, the relayed position of a call hub relay or
     * the mock description
     */
    private static Object siteOf(Pointer pointer) {
        if (pointer instanceof MockPointer mock
                && mock.getAllocation() instanceof CallHub.RelaySlot slot) {
            return new RelaySite(slot.hub().getInvoke(), slot.position());
        }
        return FieldWriterTable.siteOf(pointer);
    }

    static String siteText(Object site) {
        if (site instanceof Var var) {
            return "var " + var.getName() + " in " + var.getMethod().getSignature();
        } else if (site instanceof JField field) {
            return "field " + field.getSignature();
        } else if (site instanceof Obj obj) {
            return "array " + obj;
        } else if (site instanceof RelaySite relay) {
            Invoke invoke = relay.invoke();
            return "relay " + (relay.position() >= 0 ? "arg " + relay.position() : "result")
                    + " at " + invoke.getContainer().getSignature() + " stmt "
                    + invoke.getIndex() + " line " + invoke.getLineNumber();
        } else {
            return "mock " + site;
        }
    }

    private static void writeRows(Path dir, Scan scan, String header) throws IOException {
        List<Row> rows = new ArrayList<>(scan.rows.size());
        scan.rows.forEach((key, counts) -> rows.add(new Row(
                FieldWriterTable.clean(siteText(key.source())),
                FieldWriterTable.clean(siteText(key.target())), key.kind().name(), counts)));
        rows.sort(Comparator.comparingLong((Row r) -> -r.counts()[0])
                .thenComparing(Row::source).thenComparing(Row::target)
                .thenComparing(Row::kind));
        try (Writer out = open(dir.resolve(scan.table))) {
            out.write(header + '\n');
            for (Row row : rows.subList(0, Math.min(TOP, rows.size()))) {
                long[] c = row.counts();
                out.write(row.source() + '\t' + row.target() + '\t' + row.kind() + '\t'
                        + c[0] + '\t' + c[1] + '\t' + c[2] + '\n');
            }
        }
    }

    /**
     * Writes the {@link #TOP} source sites of a scan by the largest number
     * one of their rows carried (ties by more rows, then the text): their
     * rows and the CS edges of those rows.
     */
    private static void writeSources(Writer out, Scan scan) throws IOException {
        Map<Object, long[]> perSource = Maps.newMap();
        scan.rows.forEach((key, counts) -> {
            long[] source = perSource.computeIfAbsent(key.source(), s -> new long[3]);
            ++source[0];
            source[1] = Math.max(source[1], counts[0]);
            source[2] += counts[2];
        });
        List<Map.Entry<String, long[]>> sources = new ArrayList<>(perSource.size());
        perSource.forEach((site, counts) ->
                sources.add(Map.entry(FieldWriterTable.clean(siteText(site)), counts)));
        sources.sort(Comparator.comparingLong((Map.Entry<String, long[]> e) -> -e.getValue()[1])
                .thenComparingLong(e -> -e.getValue()[0]).thenComparing(Map.Entry::getKey));
        for (Map.Entry<String, long[]> e : sources.subList(0, Math.min(TOP, sources.size()))) {
            long[] c = e.getValue();
            out.write(scan.table + '\t' + e.getKey() + '\t' + c[0] + '\t' + c[1] + '\t' + c[2]
                    + '\n');
        }
    }

    private static Writer open(Path file) throws IOException {
        return Files.newBufferedWriter(file, StandardCharsets.UTF_8,
                StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE);
    }

    /** The relayed position of a call hub relay: an argument index or -1. */
    private record RelaySite(Invoke invoke, int position) {
    }

    /** A row key: the sites of both ends and the edge kind. */
    private record Key(Object source, Object target, FlowKind kind) {
    }

    /** A written row: per {@link Scan#rows} counts. */
    private record Row(String source, String target, String kind, long[] counts) {
    }

    /** The state of one scan. */
    private static final class Scan {

        /** The file of the scan's rows. */
        private final String table;

        /** Per key: largest carried, largest target set, CS edges. */
        private final Map<Key, long[]> rows = Maps.newMap();

        private long sources;

        private long edges;

        private long tests;

        private boolean complete = true;

        private long nanos;

        Scan(String table) {
            this.table = table;
        }

        void add(Pointer source, Pointer target, FlowKind kind, int carried, int targetSize) {
            if (carried == 0) {
                return;
            }
            long[] counts = rows.computeIfAbsent(
                    new Key(siteOf(source), siteOf(target), kind), k -> new long[3]);
            counts[0] = Math.max(counts[0], carried);
            counts[1] = Math.max(counts[1], targetSize);
            ++counts[2];
        }

        String line(long cap) {
            return table + '\t' + sources + '\t' + edges + '\t' + rows.size()
                    + '\t' + tests + '\t' + cap + '\t' + (complete ? "yes" : "no")
                    + '\t' + nanos / NANOS_PER_MS;
        }
    }
}
