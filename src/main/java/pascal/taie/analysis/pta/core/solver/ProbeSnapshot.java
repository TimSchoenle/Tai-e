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
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.CSCallGraph;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.StaticField;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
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
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.PriorityQueue;
import java.util.function.Function;

/**
 * The solver state written when a time limit stops the solve (option
 * {@code probe-snapshot}, a diagnostic of runs that do not converge). Each
 * table is one tab-separated file with a header line; the top tables hold
 * the {@link #TOP} rows of the largest value of their sort column, in
 * descending order of it (ties in key order; which of the keys tied at the
 * cut get in is not defined). Each table is counted in one pass over the
 * solver state into one identity map by method, call site, field or type
 * (one {@code long[]} per key), written, and dropped before the next:
 * <ul>
 *     <li>{@value #SUMMARY}: the solver's progress counters at the stop;</li>
 *     <li>{@value #CONTEXT_KINDS}: the reachable CS methods by the kind of
 *     their context;</li>
 *     <li>{@value #CONTEXTS}: per method its reachable CS methods, in total
 *     and by kind;</li>
 *     <li>{@value #EDGES_BY_SITE}: CS call edges per call site (the
 *     {@link Invoke}, summed over its contexts);</li>
 *     <li>{@value #EDGES_BY_CALLEE}: CS call edges per callee method;</li>
 *     <li>{@value #PTS_BY_METHOD}: per method the CS variables and the sum
 *     and maximum of their points-to set sizes;</li>
 *     <li>{@value #PTS_BY_FIELD}: the same per field (instance and static),
 *     per array object type and per mock pointer description;</li>
 *     <li>{@value #PENDING}: the pending pointers of the work list per
 *     owner (the method of a variable, the field, the array type or the
 *     mock description);</li>
 *     <li>{@value #ARRAYS_BY_SITE}: per array object (its allocation site
 *     or mock, summed over its heap contexts) its element type, its CS
 *     array objects with an index pointer, the sum and maximum of their
 *     index set sizes and their out edges (the loads and model copies
 *     that read them);</li>
 *     <li>{@value #ARRAY_ACCESS_SITES}: per array store and load statement
 *     the CS variables of its base, the arrays they point to (summed), the
 *     stored or loaded value's set sizes (summed) and, per context, the
 *     product of the two (summed), with whether the option
 *     {@code array-self-stores} leaves the store out.</li>
 * </ul>
 * The growth of the last interval is not kept: the progress lines of the
 * log give it for the totals.
 */
final class ProbeSnapshot {

    /** The rows of each top table. */
    static final int TOP = 2000;

    static final String SUMMARY = "summary.tsv";

    static final String CONTEXT_KINDS = "context-kinds.tsv";

    static final String CONTEXTS = "contexts-per-method.tsv";

    static final String EDGES_BY_SITE = "edges-per-site.tsv";

    static final String EDGES_BY_CALLEE = "edges-per-callee.tsv";

    static final String PTS_BY_METHOD = "pts-per-method.tsv";

    static final String PTS_BY_FIELD = "pts-per-field.tsv";

    static final String PENDING = "pending-per-owner.tsv";

    static final String ARRAYS_BY_SITE = "arrays-per-site.tsv";

    static final String ARRAY_ACCESS_SITES = "array-access-sites.tsv";

    /** The self-store column of a load, and of a store with the option off. */
    static final String NOT_ASKED = "-";

    /** The context kinds, in the column order of {@value #CONTEXTS}. */
    static final List<String> KINDS = List.of(
            "empty", "call-site", "object", "type", "creation", "mixed", "other");

    private static final int EMPTY = 0;

    private static final int MIXED = 5;

    private static final int OTHER = 6;

    private final Path dir;

    private final CSManager csManager;

    private final CSCallGraph callGraph;

    /** The decider of the option {@code array-self-stores}; null when off. */
    private final @Nullable ArraySelfStores selfStores;

    private ProbeSnapshot(Path dir, CSManager csManager, CSCallGraph callGraph,
                          @Nullable ArraySelfStores selfStores) {
        this.dir = dir;
        this.csManager = csManager;
        this.callGraph = callGraph;
        this.selfStores = selfStores;
    }

    /**
     * Writes every table into {@code dir} (made if missing; a table file
     * that exists already is not overwritten, and fails the write).
     *
     * @param summary the solver's counters at the stop, in their order,
     *                each a name and a value
     * @param workList the work list whose pending pointers are counted
     * @param selfStores the decider of the option {@code array-self-stores}
     *                   (null when off), asked for the stores written to
     *                   {@value #ARRAY_ACCESS_SITES}
     */
    static void write(Path dir, CSManager csManager, CSCallGraph callGraph,
                      List<String[]> summary, WorkList workList,
                      @Nullable ArraySelfStores selfStores) throws IOException {
        Files.createDirectories(dir);
        ProbeSnapshot snapshot = new ProbeSnapshot(dir, csManager, callGraph, selfStores);
        snapshot.writeSummary(summary);
        snapshot.writeContexts();
        snapshot.writeEdgesPerCallee();
        snapshot.writeEdgesPerSite();
        snapshot.writePointsToPerMethod();
        snapshot.writePointsToPerField();
        snapshot.writePending(workList);
        snapshot.writeArraysPerSite();
        snapshot.writeArrayAccessSites();
    }

    private void writeSummary(List<String[]> summary) throws IOException {
        try (Writer out = open(SUMMARY)) {
            out.write("counter\tvalue\n");
            for (String[] row : summary) {
                out.write(clean(row[0]) + '\t' + clean(row[1]) + '\n');
            }
        }
    }

    // ---------- contexts ----------

    private void writeContexts() throws IOException {
        int kinds = KINDS.size();
        long[] byKind = new long[kinds];
        // per method: total, then one column per kind
        Map<JMethod, long[]> perMethod = new IdentityHashMap<>();
        callGraph.reachableMethods().forEach(csMethod -> {
            int kind = kindOf(csMethod.getContext());
            ++byKind[kind];
            long[] row = perMethod.computeIfAbsent(csMethod.getMethod(),
                    m -> new long[1 + kinds]);
            ++row[0];
            ++row[1 + kind];
        });
        try (Writer out = open(CONTEXT_KINDS)) {
            out.write("kind\tcs_methods\n");
            for (int k = 0; k < kinds; ++k) {
                out.write(KINDS.get(k) + '\t' + byKind[k] + '\n');
            }
        }
        StringBuilder header = new StringBuilder("method\tcontexts");
        for (String kind : KINDS) {
            header.append('\t').append(kind);
        }
        writeTop(CONTEXTS, header.toString(), perMethod, 0, ProbeSnapshot::methodKey);
    }

    /**
     * @return the kind of a context: {@link #EMPTY} without elements, else
     * the kind its elements share ({@link #MIXED} when they differ)
     */
    static int kindOf(Context context) {
        int length = context.getLength();
        if (length == 0) {
            return EMPTY;
        }
        int kind = elementKind(context.getElementAt(0));
        for (int i = 1; i < length; ++i) {
            if (elementKind(context.getElementAt(i)) != kind) {
                return MIXED;
            }
        }
        return kind;
    }

    private static int elementKind(Object element) {
        if (element instanceof Invoke) {
            return 1;
        } else if (element instanceof Obj || element instanceof CSObj) {
            return 2;
        } else if (element instanceof Type) {
            return 3;
        } else if (element instanceof LambdaCreation) {
            return 4;
        } else {
            return OTHER;
        }
    }

    // ---------- call edges ----------

    private void writeEdgesPerCallee() throws IOException {
        // per callee: CS edges, CS methods with an edge
        Map<JMethod, long[]> perCallee = new IdentityHashMap<>();
        callGraph.reachableMethods().forEach(csMethod -> {
            int count = csMethod.getEdgeCount();
            if (count > 0) {
                long[] row = perCallee.computeIfAbsent(csMethod.getMethod(),
                        m -> new long[2]);
                row[0] += count;
                ++row[1];
            }
        });
        writeTop(EDGES_BY_CALLEE, "callee\tcs_edges\tcs_callees", perCallee, 0,
                ProbeSnapshot::methodKey);
    }

    private void writeEdgesPerSite() throws IOException {
        Map<Invoke, long[]> perSite = new IdentityHashMap<>();
        callGraph.reachableMethods().forEach(csMethod -> {
            for (Edge<CSCallSite, CSMethod> edge : csMethod.getEdges()) {
                ++perSite.computeIfAbsent(edge.getCallSite().getCallSite(),
                        s -> new long[1])[0];
            }
        });
        writeTop(EDGES_BY_SITE, "caller\tsite\tline\tinvoked\tcs_edges", perSite, 0,
                site -> methodKey(site.getContainer()) + '\t' + site.getIndex()
                        + '\t' + site.getLineNumber() + '\t'
                        + clean(site.getMethodRef().toString()));
    }

    // ---------- points-to sets ----------

    private void writePointsToPerMethod() throws IOException {
        // per key: pointers, sum of sizes, max size
        Map<JMethod, long[]> perMethod = new IdentityHashMap<>();
        for (CSVar var : csManager.getCSVars()) {
            add(perMethod.computeIfAbsent(var.getVar().getMethod(), m -> new long[3]),
                    var);
        }
        writeTop(PTS_BY_METHOD, "method\tcs_vars\tpts_sum\tpts_max", perMethod, 1,
                ProbeSnapshot::methodKey);
    }

    private void writePointsToPerField() throws IOException {
        Map<Object, long[]> perOwner = new IdentityHashMap<>();
        for (InstanceField field : csManager.getInstanceFields()) {
            add(perOwner.computeIfAbsent(field.getField(), f -> new long[3]), field);
        }
        for (StaticField field : csManager.getStaticFields()) {
            add(perOwner.computeIfAbsent(field.getField(), f -> new long[3]), field);
        }
        for (ArrayIndex array : csManager.getArrayIndexes()) {
            add(perOwner.computeIfAbsent(array.getArray().getObject().getType(),
                    t -> new long[3]), array);
        }
        Map<String, long[]> perMock = Maps.newMap();
        csManager.mockPointers().forEach(mock -> add(perMock.computeIfAbsent(
                mock.getDescriptor().description(), d -> new long[3]), mock));
        perMock.forEach((description, row) -> perOwner.put(new MockKey(description), row));
        writeTop(PTS_BY_FIELD, "kind\towner\tpointers\tpts_sum\tpts_max", perOwner, 1,
                ProbeSnapshot::ownerKey);
    }

    private static void add(long[] row, Pointer pointer) {
        PointsToSet pts = pointer.getPointsToSet();
        int size = pts == null ? 0 : pts.size();
        ++row[0];
        row[1] += size;
        row[2] = Math.max(row[2], size);
    }

    // ---------- pending work ----------

    private void writePending(WorkList workList) throws IOException {
        Map<Object, long[]> perOwner = new IdentityHashMap<>();
        Map<String, long[]> perMock = Maps.newMap();
        workList.forEachPendingPointer(pointer -> {
            Object owner = ownerOf(pointer);
            long[] row = owner instanceof String description
                    ? perMock.computeIfAbsent(description, d -> new long[1])
                    : perOwner.computeIfAbsent(owner, o -> new long[1]);
            ++row[0];
        });
        perMock.forEach((description, row) -> perOwner.put(new MockKey(description), row));
        writeTop(PENDING, "kind\towner\tpending", perOwner, 0, ProbeSnapshot::ownerKey);
    }

    /**
     * @return the owner a pointer is counted under: the method of a
     * variable, the field, the type of an array object, the description of
     * a mock pointer (a string), else the pointer's class
     */
    private static Object ownerOf(Pointer pointer) {
        if (pointer instanceof CSVar var) {
            return var.getVar().getMethod();
        } else if (pointer instanceof InstanceField field) {
            return field.getField();
        } else if (pointer instanceof StaticField field) {
            return field.getField();
        } else if (pointer instanceof ArrayIndex array) {
            return array.getArray().getObject().getType();
        } else if (pointer instanceof MockPointer mock) {
            return mock.getDescriptor().description();
        } else {
            return pointer.getClass();
        }
    }

    // ---------- arrays ----------

    private void writeArraysPerSite() throws IOException {
        // per array object: CS arrays, sum of index set sizes, max size, out edges
        Map<Obj, long[]> perObject = new IdentityHashMap<>();
        for (ArrayIndex array : csManager.getArrayIndexes()) {
            long[] row = perObject.computeIfAbsent(array.getArray().getObject(),
                    o -> new long[4]);
            add(row, array);
            row[3] += array.getOutDegree();
        }
        writeTop(ARRAYS_BY_SITE,
                "object\telement_type\tcs_arrays\tpts_sum\tpts_max\tload_out_edges",
                perObject, 1, obj -> clean(obj.toString()) + '\t' + elementTypeName(obj));
    }

    private static String elementTypeName(Obj obj) {
        Type type = obj.getType();
        return clean(type instanceof ArrayType array
                ? array.elementType().getName() : type.getName());
    }

    private void writeArrayAccessSites() throws IOException {
        // per statement: CS bases, sum of base set sizes, sum of value set
        // sizes, sum over contexts of base size times value size
        Map<Stmt, long[]> perSite = new IdentityHashMap<>();
        for (Var base : csManager.getVars()) {
            for (StoreArray store : base.getStoreArrays()) {
                perSite.put(store, accessRow(base, store.getRValue()));
            }
            for (LoadArray load : base.getLoadArrays()) {
                perSite.put(load, accessRow(base, load.getLValue()));
            }
        }
        writeTop(ARRAY_ACCESS_SITES, "method\tstmt\tline\tkind\tself_store_skipped"
                        + "\tstatement\tcs_bases\tbase_fanout\tset_size\tfanout_x_set",
                perSite, 3, this::accessKey);
    }

    /**
     * @return the row of an access with base {@code base} and stored or
     * loaded variable {@code value}, counted over the CS variables of both
     */
    private long[] accessRow(Var base, Var value) {
        long[] row = new long[4];
        Map<Context, Integer> valueSizes = Maps.newMap();
        for (CSVar csValue : csManager.getCSVarsOf(value)) {
            int size = sizeOf(csValue);
            valueSizes.put(csValue.getContext(), size);
            row[2] += size;
        }
        for (CSVar csBase : csManager.getCSVarsOf(base)) {
            int size = sizeOf(csBase);
            ++row[0];
            row[1] += size;
            row[3] += (long) size * valueSizes.getOrDefault(csBase.getContext(), 0);
        }
        return row;
    }

    private static int sizeOf(Pointer pointer) {
        PointsToSet pts = pointer.getPointsToSet();
        return pts == null ? 0 : pts.size();
    }

    /**
     * @return the key text of an access statement; a store is decided by
     * {@link ArraySelfStores#skips} here when the solve has not asked yet
     */
    private String accessKey(Stmt stmt) {
        String kind;
        String skipped;
        Var base;
        if (stmt instanceof StoreArray store) {
            kind = "store";
            skipped = selfStores == null ? NOT_ASKED : selfStores.skips(store) ? "yes" : "no";
            base = store.getArrayAccess().getBase();
        } else {
            kind = "load";
            skipped = NOT_ASKED;
            base = ((LoadArray) stmt).getArrayAccess().getBase();
        }
        return methodKey(base.getMethod()) + '\t' + stmt.getIndex() + '\t' + stmt.getLineNumber()
                + '\t' + kind + '\t' + skipped + '\t' + clean(stmt.toString());
    }

    /** A mock pointer description as an owner key. */
    private record MockKey(String description) {
    }

    private static String ownerKey(Object owner) {
        if (owner instanceof JMethod method) {
            return "method\t" + methodKey(method);
        } else if (owner instanceof JField field) {
            return (field.isStatic() ? "static-field\t" : "instance-field\t")
                    + clean(field.getSignature());
        } else if (owner instanceof Type type) {
            return "array\t" + clean(type.getName());
        } else if (owner instanceof MockKey mock) {
            return "mock\t" + clean(mock.description());
        } else if (owner instanceof Class<?> c) {
            return "other\t" + clean(c.getName());
        } else {
            return "other\t" + clean(owner.toString());
        }
    }

    private static String methodKey(JMethod method) {
        return clean(method.getSignature());
    }

    // ---------- output ----------

    /**
     * Writes the {@link #TOP} rows of the largest value in column
     * {@code sortColumn}, one line per key: the key text, then the values.
     */
    private <K> void writeTop(String name, String header, Map<K, long[]> rows,
                              int sortColumn, Function<K, String> keyText)
            throws IOException {
        // a min-heap of the largest TOP values seen so far
        PriorityQueue<Map.Entry<K, long[]>> top = new PriorityQueue<>(TOP + 1,
                Comparator.comparingLong(e -> e.getValue()[sortColumn]));
        for (Map.Entry<K, long[]> entry : rows.entrySet()) {
            if (top.size() < TOP
                    || entry.getValue()[sortColumn] > top.element().getValue()[sortColumn]) {
                // a copy: the entries of an identity map's iterator are views
                top.add(Map.entry(entry.getKey(), entry.getValue()));
                if (top.size() > TOP) {
                    top.poll();
                }
            }
        }
        List<Row> sorted = new ArrayList<>(top.size());
        for (Map.Entry<K, long[]> entry : top) {
            sorted.add(new Row(keyText.apply(entry.getKey()), entry.getValue()));
        }
        sorted.sort(Comparator.comparingLong((Row r) -> -r.values()[sortColumn])
                .thenComparing(Row::key));
        try (Writer out = open(name)) {
            out.write(header + '\n');
            for (Row row : sorted) {
                StringBuilder line = new StringBuilder(row.key());
                for (long v : row.values()) {
                    line.append('\t').append(v);
                }
                out.write(line.append('\n').toString());
            }
        }
    }

    /** A written row of a top table: its key text and its values. */
    private record Row(String key, long[] values) {
    }

    private Writer open(String name) throws IOException {
        return Files.newBufferedWriter(dir.resolve(name),
                StandardCharsets.UTF_8, StandardOpenOption.CREATE_NEW,
                StandardOpenOption.WRITE);
    }

    /**
     * @return the text without tabs and line breaks (keys keep their
     * column)
     */
    private static String clean(String text) {
        return text.replace('\t', ' ').replace('\n', ' ').replace('\r', ' ');
    }
}
