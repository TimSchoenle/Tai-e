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
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Supplier;
import java.util.regex.Pattern;

/**
 * The array writer table of the probe snapshot (option
 * {@code probe-array-writers}, read only with {@code probe-snapshot}; a
 * diagnostic, never on in normal runs): which origins added objects to the
 * index pointers of array objects (any context of the array object). The
 * option lists entries separated by {@code |}:
 * <ul>
 *     <li>a site: the text of an array object as the snapshot table
 *     {@value ProbeSnapshot#ARRAYS_BY_SITE} prints it in its first column
 *     ({@code Obj#toString()}), with all white space removed (the option
 *     text is read as YAML, where {@code ": "} and {@code " #"} would end
 *     the value); it names one allocation site, or one mock object, exactly.
 *     The table gets the origins of the arrays of each listed site, in the
 *     order of the option, with the distinct array objects (context
 *     included) that took objects from the origin; a site of which no array
 *     took an offer has one {@code unseen} row, one whose arrays took
 *     nothing new a {@code none} row;</li>
 *     <li>{@code top=N} (at most once): the N origins that added the most
 *     objects to any array, site column {@code top}, with per-origin
 *     counters only (arrays column {@code -}).</li>
 * </ul>
 * An object counts for the first origin that offers it to an index pointer
 * while the pointer neither holds it nor has it pending from an earlier
 * offer. Origins:
 * <ul>
 *     <li>{@code store}: a pointer flow edge from a variable that is the
 *     stored value of an array store statement in its method (the method,
 *     line and statement index of each such statement);</li>
 *     <li>{@code edge:<kind>}: another pointer flow edge (its kind, its
 *     source and, but for {@code ARRAY_STORE} edges, which code added it).
 *     The stores of IR models are such edges: {@code System.arraycopy}
 *     stores from a variable {@code %native-arraycopy-temp<n>} of the
 *     calling method;</li>
 *     <li>{@code plugin}: a direct add of the solver API (the class and
 *     method of the innermost caller outside the solver).</li>
 * </ul>
 * Edges of kind {@code ARRAY_STORE} are not kept (the solver adds them per
 * array store statement and IR model store, and plugins name their source
 * variable), so they never walk the stack; an edge kept without an edge
 * object and not kept here is one of them. Not seen: objects that reach a
 * pointer as a member of a {@code pfg-cycle-collapse} group, and objects
 * that a pointer filter drops after the offer (counted, not taken).
 * <p>
 * The solver calls in only when the option is on; each call first tests
 * whether the target is an array index pointer, then (with listed sites)
 * reads the decision for its array object from an array by object index,
 * made once per object by comparing its text with the listed sites. With the
 * option {@code perf-lazy-writer-origin} a direct add walks the stack for its
 * adder only when it adds an object to an origin's counts, as in
 * {@link FieldWriterTable}.
 */
final class ArrayWriterTable {

    static final String OPTION = "probe-array-writers";

    static final String FILE = "array-writers.tsv";

    static final String HEADER = "site\torigin_kind\torigin\tobjects_added\tarrays";

    private static final String TOP_PREFIX = "top=";

    private static final String TOP_SITE = "top";

    private static final String DIRECT = "plugin";

    private static final String NO_ORIGIN = "-";

    private static final Pattern WHITE_SPACE = Pattern.compile("\\s");

    /** {@link #slotOf}: the target is not recorded. */
    private static final int SKIP = -1;

    /** {@link #slotOf}: the target counts for the top origins only. */
    private static final int TOP_ONLY = -2;

    /** {@link #states}: not decided yet. */
    private static final int UNDECIDED = 0;

    /** {@link #states}: not a listed site; a listed site k is k + 2. */
    private static final int UNLISTED = 1;

    private static final int LISTED_BASE = 2;

    /** The listed sites as given in the option (white space removed). */
    private final List<String> sites;

    /** Whether {@link #sites} is empty (only the top mode is on). */
    private final boolean noSites;

    /** The number of top origins written; 0 if the mode is off. */
    private final int top;

    private final Supplier<PointsToSet> newSet;

    /** Whether a direct add walks the stack only when it counts. */
    private final boolean lazyOrigin;

    /** The stack walks of direct adds so far. */
    private long directWalks;

    /** Per listed site, its origins. */
    private final List<Map<Origin, Counts>> origins;

    /** Per listed site, whether an array of it took an offer. */
    private final boolean[] seen;

    /** The origins of all arrays, with {@code top=N}. */
    private final Map<Origin, long[]> topOrigins = Maps.newMap();

    /** Per object index, the decision of {@link #states} (grows). */
    private int[] states = new int[0];

    /** Per recorded pointer, the objects offered to it and not polled yet. */
    private final Map<Pointer, PointsToSet> pending = new IdentityHashMap<>();

    /** Per kept edge into a recorded pointer, its kind and adder. */
    private final Map<EdgeKey, EdgeInfo> edges = Maps.newMap();

    private ArrayWriterTable(List<String> sites, int top, Supplier<PointsToSet> newSet,
                             boolean lazyOrigin) {
        this.sites = sites;
        this.noSites = sites.isEmpty();
        this.top = top;
        this.newSet = newSet;
        this.lazyOrigin = lazyOrigin;
        this.origins = new ArrayList<>(sites.size());
        for (int i = 0; i < sites.size(); ++i) {
            origins.add(Maps.newMap());
        }
        this.seen = new boolean[sites.size()];
    }

    /**
     * @param value  the option value: sites and at most one {@code top=N}
     *               separated by {@code |}; null when off
     * @param newSet     makes the empty sets that keep the pending offers
     * @param lazyOrigin the value of {@code perf-lazy-writer-origin}
     * @return the table, null when {@code value} is null
     * @throws IllegalArgumentException if an entry is empty, a site is
     *                                  listed twice, or {@code top=} is not
     *                                  followed by a positive number or
     *                                  given twice
     */
    static @Nullable ArrayWriterTable of(@Nullable String value, Supplier<PointsToSet> newSet,
                                         boolean lazyOrigin) {
        if (value == null) {
            return null;
        }
        List<String> sites = new ArrayList<>();
        int top = 0;
        for (String entry : value.split("\\|", -1)) {
            String text = WHITE_SPACE.matcher(entry).replaceAll("");
            if (text.isEmpty()) {
                throw new IllegalArgumentException(
                        OPTION + ": empty entry in '" + value + "'");
            }
            if (text.startsWith(TOP_PREFIX)) {
                if (top != 0) {
                    throw new IllegalArgumentException(
                            OPTION + ": top= given twice in '" + value + "'");
                }
                top = parseTop(text, value);
            } else if (sites.contains(text)) {
                throw new IllegalArgumentException(
                        OPTION + ": site listed twice: '" + text + "'");
            } else {
                sites.add(text);
            }
        }
        return new ArrayWriterTable(List.copyOf(sites), top, newSet, lazyOrigin);
    }

    private static int parseTop(String text, String value) {
        int n;
        try {
            n = Integer.parseInt(text.substring(TOP_PREFIX.length()));
        } catch (NumberFormatException e) {
            throw new IllegalArgumentException(
                    OPTION + ": not top=<number>: '" + text + "' in '" + value + "'", e);
        }
        if (n <= 0) {
            throw new IllegalArgumentException(
                    OPTION + ": top= needs a positive number: '" + text + "'");
        }
        return n;
    }

    /** Forgets what an earlier solve recorded. */
    void reset() {
        origins.forEach(Map::clear);
        Arrays.fill(seen, false);
        topOrigins.clear();
        pending.clear();
        edges.clear();
        directWalks = 0;
    }

    /**
     * @return the index of the listed site of the target's array object,
     * {@link #TOP_ONLY} for another array index pointer when the top mode
     * is on, else {@link #SKIP}
     */
    private int slotOf(Pointer target) {
        if (!(target instanceof ArrayIndex arrayIndex)) {
            return SKIP;
        }
        if (noSites) {
            return TOP_ONLY;
        }
        int state = stateOf(arrayIndex.getArray().getObject());
        if (state >= LISTED_BASE) {
            return state - LISTED_BASE;
        }
        return top != 0 ? TOP_ONLY : SKIP;
    }

    /**
     * @return the decision for the array object, made on its first call
     */
    private int stateOf(Obj array) {
        int index = array.getIndex();
        if (index >= 0 && index < states.length && states[index] != UNDECIDED) {
            return states[index];
        }
        int listed = sites.indexOf(WHITE_SPACE.matcher(array.toString()).replaceAll(""));
        int state = listed >= 0 ? listed + LISTED_BASE : UNLISTED;
        if (index >= 0) {
            if (index >= states.length) {
                states = Arrays.copyOf(states, Math.max(index + 1, states.length * 2));
            }
            states[index] = state;
        }
        return state;
    }

    /**
     * The pointer flow graph took the edge: keeps its kind and adder if its
     * target is a recorded pointer and its kind is not
     * {@code ARRAY_STORE} (the first one per source and target).
     */
    void edgeAdded(PointerFlowEdge edge) {
        if (edge.kind() != FlowKind.ARRAY_STORE && slotOf(edge.target()) != SKIP) {
            edges.computeIfAbsent(new EdgeKey(edge.source(), edge.target()),
                    k -> new EdgeInfo(edge.kind(), FieldWriterTable.adder(ArrayWriterTable.class)));
        }
    }

    /**
     * The objects {@code pts} pass from {@code source} to {@code target}
     * through an edge.
     *
     * @param edge the edge, null for an edge kept without an edge object
     */
    void offerEdge(@Nullable PointerFlowEdge edge, Pointer source, Pointer target,
                   PointsToSet pts) {
        int slot = slotOf(target);
        if (slot == SKIP) {
            return;
        }
        EdgeInfo info = edge != null && edge.kind() == FlowKind.ARRAY_STORE ? null
                : edges.get(new EdgeKey(source, target));
        FlowKind kind = edge != null ? edge.kind()
                : info != null ? info.kind() : FlowKind.ARRAY_STORE;
        String adder = info != null ? info.adder() : FieldWriterTable.SOLVER;
        record(slot, (ArrayIndex) target,
                new Origin(kind.name(), FieldWriterTable.siteOf(source), adder), pts);
    }

    /** The objects {@code pts} are added to {@code target} directly. */
    void offerDirect(Pointer target, PointsToSet pts) {
        int slot = slotOf(target);
        if (slot != SKIP) {
            record(slot, (ArrayIndex) target, lazyOrigin ? null : directOrigin(), pts);
        }
    }

    /**
     * @return the origin of a direct add, from a walk of the stack
     */
    private Origin directOrigin() {
        ++directWalks;
        return new Origin(DIRECT, null, FieldWriterTable.adder(ArrayWriterTable.class));
    }

    /**
     * @return the stack walks of direct adds since the last reset
     */
    long directWalks() {
        return directWalks;
    }

    /** The work list gave the delta of the pointer to the solver. */
    void polled(Pointer pointer) {
        if (slotOf(pointer) != SKIP) {
            pending.remove(pointer);
        }
    }

    /**
     * @param origin the origin of the objects; null for a direct add whose
     *               origin is made only if it counts
     */
    private void record(int slot, ArrayIndex target, @Nullable Origin origin, PointsToSet pts) {
        if (slot >= 0) {
            seen[slot] = true;
        }
        PointsToSet held = target.getPointsToSet();
        PointsToSet offered = pending.computeIfAbsent(target, t -> newSet.get());
        // the objects new to the offers; those held count for no origin
        PointsToSet fresh = offered.addAllDiff(pts);
        long added = 0;
        for (CSObj obj : fresh) {
            if (held == null || !held.contains(obj)) {
                ++added;
            }
        }
        if (added == 0) {
            return;
        }
        Origin counted = origin != null ? origin : directOrigin();
        if (slot >= 0) {
            Counts counts = origins.get(slot).computeIfAbsent(counted, o -> new Counts());
            counts.objects += added;
            counts.arrays.add(target.getArray());
        }
        if (top != 0) {
            topOrigins.computeIfAbsent(counted, o -> new long[1])[0] += added;
        }
    }

    /**
     * Writes {@value #FILE} into {@code dir}: per listed site in the order
     * of the option, its origins by objects added (descending, ties by
     * origin text); then the top origins of all arrays the same way. A file
     * that exists already is not overwritten, and fails the write.
     */
    void write(Path dir) throws IOException {
        try (Writer out = Files.newBufferedWriter(dir.resolve(FILE), StandardCharsets.UTF_8,
                StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
            out.write(HEADER + '\n');
            for (int i = 0; i < sites.size(); ++i) {
                String site = FieldWriterTable.clean(sites.get(i));
                List<Row> rows = new ArrayList<>();
                origins.get(i).forEach((origin, counts) -> rows.add(new Row(describe(origin),
                        counts.objects, Integer.toString(counts.arrays.size()))));
                if (rows.isEmpty()) {
                    out.write(site + '\t' + (seen[i] ? "none" : "unseen") + '\t'
                            + NO_ORIGIN + "\t0\t0\n");
                    continue;
                }
                writeRows(out, site, rows, rows.size());
            }
            if (top != 0) {
                List<Row> rows = new ArrayList<>(topOrigins.size());
                topOrigins.forEach((origin, objects) ->
                        rows.add(new Row(describe(origin), objects[0], NO_ORIGIN)));
                writeRows(out, TOP_SITE, rows, top);
            }
        }
    }

    private static void writeRows(Writer out, String site, List<Row> rows, int limit)
            throws IOException {
        rows.sort(Comparator.comparingLong((Row r) -> -r.objects())
                .thenComparing(r -> r.text()[1]).thenComparing(r -> r.text()[0]));
        for (Row row : rows.subList(0, Math.min(limit, rows.size()))) {
            out.write(site + '\t' + row.text()[0] + '\t' + row.text()[1] + '\t'
                    + row.objects() + '\t' + row.arrays() + '\n');
        }
    }

    /**
     * @return the origin kind and origin text of an origin
     */
    private static String[] describe(Origin origin) {
        if (DIRECT.equals(origin.kind())) {
            return new String[]{DIRECT, FieldWriterTable.clean(origin.adder())};
        }
        String by = FieldWriterTable.SOLVER.equals(origin.adder()) ? ""
                : " by " + FieldWriterTable.clean(origin.adder());
        if (origin.kind().equals(FlowKind.ARRAY_STORE.name())
                && origin.site() instanceof Var var) {
            List<String> stores = new ArrayList<>();
            for (Stmt stmt : var.getMethod().getIR()) {
                if (stmt instanceof StoreArray store && store.getRValue() == var) {
                    stores.add("line " + store.getLineNumber() + " stmt " + store.getIndex());
                }
            }
            if (!stores.isEmpty()) {
                return new String[]{"store", FieldWriterTable.clean(
                        var.getMethod().getSignature() + ' ' + String.join(", ", stores) + by)};
            }
        }
        return new String[]{"edge:" + origin.kind(),
                FieldWriterTable.clean(FieldWriterTable.siteText(origin.site()) + by)};
    }

    /**
     * An origin: the kind (the flow kind of an edge, or {@link #DIRECT}),
     * the site of the source pointer (null for a direct add) and the adder.
     */
    private record Origin(String kind, @Nullable Object site, String adder) {
    }

    /** The objects an origin added to a listed site, and the arrays that took them. */
    private static final class Counts {

        private long objects;

        private final Set<CSObj> arrays = Collections.newSetFromMap(new IdentityHashMap<>());
    }

    /** A written row: the origin kind and text, objects added and the arrays column. */
    private record Row(String[] text, long objects, String arrays) {
    }

    /** An edge by its ends. */
    private record EdgeKey(Pointer source, Pointer target) {
    }

    /** The kind of an edge and the code that added it. */
    private record EdgeInfo(FlowKind kind, String adder) {
    }
}
