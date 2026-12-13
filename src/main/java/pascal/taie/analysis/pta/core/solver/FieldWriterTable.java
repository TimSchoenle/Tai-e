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
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.StaticField;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Supplier;

/**
 * The writer table of the probe snapshot (option
 * {@code probe-field-writers}, read only with {@code probe-snapshot}; a
 * diagnostic, never on in normal runs): for a list of fields given at run
 * time, which origins added objects to their instance-field pointers (any
 * base, any context). An object counts for the first origin that offers it
 * to a pointer while the pointer neither holds it nor has it pending from
 * an earlier offer; the bases column counts the base objects that took at
 * least one object from the origin. Origins:
 * <ul>
 *     <li>{@code store}: a pointer flow edge from a variable that is the
 *     stored value of a store statement of the field in its method (the
 *     method, line and statement index of each such statement);</li>
 *     <li>{@code edge:<kind>}: another pointer flow edge (its kind, its
 *     source and which code added it);</li>
 *     <li>{@code plugin}: a direct add of the solver API (the class and
 *     method of the innermost caller outside the solver).</li>
 * </ul>
 * A listed field that does not resolve has one {@code unresolved} row, one
 * without writers a {@code none} row. Not seen: objects that reach a pointer
 * as a member of a {@code pfg-cycle-collapse} group (which follows the
 * group's set), and objects that a pointer filter drops after the offer
 * (counted, not taken).
 * <p>
 * The solver calls in only when the option is on; each call first compares
 * the field of the target with the listed fields by identity. With the
 * option {@value #LAZY_ORIGIN_OPTION} a direct add walks the stack for its
 * adder only when it adds an object to an origin's counts (the same rows:
 * the walk sees the same frames, as every frame of the table is skipped).
 */
final class FieldWriterTable {

    static final String OPTION = "probe-field-writers";

    /**
     * The option that makes the writer and pool origin tables walk the stack
     * of a direct add only when the add counts for its origin.
     */
    static final String LAZY_ORIGIN_OPTION = "perf-lazy-writer-origin";

    static final String FILE = "field-writers.tsv";

    static final String HEADER = "field\torigin_kind\torigin\tobjects_added\tbases";

    /** The adder of edges and objects added by the solver's own rules. */
    static final String SOLVER = "solver";

    /** The kind text of an edge whose kind was not seen. */
    private static final String UNKNOWN = "?";

    private static final String DIRECT = "plugin";

    private static final String NO_ORIGIN = "-";

    private static final String SOLVER_CLASS = DefaultSolver.class.getName();

    private static final String SOLVER_INTERFACE = Solver.class.getName();

    /** Packages of the frames that never name an adder. */
    private static final List<String> SKIPPED_PACKAGES = List.of(
            "pascal.taie.analysis.pta.pts.", "pascal.taie.analysis.pta.core.cs.",
            "pascal.taie.util.", "java.", "jdk.");

    private static final StackWalker WALKER = StackWalker.getInstance();

    /** The fields as given in the option, in its order. */
    private final List<String> names;

    /** The resolved fields by index of {@link #names}; null if unresolved. */
    private final @Nullable JField[] fields;

    private final Supplier<PointsToSet> newSet;

    /** Whether a direct add walks the stack only when it counts. */
    private final boolean lazyOrigin;

    /** The stack walks of direct adds so far. */
    private long directWalks;

    /** Per listed field, its origins. */
    private final List<Map<Origin, Counts>> origins;

    /** Per listed pointer, the objects offered to it and not polled yet. */
    private final Map<Pointer, PointsToSet> pending = new IdentityHashMap<>();

    /** Per edge into a listed pointer, its kind and adder. */
    private final Map<EdgeKey, EdgeInfo> edges = Maps.newMap();

    private FieldWriterTable(List<String> names, @Nullable JField[] fields,
                             Supplier<PointsToSet> newSet, boolean lazyOrigin) {
        this.names = names;
        this.fields = fields;
        this.newSet = newSet;
        this.lazyOrigin = lazyOrigin;
        this.origins = new ArrayList<>(names.size());
        for (int i = 0; i < names.size(); ++i) {
            origins.add(Maps.newMap());
        }
    }

    /**
     * @param value  the option value: {@code owner#field} entries separated
     *               by {@code |}, the owner a class name; null when off
     * @param newSet     makes the empty sets that keep the pending offers
     * @param lazyOrigin the value of {@value #LAZY_ORIGIN_OPTION}
     * @return the table of the listed fields, null when {@code value} is
     * null
     * @throws IllegalArgumentException if an entry is not of that form
     */
    static @Nullable FieldWriterTable of(@Nullable String value, ClassHierarchy hierarchy,
                                         Supplier<PointsToSet> newSet, boolean lazyOrigin) {
        if (value == null) {
            return null;
        }
        List<String> names = new ArrayList<>();
        for (String entry : value.split("\\|")) {
            String name = entry.trim();
            int hash = name.indexOf('#');
            if (hash <= 0 || hash == name.length() - 1 || name.indexOf('#', hash + 1) >= 0) {
                throw new IllegalArgumentException(
                        OPTION + ": not owner#field: '" + entry + "' in '" + value + "'");
            }
            names.add(name);
        }
        @Nullable JField[] fields = new JField[names.size()];
        for (int i = 0; i < names.size(); ++i) {
            String name = names.get(i);
            int hash = name.indexOf('#');
            fields[i] = resolve(hierarchy.getClass(name.substring(0, hash)),
                    name.substring(hash + 1));
        }
        return new FieldWriterTable(List.copyOf(names), fields, newSet, lazyOrigin);
    }

    /**
     * @return the field of that name declared in the class or the nearest
     * superclass, null if none
     */
    private static @Nullable JField resolve(@Nullable JClass owner, String name) {
        for (JClass c = owner; c != null; c = c.getSuperClass()) {
            JField field = c.getDeclaredField(name);
            if (field != null && !field.isStatic()) {
                return field;
            }
        }
        return null;
    }

    /** Forgets what an earlier solve recorded. */
    void reset() {
        origins.forEach(Map::clear);
        pending.clear();
        edges.clear();
        directWalks = 0;
    }

    /**
     * @return the index of the target's field among the listed fields, or
     * -1 if the target is not an instance field of one of them
     */
    private int indexOf(Pointer target) {
        if (target instanceof InstanceField instanceField) {
            JField field = instanceField.getField();
            for (int i = 0; i < fields.length; ++i) {
                if (fields[i] == field) {
                    return i;
                }
            }
        }
        return -1;
    }

    /**
     * The pointer flow graph took the edge: keeps its kind and adder if its
     * target is a listed pointer (the first one per source and target).
     */
    void edgeAdded(PointerFlowEdge edge) {
        if (indexOf(edge.target()) >= 0) {
            edges.computeIfAbsent(new EdgeKey(edge.source(), edge.target()),
                    k -> new EdgeInfo(edge.kind(), adder()));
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
        int index = indexOf(target);
        if (index < 0) {
            return;
        }
        EdgeInfo info = edges.get(new EdgeKey(source, target));
        String kind = edge != null ? edge.kind().name()
                : info != null ? info.kind().name() : UNKNOWN;
        String adder = info != null ? info.adder() : UNKNOWN;
        record(index, (InstanceField) target, new Origin(kind, siteOf(source), adder), pts);
    }

    /** The objects {@code pts} are added to {@code target} directly. */
    void offerDirect(Pointer target, PointsToSet pts) {
        int index = indexOf(target);
        if (index >= 0) {
            record(index, (InstanceField) target, lazyOrigin ? null : directOrigin(), pts);
        }
    }

    /**
     * @return the origin of a direct add, from a walk of the stack
     */
    private Origin directOrigin() {
        ++directWalks;
        return new Origin(DIRECT, null, adder());
    }

    /**
     * @return the stack walks of direct adds since the last reset
     */
    long directWalks() {
        return directWalks;
    }

    /** The work list gave the delta of the pointer to the solver. */
    void polled(Pointer pointer) {
        if (indexOf(pointer) >= 0) {
            pending.remove(pointer);
        }
    }

    /**
     * @param origin the origin of the objects; null for a direct add whose
     *               origin is made only if it counts
     */
    private void record(int index, InstanceField target, @Nullable Origin origin,
                        PointsToSet pts) {
        PointsToSet held = target.getPointsToSet();
        PointsToSet offered = pending.computeIfAbsent(target, t -> newSet.get());
        long added = 0;
        for (CSObj obj : pts) {
            if ((held == null || !held.contains(obj)) && offered.addObject(obj)) {
                ++added;
            }
        }
        if (added != 0) {
            Origin counted = origin != null ? origin : directOrigin();
            Counts counts = origins.get(index).computeIfAbsent(counted, o -> new Counts());
            counts.objects += added;
            counts.bases.add(target.getBase());
        }
    }

    /**
     * @return the site of a source pointer, without its context: the
     * variable, the field, the array object or the mock description
     */
    static Object siteOf(Pointer source) {
        if (source instanceof CSVar var) {
            return var.getVar();
        } else if (source instanceof InstanceField field) {
            return field.getField();
        } else if (source instanceof StaticField field) {
            return field.getField();
        } else if (source instanceof ArrayIndex array) {
            return array.getArray().getObject();
        } else if (source instanceof MockPointer mock) {
            return mock.getDescriptor().description();
        } else {
            return source.getClass().getName();
        }
    }

    /**
     * @return the class and method of the innermost caller outside the
     * solver, its pointer elements, the points-to sets and the JDK;
     * {@link #SOLVER} if the solver's main loop comes first
     */
    private static String adder() {
        return adder(FieldWriterTable.class);
    }

    /**
     * @param table the writer table that asks (its frames are passed
     *              through, as those of this class)
     * @return what {@link #adder()} returns, asked from {@code table}
     */
    static String adder(Class<?> table) {
        return WALKER.walk(frames -> frames
                .filter(f -> !f.getClassName().equals(FieldWriterTable.class.getName())
                        && !f.getClassName().equals(table.getName()))
                .filter(f -> !isPassedThrough(f))
                .findFirst()
                .map(f -> f.getClassName().startsWith(SOLVER_CLASS) ? SOLVER
                        : f.getClassName() + '#' + f.getMethodName())
                .orElse(SOLVER));
    }

    /**
     * @return whether a frame never names an adder: a frame of the solver
     * other than its main loop, or of a skipped package
     */
    private static boolean isPassedThrough(StackWalker.StackFrame frame) {
        String name = frame.getClassName();
        if (name.startsWith(SOLVER_CLASS)) {
            return !"analyze".equals(frame.getMethodName());
        }
        if (name.equals(SOLVER_INTERFACE)) {
            return true;
        }
        for (String skipped : SKIPPED_PACKAGES) {
            if (name.startsWith(skipped)) {
                return true;
            }
        }
        return false;
    }

    /**
     * Writes {@value #FILE} into {@code dir}: per listed field in the order
     * of the option, its origins by objects added (descending, ties by
     * origin text). A file that exists already is not overwritten, and
     * fails the write.
     */
    void write(Path dir) throws IOException {
        try (Writer out = Files.newBufferedWriter(dir.resolve(FILE), StandardCharsets.UTF_8,
                StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
            out.write(HEADER + '\n');
            for (int i = 0; i < names.size(); ++i) {
                String name = clean(names.get(i));
                JField field = fields[i];
                if (field == null) {
                    out.write(name + "\tunresolved\t" + NO_ORIGIN + "\t0\t0\n");
                    continue;
                }
                List<Row> rows = new ArrayList<>();
                origins.get(i).forEach((origin, counts) ->
                        rows.add(new Row(describe(origin, field), counts)));
                if (rows.isEmpty()) {
                    out.write(name + "\tnone\t" + NO_ORIGIN + "\t0\t0\n");
                    continue;
                }
                rows.sort(Comparator.comparingLong((Row r) -> -r.counts().objects)
                        .thenComparing(r -> r.text()[1]));
                for (Row row : rows) {
                    out.write(name + '\t' + row.text()[0] + '\t' + row.text()[1] + '\t'
                            + row.counts().objects + '\t' + row.counts().bases.size() + '\n');
                }
            }
        }
    }

    /**
     * @return the origin kind and origin text of an origin of objects in
     * {@code field}
     */
    private static String[] describe(Origin origin, JField field) {
        if (DIRECT.equals(origin.kind())) {
            return new String[]{DIRECT, clean(origin.adder())};
        }
        String by = SOLVER.equals(origin.adder()) ? "" : " by " + clean(origin.adder());
        boolean storeKind = origin.kind().equals(FlowKind.INSTANCE_STORE.name())
                || origin.kind().equals(UNKNOWN);
        if (storeKind && origin.site() instanceof Var var) {
            List<String> stores = new ArrayList<>();
            for (Stmt stmt : var.getMethod().getIR()) {
                if (stmt instanceof StoreField store && store.getRValue() == var
                        && store.getFieldRef().resolveNullable() == field) {
                    stores.add("line " + store.getLineNumber() + " stmt " + store.getIndex());
                }
            }
            if (!stores.isEmpty()) {
                return new String[]{"store", clean(var.getMethod().getSignature() + ' '
                        + String.join(", ", stores) + by)};
            }
        }
        return new String[]{"edge:" + origin.kind(), clean(siteText(origin.site()) + by)};
    }

    static String siteText(@Nullable Object site) {
        if (site instanceof Var var) {
            return "var " + var.getName() + " in " + var.getMethod().getSignature();
        } else if (site instanceof JField field) {
            return "field " + field.getSignature();
        } else {
            return String.valueOf(site);
        }
    }

    /**
     * @return the text without tabs and line breaks (keys keep their
     * column)
     */
    static String clean(String text) {
        return text.replace('\t', ' ').replace('\n', ' ').replace('\r', ' ');
    }

    /**
     * An origin: the kind (the flow kind of an edge, {@link #UNKNOWN} if
     * not seen, or {@link #DIRECT}), the site of the source pointer (null
     * for a direct add) and the adder.
     */
    private record Origin(String kind, @Nullable Object site, String adder) {
    }

    /** The objects an origin added, and the bases that took them. */
    private static final class Counts {

        private long objects;

        private final Set<CSObj> bases = Collections.newSetFromMap(new IdentityHashMap<>());
    }

    /** A written row: the origin kind and text, and its counts. */
    private record Row(String[] text, Counts counts) {
    }

    /** An edge by its ends. */
    private record EdgeKey(Pointer source, Pointer target) {
    }

    /** The kind of an edge and the code that added it. */
    private record EdgeInfo(FlowKind kind, String adder) {
    }
}
