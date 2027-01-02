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

import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.plugin.CompositePlugin;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.analysis.pta.pts.PointsToSetHolder;
import pascal.taie.analysis.pta.pts.PointsToSetInterner;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;

import org.jspecify.annotations.Nullable;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Supplier;
import java.util.stream.Stream;

/**
 * The option {@code pfg-plugin-flows}: the pointer flow edges and the objects
 * that no statement of a method body and no stored call edge gives, each with
 * its {@link Origin}, for a reader of the result that walks back over the
 * flows: the edges and objects of plugins, and those the solver adds by a
 * {@link Rule} of its own.
 * <p>
 * The solver's one way to add edges ({@link DefaultSolver}'s
 * {@code addToPFG}) and its one way to add objects without an edge call this
 * class, so a plugin is covered without a change of its own. The plugin is
 * the one whose callback {@link CompositePlugin} runs. A callback may make a
 * method reachable, whose own statements the solver then processes at once,
 * or release the returns of a call; these are nobody's flows
 * ({@link #withoutPlugin}). A statement that stands in no body is not
 * ordinary: its flows are kept whenever they come, those of a load, a store
 * or a call long after the callback that gave it.
 * <p>
 * Not kept, as the result holds them: the edges of the statements in the
 * bodies, those between the arguments, parameters, returns and results of
 * the stored call edges but
 * {@link pascal.taie.analysis.graph.callgraph.CallKind#OTHER} ones, the
 * objects of allocations and constants, and the receivers that such a call
 * edge passes into {@code this}.
 * <p>
 * An edge is kept if the graph took it or its transfer; an edge the graph
 * held already with that transfer is explained by its first adder. An edge
 * that is kept and that a statement gives as well stays here.
 * <p>
 * An edge costs 12 bytes: the indexes of its pointers and the number of what
 * else is known of it ({@link Tag}), of which there are few; with the option
 * {@code pfg-plugin-flows-on-disk} they stand in a file. A reader with
 * little memory asks per source ({@link #forEachFlowFrom}).
 */
public class PluginFlows {

    /**
     * Why an edge or an object is there.
     */
    public enum Rule {

        /** A plugin added it by itself. */
        PLUGIN,

        /**
         * A load, a store or a call that stands in no body gave it: one of a
         * plugin, or the solver's call of {@code Finalizer.register}.
         */
        ADDED_STATEMENT,

        /**
         * A call of a getter reads the field (options
         * {@code trivial-getters}, {@code getter-inlining}).
         */
        GETTER_LOAD,

        /**
         * An argument or the receiver is the result of the call (option
         * {@code identity-call-passthrough}, {@code identity-call-receiver},
         * {@code identity-call-or-null}).
         */
        PASSED_ARGUMENT,

        /**
         * A call of {@code Object.clone()} gives a copy (option
         * {@code copies-per-call-site}).
         */
        CLONE,

        /**
         * Between a relay of a call hub and its members or targets (option
         * {@code call-hubs}).
         */
        HUB_RELAY,

        /**
         * A service added to a module, or every class let into every load
         * (option {@code service-loader-caller-uses}).
         */
        SERVICE_USE,

        /** The arrays inside a new array of several dimensions. */
        INNER_ARRAY,
    }

    /**
     * @param plugin the plugin that added the edge, the object or the
     *               statement; null for the solver itself, and for a statement
     *               that no plugin handed to {@link Solver#addStmts}
     */
    public record Origin(Rule rule, @Nullable Class<? extends Plugin> plugin) {
    }

    /**
     * An edge without a statement.
     */
    public record Flow(Origin origin, FlowKind kind, Pointer source, Pointer target) {
    }

    /**
     * Objects put into a pointer without a statement.
     */
    public record Put(Origin origin, Pointer pointer) {
    }

    /**
     * The objects of one {@link Put}.
     */
    private static final class PutObjects implements PointsToSetHolder {

        private PointsToSet objects;

        private PutObjects(PointsToSet objects) {
            this.objects = objects;
        }

        @Override
        public PointsToSet getPointsToSet() {
            return objects;
        }

        @Override
        public void setPointsToSet(PointsToSet pointsToSet) {
            objects = pointsToSet;
        }
    }

    /**
     * The edges one origin added with one kind.
     */
    public record FlowGroup(Origin origin, FlowKind kind) {
    }

    static final String OPTION = "pfg-plugin-flows";

    static final String ON_DISK_OPTION = "pfg-plugin-flows-on-disk";

    private final CompositePlugin plugins;

    private final PointsToSetFactory setFactory;

    /** What edges share: few origins, kinds and transfers. */
    private record Tag(Origin origin, FlowKind kind, Transfer transfer) {
    }

    /**
     * An edge without a statement, seen from its source.
     */
    public interface FlowConsumer {

        /**
         * @param target the index of the target pointer
         */
        void accept(Origin origin, FlowKind kind, int target, Transfer transfer);
    }

    private final Supplier<Stream<? extends Pointer>> pointers;

    private final FlowStore flows;

    private final Map<Tag, Integer> tagIds = new HashMap<>();

    private final List<Tag> tags = new ArrayList<>();

    /** Per tag its edges, counted when they come, apart from {@link #flows}. */
    private final List<FlowSum> flowSums = new ArrayList<>();

    private final Map<Put, PutObjects> puts = new LinkedHashMap<>();

    /**
     * Lets equal sets of {@link #puts} be one, or null if they are not shared.
     * It is not the solver's: a put comes while a plugin runs, which may be
     * reading the set of a pointer, and the solver's would pack that set if
     * the put needed an equal one.
     */
    private final @Nullable PointsToSetInterner putSharing;

    /** The pairs of pointer and object put, counted apart from {@link #puts}. */
    private final Map<Origin, FlowSum> putSums = new HashMap<>();

    /** The call edges of no class of their own, with the plugin that added them first. */
    private final Map<Edge<CSCallSite, CSMethod>, Class<? extends Plugin>> callEdges = new HashMap<>();

    /**
     * The classes whose start a plugin asked for, with every plugin that did:
     * which of them comes first follows the order of the solve.
     */
    private final Map<JClass, Set<Class<? extends Plugin>>> startedClasses = new HashMap<>();

    /** The statements plugins gave, with the plugin that gave them first. */
    private final Map<Stmt, Class<? extends Plugin>> addedStmts = new IdentityHashMap<>();

    /**
     * The origin of the edges the solver adds now; null if a statement of a
     * body gives them or a callback runs.
     */
    private @Nullable Origin origin;

    /**
     * @param pointers  all pointers of the solve, asked for after its end
     * @param directory where the edges are kept in a file, null to keep
     *                  them in the heap
     * @throws IllegalArgumentException if the plugin cannot tell which of
     *                                  its parts runs.
     */
    PluginFlows(@Nullable Plugin plugin, PointsToSetFactory setFactory,
                @Nullable PointsToSetInterner putSharing,
                Supplier<Stream<? extends Pointer>> pointers, @Nullable Path directory) {
        if (!(plugin instanceof CompositePlugin composite)) {
            throw new IllegalArgumentException(OPTION + " needs a CompositePlugin, not " + plugin);
        }
        this.plugins = composite;
        this.setFactory = setFactory;
        this.putSharing = putSharing;
        this.pointers = pointers;
        this.flows = directory == null ? new FlowLog() : new FlowFile(directory);
    }

    /**
     * Drops the edges; no method may be called afterwards.
     */
    void close() {
        flows.close();
    }

    /**
     * Runs work of the solver that a callback led to, but that is not the
     * plugin's.
     */
    void withoutPlugin(Runnable work) {
        plugins.runWithoutRunning(work);
    }

    /**
     * Runs {@code adds}, whose edges have the solver's rule as their origin.
     */
    void byRule(Rule rule, Runnable adds) {
        Origin before = origin;
        origin = new Origin(rule, null);
        try {
            adds.run();
        } finally {
            origin = before;
        }
    }

    /**
     * The edges added until {@link #atNoStmt()} are those of {@code stmt}.
     *
     * @param inBody whether it stands in a body
     */
    void atStmt(Stmt stmt, boolean inBody) {
        origin = inBody ? null : originOf(stmt);
    }

    void atNoStmt() {
        origin = null;
    }

    private Origin originOf(Stmt stmt) {
        return new Origin(Rule.ADDED_STATEMENT, addedStmts.get(stmt));
    }

    void stmtsAdded(Collection<Stmt> stmts) {
        Plugin running = plugins.getRunning();
        if (running != null) {
            stmts.forEach(stmt -> addedStmts.putIfAbsent(stmt, running.getClass()));
        }
    }

    void edgeAdded(PointerFlowEdge edge, Transfer transfer) {
        Origin by = origin != null ? origin : runningPlugin();
        if (by != null) {
            int tag = tagIds.computeIfAbsent(new Tag(by, edge.kind(), transfer), one -> {
                tags.add(one);
                flowSums.add(new FlowSum());
                return tags.size() - 1;
            });
            int source = edge.source().getIndex();
            int target = edge.target().getIndex();
            flowSums.get(tag).add(source, target);
            flows.add(source, target, tag);
        }
    }

    /**
     * Keeps who adds an edge whose kind is {@link CallKind#OTHER} and whose
     * class says no more than that.
     */
    void callEdgeOffered(Edge<CSCallSite, CSMethod> edge) {
        Plugin running = plugins.getRunning();
        if (running != null && edge.getKind() == CallKind.OTHER && edge.getClass() == Edge.class) {
            callEdges.putIfAbsent(edge, running.getClass());
        }
    }

    /**
     * A callback asked for the start of a class.
     *
     * @param started the class and all that starts with it, whether they were
     *                started before or not.
     */
    void classStartAsked(Set<JClass> started) {
        Plugin running = plugins.getRunning();
        if (running != null) {
            started.stream().filter(cls -> cls.getClinit() != null).forEach(cls ->
                    startedClasses.computeIfAbsent(cls, c -> new HashSet<>())
                            .add(running.getClass()));
        }
    }

    /**
     * @return the plugin that added a call edge of the kind
     * {@link CallKind#OTHER} without a class of its own first; null for any
     * other edge.
     */
    public @Nullable Class<? extends Plugin> adderOf(Edge<CSCallSite, CSMethod> edge) {
        return callEdges.get(edge);
    }

    /**
     * @return the plugins whose callbacks asked for the start of the class,
     * itself or as a superclass or interface of the class they asked for, by
     * name; none if no callback did or the class has no initializer.
     */
    public List<Class<? extends Plugin>> startersOf(JClass cls) {
        return startedClasses.getOrDefault(cls, Set.of()).stream()
                .sorted(Comparator.comparing(Class::getName))
                .toList();
    }

    private @Nullable Origin runningPlugin() {
        Plugin running = plugins.getRunning();
        return running == null ? null : new Origin(Rule.PLUGIN, running.getClass());
    }

    void objectsAdded(Pointer pointer, PointsToSet pts) {
        Origin by = runningPlugin();
        if (by != null) {
            FlowSum sum = putSumOf(by);
            addPuts(by, pointer, pts)
                    .forEach(obj -> sum.add(pointer.getIndex(), obj.getIndex()));
        }
    }

    void objectAdded(Rule rule, Pointer pointer, CSObj obj) {
        put(new Origin(rule, null), pointer, obj);
    }

    void receiverPassed(Invoke call, Pointer thisVar, CSObj receiver) {
        put(originOf(call), thisVar, receiver);
    }

    private void put(Origin by, Pointer pointer, CSObj obj) {
        if (!addPuts(by, pointer, setFactory.make(obj)).isEmpty()) {
            putSumOf(by).add(pointer.getIndex(), obj.getIndex());
        }
    }

    private FlowSum putSumOf(Origin by) {
        return putSums.computeIfAbsent(by, one -> new FlowSum());
    }

    /**
     * @return the objects of {@code pts} not put there by {@code by} before,
     * for reading at once.
     */
    private PointsToSet addPuts(Origin by, Pointer pointer, PointsToSet pts) {
        PutObjects objects = puts.computeIfAbsent(new Put(by, pointer),
                p -> new PutObjects(putSharing == null ? setFactory.make() : putSharing.holdEmpty()));
        return putSharing == null ? objects.getPointsToSet().addAllDiff(pts)
                : putSharing.addAllDiff(objects, pts);
    }

    /**
     * Gives the edges without a statement that leave a pointer, in the order
     * they were added: one call for each transfer of an edge, and the same
     * edge and transfer twice if it was added twice. Only after the end of
     * the solve; no edge can be added from then on.
     */
    public void forEachFlowFrom(Pointer source, FlowConsumer action) {
        flows.forEach(source.getIndex(), (target, number) -> {
            Tag tag = tags.get(number);
            action.accept(tag.origin(), tag.kind(), target, tag.transfer());
        });
    }

    /**
     * @return how often an edge or a transfer without a statement was added.
     */
    public int flowCount() {
        return flows.size();
    }

    /**
     * What a reader of {@link #forEachFlowFrom} must have met once it asked
     * for every pointer.
     *
     * @return per origin and kind the edges added, as pairs of the indexes of
     * source and target, an edge once for each time and transfer it was added
     * with. Counted when the solver added them.
     */
    public Map<FlowGroup, FlowSum> getFlowSums() {
        Map<FlowGroup, FlowSum> sums = new HashMap<>();
        for (int i = 0; i < tags.size(); i++) {
            Tag tag = tags.get(i);
            sums.computeIfAbsent(new FlowGroup(tag.origin(), tag.kind()), one -> new FlowSum())
                    .add(flowSums.get(i));
        }
        return sums;
    }

    /**
     * What a reader of {@link #getPuts} must have met.
     *
     * @return per origin the different pairs of the indexes of a pointer and
     * of an object put into it, counted when the solver put them.
     */
    public Map<Origin, FlowSum> getPutSums() {
        return Collections.unmodifiableMap(putSums);
    }

    /**
     * For a small program: every call builds a map far larger than what is
     * kept.
     *
     * @return the edges without a statement, each with its transfers. Only
     * after the end of the solve, see {@link #forEachFlowFrom}.
     */
    public Map<Flow, Set<Transfer>> getFlows() {
        Map<Integer, Pointer> byIndex = new HashMap<>();
        pointers.get().forEach(pointer -> byIndex.put(pointer.getIndex(), pointer));
        Map<Flow, Set<Transfer>> all = new LinkedHashMap<>();
        byIndex.values().forEach(source -> forEachFlowFrom(source,
                (origin, kind, target, transfer) -> all.computeIfAbsent(
                        new Flow(origin, kind, source, byIndex.get(target)),
                        f -> new LinkedHashSet<>()).add(transfer)));
        return all;
    }

    /**
     * @return the objects offered to pointers without an edge and without a
     * statement, before the filters of the pointer, in the order of their
     * first add. Every call builds the map; equal sets may be one object, and
     * none may be changed.
     */
    public Map<Put, PointsToSet> getPuts() {
        Map<Put, PointsToSet> all = new LinkedHashMap<>();
        puts.forEach((put, objects) -> all.put(put, objects.getPointsToSet()));
        return Collections.unmodifiableMap(all);
    }
}
