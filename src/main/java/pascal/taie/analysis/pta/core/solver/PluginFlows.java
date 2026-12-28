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
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.plugin.CompositePlugin;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;

import org.jspecify.annotations.Nullable;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;
import java.util.function.Supplier;

/**
 * The option {@code pfg-plugin-flows}: the pointer flow edges and the objects
 * that plugins added, each with its plugin, for a reader of the result that
 * walks back over the flows: no statement and no call edge names them.
 * <p>
 * The solver's one way to add edges ({@link DefaultSolver}'s
 * {@code addToPFG}) and its one way to add objects without an edge call this
 * class, so a plugin is covered without a change of its own. The plugin is
 * the one whose callback {@link CompositePlugin} runs. A callback may make a
 * method reachable, whose own statements the solver then processes at once;
 * these are nobody's flows ({@link #withoutPlugin}), but statements a plugin
 * hands to {@link Solver#addStmts} are its own. What the solver adds by
 * itself besides the statements (such as the flows of service loaders or of
 * getters it reads at the call) has no plugin and is not kept.
 * <p>
 * An edge is kept if the graph took it or its transfer; an edge the graph
 * held already with that transfer is explained by its first adder. An edge
 * that a plugin added first and a statement gives as well stays here.
 */
public class PluginFlows {

    /**
     * An edge a plugin added.
     */
    public record Flow(Class<? extends Plugin> plugin, FlowKind kind,
                       Pointer source, Pointer target) {
    }

    /**
     * Objects a plugin put into a pointer.
     */
    public record Put(Class<? extends Plugin> plugin, Pointer pointer) {
    }

    static final String OPTION = "pfg-plugin-flows";

    private final CompositePlugin plugins;

    private final Supplier<PointsToSet> setFactory;

    private final Map<Flow, Set<Transfer>> flows = new LinkedHashMap<>();

    private final Map<Put, PointsToSet> puts = new LinkedHashMap<>();

    /**
     * @throws IllegalArgumentException if the plugin cannot tell which of
     *                                  its parts runs.
     */
    PluginFlows(@Nullable Plugin plugin, Supplier<PointsToSet> setFactory) {
        if (!(plugin instanceof CompositePlugin composite)) {
            throw new IllegalArgumentException(OPTION + " needs a CompositePlugin, not " + plugin);
        }
        this.plugins = composite;
        this.setFactory = setFactory;
    }

    /**
     * Runs work of the solver that a callback led to, but that is not the
     * plugin's.
     */
    void withoutPlugin(Runnable work) {
        plugins.runWithoutRunning(work);
    }

    void edgeAdded(PointerFlowEdge edge, Transfer transfer) {
        Plugin running = plugins.getRunning();
        if (running != null) {
            flows.computeIfAbsent(new Flow(running.getClass(), edge.kind(),
                            edge.source(), edge.target()), f -> new LinkedHashSet<>())
                    .add(transfer);
        }
    }

    void objectsAdded(Pointer pointer, PointsToSet pts) {
        Plugin running = plugins.getRunning();
        if (running != null) {
            puts.computeIfAbsent(new Put(running.getClass(), pointer), p -> setFactory.get())
                    .addAll(pts);
        }
    }

    /**
     * @return the edges plugins added, each with its transfers, in the order
     * of their first add.
     */
    public Map<Flow, Set<Transfer>> getFlows() {
        return Collections.unmodifiableMap(flows);
    }

    /**
     * @return the objects plugins offered to pointers without an edge, before
     * the filters of the pointer, in the order of their first add.
     */
    public Map<Put, PointsToSet> getPuts() {
        return Collections.unmodifiableMap(puts);
    }
}
