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
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.ReferenceLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Phi;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;

import org.jspecify.annotations.Nullable;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.BiConsumer;
import java.util.stream.Stream;

/**
 * A search over a finished pointer flow graph for what no reader of the
 * result can explain. It knows only what such a reader knows: the statements
 * of the bodies, the stored call edges, and the flows and objects that
 * {@link PluginFlows} kept. It does not know the rules of the solver, so a
 * rule nobody listed shows as edges or objects without a reason.
 * <p>
 * It asks whether two pointers have a reason to be joined, not whether the
 * reason passes every object the edge does.
 */
final class FlowSearch {

    private final Solver solver;

    private final CSManager csManager;

    /** Source to targets, by the statements, the call edges and the kept flows. */
    private final Map<Pointer, Set<Pointer>> joined = new IdentityHashMap<>();

    /** The objects that need no edge. */
    private final Map<Pointer, PointsToSet> given = new IdentityHashMap<>();

    /**
     * @param flows what to take of the kept flows and objects
     */
    FlowSearch(Solver solver, Stream<PluginFlows.Flow> flows,
               Stream<Map.Entry<PluginFlows.Put, PointsToSet>> puts) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        solver.getCallGraph().reachableMethods().forEach(this::readBody);
        flows.forEach(flow -> join(flow.source(), flow.target()));
        puts.forEach(put -> put.getValue().forEach(obj -> give(put.getKey().pointer(), obj)));
    }

    private void join(Pointer source, Pointer target) {
        joined.computeIfAbsent(source, s -> Collections.newSetFromMap(new IdentityHashMap<>(4)))
                .add(target);
    }

    private void give(Pointer pointer, CSObj obj) {
        given.computeIfAbsent(pointer, p -> solver.makePointsToSet()).addObject(obj);
    }

    private Pointer var(Context context, Var var) {
        return csManager.getCSVar(context, var);
    }

    private static Iterable<CSObj> objectsOf(Pointer pointer) {
        PointsToSet pts = pointer.getPointsToSet();
        return pts == null ? List.of() : List.copyOf(pts.getObjects());
    }

    private void readBody(CSMethod csMethod) {
        Context context = csMethod.getContext();
        for (Stmt stmt : csMethod.getMethod().getIR()) {
            if (stmt instanceof Copy copy) {
                join(var(context, copy.getRValue()), var(context, copy.getLValue()));
            } else if (stmt instanceof Phi phi) {
                phi.getRValue().getSourceAndVar().forEach(pair ->
                        join(var(context, pair.second()), var(context, phi.getLValue())));
            } else if (stmt instanceof Cast cast) {
                join(var(context, cast.getRValue().getValue()), var(context, cast.getLValue()));
            } else if (stmt instanceof LoadField load) {
                readField(load.getFieldRef().resolveNullable(), context,
                        load.getFieldAccess() instanceof pascal.taie.ir.exp.InstanceFieldAccess a
                                ? a.getBase() : null,
                        field -> join(field, var(context, load.getLValue())));
            } else if (stmt instanceof StoreField store) {
                readField(store.getFieldRef().resolveNullable(), context,
                        store.getFieldAccess() instanceof pascal.taie.ir.exp.InstanceFieldAccess a
                                ? a.getBase() : null,
                        field -> join(var(context, store.getRValue()), field));
            } else if (stmt instanceof LoadArray load) {
                objectsOf(var(context, load.getArrayAccess().getBase())).forEach(array ->
                        join(csManager.getArrayIndex(array), var(context, load.getLValue())));
            } else if (stmt instanceof StoreArray store) {
                objectsOf(var(context, store.getArrayAccess().getBase())).forEach(array ->
                        join(var(context, store.getRValue()), csManager.getArrayIndex(array)));
            } else if (stmt instanceof New made) {
                giveObj(var(context, made.getLValue()), solver.getHeapModel().getObj(made));
            } else if (stmt instanceof AssignLiteral literal
                    && literal.getRValue() instanceof ReferenceLiteral value
                    && value.getType() instanceof ClassType) {
                giveObj(var(context, literal.getLValue()),
                        solver.getHeapModel().getConstantObj(value));
            } else if (stmt instanceof Invoke invoke) {
                readCall(csManager.getCSCallSite(context, invoke));
            }
        }
    }

    private void readField(@Nullable JField field, Context context, @Nullable Var base,
                           java.util.function.Consumer<Pointer> reader) {
        if (field == null) {
            return;
        }
        if (base == null) {
            reader.accept(csManager.getStaticField(field));
        } else {
            objectsOf(var(context, base)).forEach(obj ->
                    reader.accept(csManager.getInstanceField(obj, field)));
        }
    }

    private void giveObj(Pointer pointer, Obj obj) {
        for (CSObj held : objectsOf(pointer)) {
            if (held.getObject().equals(obj)) {
                give(pointer, held);
            }
        }
    }

    private void readCall(CSCallSite site) {
        Invoke invoke = site.getCallSite();
        for (Edge<CSCallSite, CSMethod> edge : List.copyOf(site.getEdges())) {
            if (edge.getKind() == CallKind.OTHER) {
                continue; // a plugin passes what flows
            }
            JMethod callee = edge.getCallee().getMethod();
            Context inner = edge.getCallee().getContext();
            List<Var> args = invoke.getInvokeExp().getArgs();
            for (int i = 0; i < args.size() && args.size() == callee.getParamCount(); ++i) {
                join(var(site.getContext(), args.get(i)), var(inner, callee.getIR().getParam(i)));
            }
            if (invoke.getResult() != null) {
                callee.getIR().getReturnVars().forEach(ret ->
                        join(var(inner, ret), var(site.getContext(), invoke.getResult())));
            }
            if (invoke.getInvokeExp() instanceof InvokeInstanceExp call) {
                for (CSObj receiver : objectsOf(var(site.getContext(), call.getBase()))) {
                    if (invoke.isSpecial() || callee.equals(solver.getHierarchy().dispatch(
                            receiver.getObject().getType(), invoke.getMethodRef()))) {
                        give(var(inner, callee.getIR().getThis()), receiver);
                    }
                }
            }
        }
    }

    private List<Pointer> pointers() {
        return Stream.concat(csManager.pointers(), csManager.mockPointers()).toList();
    }

    /**
     * @return the edges of the graph that nothing joins, as text
     */
    List<String> edgesWithoutReason() {
        List<String> left = new ArrayList<>();
        eachEdge((source, target) -> {
            if (!joined.getOrDefault(source, Set.of()).contains(target)) {
                left.add(source + " -> " + target);
            }
        });
        return left;
    }

    private void eachEdge(BiConsumer<Pointer, Pointer> action) {
        pointers().forEach(source -> source.getOutEdges().forEach(edge ->
                action.accept(source, edge.target())));
    }

    /**
     * @return the pointers holding an object that does not come, over edges
     * of the graph, from a pointer it is given to, each with one such object
     */
    List<String> objectsWithoutReason() {
        Map<Pointer, PointsToSet> come = new IdentityHashMap<>();
        Deque<Map.Entry<Pointer, List<CSObj>>> work = new ArrayDeque<>();
        given.forEach((pointer, objects) -> arrive(pointer, objects, come, work));
        while (!work.isEmpty()) {
            Map.Entry<Pointer, List<CSObj>> delta = work.poll();
            delta.getKey().getOutEdges().forEach(edge ->
                    arrive(edge.target(), delta.getValue(), come, work));
        }
        List<String> left = new ArrayList<>();
        pointers().forEach(pointer -> {
            PointsToSet arrived = come.getOrDefault(pointer, solver.makePointsToSet());
            for (CSObj held : objectsOf(pointer)) {
                if (!arrived.contains(held)) {
                    left.add(pointer + " holds " + held);
                    break;
                }
            }
        });
        Collections.sort(left);
        return left;
    }

    /**
     * Lets those of {@code objects} arrive that {@code pointer} holds.
     */
    private void arrive(Pointer pointer, Iterable<CSObj> objects, Map<Pointer, PointsToSet> come,
                        Deque<Map.Entry<Pointer, List<CSObj>>> work) {
        PointsToSet held = pointer.getPointsToSet();
        if (held == null) {
            return;
        }
        PointsToSet arrived = come.computeIfAbsent(pointer, p -> solver.makePointsToSet());
        List<CSObj> fresh = new ArrayList<>();
        for (CSObj obj : objects) {
            if (held.contains(obj) && arrived.addObject(obj)) {
                fresh.add(obj);
            }
        }
        if (!fresh.isEmpty()) {
            work.add(Map.entry(pointer, fresh));
        }
    }
}
