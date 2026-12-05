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

package pascal.taie.analysis.pta.plugin.reflection;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.List;
import java.util.Map;

/**
 * The lengths of the argument arrays that the calls of a method pass to the
 * {@code Constructor.newInstance} calls in it whose constructor and argument
 * array are both parameters of the method that it never assigns (option
 * {@code reflection-caller-arguments}). A call of a constructor with another
 * number of parameters throws.
 * <p>
 * A length is admitted as soon as a call edge of the method passes an array of
 * that length; every length is admitted as soon as
 * <ul>
 *     <li>the method is an entry method,</li>
 *     <li>it has a call edge that is no plain call (a reflective or lambda
 *     call, an upcall, a model), or whose argument has not exactly one
 *     definition of a known length in the caller, or</li>
 *     <li>the parameter points to anything else than the arrays that those
 *     definitions make: a model that hands on the same object for a copy of
 *     another length ({@code Arrays.copyOf}) is never believed.</li>
 * </ul>
 * It is looked at each time the work list is empty; the targets of a newly
 * admitted length are added then, and the analysis goes on. Admitted lengths
 * are never taken back, so the result does not depend on the order. A run
 * stopped before that lacks these targets; the final log line counts them.
 * <p>
 * Premise of the option: every call that runs the method is an edge of the
 * call graph. A call the analysis misses may pass another length for a
 * constructor that the seen calls pass as well.
 */
final class CallerArguments {

    private final Solver solver;

    private final TypeMatcher typeMatcher;

    /**
     * The calls asked, in the order they were first asked.
     */
    private final Map<Invoke, Site> sites = Maps.newLinkedHashMap();

    /**
     * The nodes of each method that has a candidate call.
     */
    private final Map<JMethod, List<CSMethod>> nodes = Maps.newMap();

    private final Map<Invoke, Map<Integer, Integer>> lengths = Maps.newMap();

    CallerArguments(Solver solver, TypeMatcher typeMatcher) {
        this.solver = solver;
        this.typeMatcher = typeMatcher;
    }

    /**
     * @return whether {@code call} may pass {@code count} arguments, by what
     * has been seen of the calls of its container
     */
    boolean admits(Invoke call, int count) {
        Site site = sites.computeIfAbsent(call, CallerArguments::siteOf);
        if (site.any || site.lengths.get(count)) {
            return true;
        }
        site.refused = true;
        return false;
    }

    /**
     * Registers the container of a {@code newInstance} call; the solver
     * announces a method's statements before its first node.
     */
    void onNewStmt(Stmt stmt, JMethod container) {
        if (stmt instanceof Invoke invoke && !invoke.isDynamic()
                && "newInstance".equals(invoke.getMethodRef().getName())
                && ClassNames.CONSTRUCTOR.equals(
                invoke.getMethodRef().getDeclaringClass().getName())
                && !siteOf(invoke).any) {
            nodes.computeIfAbsent(container, m -> new ArrayList<>());
        }
    }

    void onNewCSMethod(CSMethod node) {
        List<CSMethod> of = nodes.get(node.getMethod());
        if (of != null) {
            of.add(node);
        }
    }

    /**
     * @return what the option refuses now, for the log
     */
    String describe() {
        return "Reflection caller arguments: sites=" + sites.size()
                + " refusing=" + sites.values().stream().filter(s -> !s.any && s.refused).count();
    }

    private static Site siteOf(Invoke call) {
        IR ir = call.getContainer().getIR();
        Var args = call.getInvokeExp().getArg(0);
        int index = ir.getParams().indexOf(args);
        Var constructor = InvokeUtils.getVar(call, InvokeUtils.BASE);
        boolean handedOn = isFixedParam(ir, args) && isFixedParam(ir, constructor);
        return new Site(call, index, !handedOn);
    }

    private static boolean isFixedParam(IR ir, Var var) {
        return ir.getParams().contains(var)
                && ir.stmts().noneMatch(s -> s.getDef().filter(var::equals).isPresent());
    }

    /**
     * @return the calls that have refused a target and admit more lengths now
     */
    List<Invoke> update() {
        List<Invoke> widened = new ArrayList<>();
        List<Site> open = sites.values().stream().filter(s -> !s.any).toList();
        if (open.isEmpty()) {
            return widened;
        }
        CallGraph<CSCallSite, CSMethod> callGraph = solver.getCallGraph();
        callGraph.entryMethods().forEach(node -> open.stream()
                .filter(site -> site.call.getContainer().equals(node.getMethod()))
                .forEach(site -> site.any = true));
        for (Site site : open) {
            int known = site.lengths.cardinality();
            List<CSMethod> of = nodes.get(site.call.getContainer());
            for (CSMethod node : of) {
                callGraph.edgesInTo(node).forEach(edge -> addEdge(site, edge));
            }
            for (CSMethod node : of) {
                addParameter(site, node);
            }
            if (site.refused && (site.any || site.lengths.cardinality() > known)) {
                widened.add(site.call);
            }
        }
        return widened;
    }

    private void addEdge(Site site, Edge<CSCallSite, CSMethod> edge) {
        Invoke caller = edge.getCallSite().getCallSite();
        int length = TypeMatcher.UNKNOWN;
        if (edge.getKind() != CallKind.OTHER && edge.getKind() != CallKind.DYNAMIC
                && caller.getInvokeExp().getArgCount() == site.call.getContainer().getParamCount()) {
            IR ir = caller.getContainer().getIR();
            Var arg = caller.getInvokeExp().getArg(site.index);
            length = lengths.computeIfAbsent(caller, c -> Maps.newHybridMap())
                    .computeIfAbsent(site.index, i -> typeMatcher.arrayLength(ir, arg));
            if (length >= 0 && !arg.isConst() && !site.made.containsKey(caller)) {
                site.made.put(caller, EmptyArrays.soleDefinition(ir, arg));
            }
        }
        site.add(length);
    }

    private void addParameter(Site site, CSMethod node) {
        Var param = node.getMethod().getIR().getParam(site.index);
        CSVar csParam = solver.getCSManager().getCSVar(node.getContext(), param);
        for (CSObj obj : solver.getPointsToSetOf(csParam)) {
            site.add(length(site, obj));
        }
    }

    /**
     * Zero-length arrays are one object per type, which is no {@link New}.
     */
    private static int length(Site site, CSObj obj) {
        if (obj.getObject().getAllocation() instanceof New newStmt
                && newStmt.getRValue() instanceof NewArray array
                && site.made.containsValue(newStmt)) {
            return ArgumentSlots.constantInt(array.getLength());
        }
        return obj.getObject() instanceof MockObj mock
                && "ZeroLengthArray".equals(mock.getDescriptor().string())
                && site.lengths.get(0)
                ? 0 : TypeMatcher.UNKNOWN;
    }

    /**
     * One {@code newInstance} call; {@code any} holds from the start unless
     * it hands on a parameter that is never assigned.
     */
    private static final class Site {

        private final Invoke call;

        private final int index;

        private final BitSet lengths = new BitSet();

        /**
         * The definition of the argument of each calling statement.
         */
        private final Map<Invoke, Stmt> made = Maps.newMap();

        private boolean any;

        private boolean refused;

        private Site(Invoke call, int index, boolean any) {
            this.call = call;
            this.index = index;
            this.any = any;
        }

        private void add(int length) {
            if (length < 0) {
                any = true;
            } else {
                lengths.set(length);
            }
        }
    }
}
