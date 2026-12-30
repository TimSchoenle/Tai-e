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
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.IR;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;

import java.util.ArrayList;
import java.util.List;

/**
 * Fills maps that a parser of the JDK fills with bytes the analysis does not
 * read: each entry is a call of {@code put} from the parser's own call of it.
 * <p>
 * The parser is a static method that may run under very many contexts, and
 * the entries do not depend on them, so the calls are made from the first
 * context that is reached. Until the parser is reached no entry is made.
 */
final class MapPuts {

    /**
     * An entry of a map.
     */
    private record Entry(CSObj map, CSObj key, Pointer value) {
    }

    private final Solver solver;

    private final CSManager csManager;

    private final JMethod parser;

    private final Invoke call;

    private final JMethod put;

    private final List<Entry> waiting = new ArrayList<>();

    private @Nullable Context reached;

    /**
     * @param parser the signature of the method that calls {@code put} once
     */
    MapPuts(Solver solver, String parser) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        ClassHierarchy hierarchy = solver.getHierarchy();
        JMethod method = hierarchy.getMethod(parser);
        ClassType map = solver.getTypeSystem().getClassType("java.util.LinkedHashMap");
        if (method == null || map == null || map.getJClass() == null) {
            throw new ConfigException(AnnotationProxyModel.OPTION + ": the world has no " + parser);
        }
        List<Invoke> calls = method.getIR().invokes(false).filter(
                invoke -> invoke.getMethodRef().getName().equals("put")).toList();
        JMethod target = calls.size() == 1 ? hierarchy.dispatch(map, calls.get(0).getMethodRef()) : null;
        if (target == null) {
            throw new ConfigException(AnnotationProxyModel.OPTION + ": " + parser + " has "
                    + calls.size() + " calls of put, or none of LinkedHashMap");
        }
        this.parser = method;
        this.call = calls.get(0);
        this.put = target;
    }

    void onNewCSMethod(CSMethod csMethod) {
        if (reached == null && csMethod.getMethod().equals(parser)) {
            reached = csMethod.getContext();
            List.copyOf(waiting).forEach(entry -> connect(reached, entry));
            waiting.clear();
        }
    }

    void add(CSObj map, CSObj key, Pointer value) {
        Entry entry = new Entry(map, key, value);
        if (reached == null) {
            waiting.add(entry);
        } else {
            connect(reached, entry);
        }
    }

    private void connect(Context caller, Entry entry) {
        CSCallSite site = csManager.getCSCallSite(caller, call);
        Context context = solver.getContextSelector().selectContext(site, entry.map(), put);
        IR ir = put.getIR();
        solver.addVarPointsTo(context, ir.getThis(), entry.map());
        solver.addVarPointsTo(context, ir.getParam(0), entry.key());
        solver.addPFGEdge(new PointerFlowEdge(FlowKind.PARAMETER_PASSING, entry.value(),
                csManager.getCSVar(context, ir.getParam(1))));
        solver.addCallEdge(new Edge<>(CallKind.OTHER, site, csManager.getCSMethod(context, put)));
    }

    /**
     * @return how many entries were not made, since the parser was not reached
     */
    int missing() {
        return waiting.size();
    }
}
