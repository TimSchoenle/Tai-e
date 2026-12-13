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

import org.junit.jupiter.api.Test;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.Var;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The call sites and callees hold a reflective call edge as its call site,
 * callee and one of the shared {@link ReflectiveEdgeSource}s: each read rebuilds an
 * equal edge with the args of its reflective API, and the edges of a call
 * site and of a callee are the same as sets and in the same order across
 * reads.
 */
class ReflectiveEdgeSourceTest {

    /**
     * Reflective call edges checked of the last analysis, per reflective
     * API (the method name and argument count of the call site).
     */
    private static final Map<String, Integer> CHECKED = new TreeMap<>();

    /**
     * Checks the edges at the end of the analysis. Public with a
     * no-argument constructor: the analysis loads it by name.
     */
    public static class Check implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            CHECKED.clear();
            solver.getCallGraph().edges()
                    .filter(e -> e instanceof ReflectiveCallEdge)
                    .forEach(e -> check((ReflectiveCallEdge) e));
        }

        private static void check(ReflectiveCallEdge edge) {
            InvokeExp exp = edge.getCallSite().getCallSite().getInvokeExp();
            String api = exp.getMethodRef().getName() + "/" + exp.getArgCount();
            // reflection-ite-wrap (default on): only Class.newInstance rethrows
            assertEquals(api.equals("newInstance/0")
                            ? ReflectiveEdgeSource.INSTANCE
                            : ReflectiveEdgeSource.WRAPPING,
                    edge.getSource(), api);
            Var expected = switch (api) {
                case "newInstance/0" -> null;
                case "newInstance/1" -> exp.getArg(0);
                case "invoke/2" -> exp.getArg(1);
                default -> throw new AssertionError("unexpected reflective API " + api);
            };
            assertEquals(expected, edge.getArgs(), api);
            CSCallSite site = edge.getCallSite();
            List<Edge<CSCallSite, CSMethod>> first = new ArrayList<>(site.getEdges());
            List<Edge<CSCallSite, CSMethod>> second = new ArrayList<>(site.getEdges());
            assertEquals(first, second);
            Edge<CSCallSite, CSMethod> held = first.get(first.indexOf(edge));
            assertNotSame(edge, held, "the call site holds the edge object");
            assertTrue(held instanceof ReflectiveCallEdge, held.toString());
            assertEquals(edge.hashCode(), held.hashCode());
            assertEquals(edge.getArgs(), ((ReflectiveCallEdge) held).getArgs());
            List<Edge<CSCallSite, CSMethod>> callers = edge.getCallee().getEdges();
            assertEquals(1, callers.stream().filter(edge::equals).count());
            assertEquals(new ArrayList<>(callers), new ArrayList<>(edge.getCallee().getEdges()));
            // the exception reader answers from the source what the edge answers
            boolean propagates = CSMethod.propagatesExceptions(edge);
            assertEquals(propagates, edge.getSource().propagatesExceptions());
            assertEquals(api.equals("newInstance/0"), propagates, api);
            int index = callers.indexOf(edge);
            assertSame(propagates ? site : null,
                    edge.getCallee().exceptionCallSiteAt(index), api);
            CHECKED.merge(api, 1, Integer::sum);
        }
    }

    private static final String CHECK = "plugins:[" + Check.class.getName() + "]";

    @Test
    void methodInvokeAndConstructorEdgesDeriveTheirArgs() {
        Tests.testPTA("reflection", "ReflectiveArgsMerge", CHECK);
        assertTrue(CHECKED.containsKey("invoke/2"), CHECKED.toString());
        assertTrue(CHECKED.containsKey("newInstance/1"), CHECKED.toString());
        Tests.testPTA("reflection", "ReflectiveArgsMergeCS", "cs:1-call", CHECK);
        assertTrue(CHECKED.containsKey("invoke/2"), CHECKED.toString());
    }

    @Test
    void classNewInstanceEdgesHaveNoArgs() {
        Tests.testPTA("reflection", "ReflectiveAction",
                "reflection-inference:null",
                "reflection-log:src/test/resources/pta/reflection/ReflectiveAction.log",
                CHECK);
        assertTrue(CHECKED.containsKey("newInstance/0"), CHECKED.toString());
    }
}
