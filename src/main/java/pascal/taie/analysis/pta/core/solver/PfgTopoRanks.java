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
import pascal.taie.analysis.pta.core.cs.element.Pointer;

import java.util.Arrays;

/**
 * Topological ranks of the strongly connected components of the pointer
 * flow graph, by pointer index (option {@code worklist-order:topo}). Every
 * out edge counts, filtered or not. Computed by an iterative Tarjan (no
 * recursion) whose frames keep the successor indexes of the nodes on the
 * depth-first path in one growing array; the graph is only read.
 * <p>
 * Tarjan completes a component only after every component reachable from
 * it, so the components are numbered sinks first; the rank of a pointer is
 * {@code components - number}: every pointer of a component has the same
 * rank, and an edge between two components goes from a lower rank to a
 * higher one. Ranks start at 1; an index without a pointer gets 0.
 */
final class PfgTopoRanks {

    private final @Nullable Pointer[] byIndex;

    /**
     * Successor indexes of the nodes on the depth-first path, each node's
     * from its frame's start to the next frame's start (or the top).
     */
    private int[] succ = new int[16];

    private int succTop;

    private PfgTopoRanks(@Nullable Pointer[] byIndex) {
        this.byIndex = byIndex;
    }

    /**
     * @param byIndex the pointers by index, null where an index has none;
     *                every out-edge target must be in it
     * @return the rank of each index
     */
    static int[] of(@Nullable Pointer[] byIndex) {
        return new PfgTopoRanks(byIndex).rank();
    }

    private int[] rank() {
        int n = byIndex.length;
        int[] order = new int[n]; // 0 = not visited, else visit number
        int[] low = new int[n];
        int[] comp = new int[n];
        Arrays.fill(comp, -1);
        boolean[] onStack = new boolean[n];
        int[] stack = new int[n];
        int sp = 0;
        int[] frameNode = new int[n];
        int[] frameStart = new int[n];
        int[] frameNext = new int[n];
        int counter = 0;
        int comps = 0;
        for (int root = 0; root < n; root++) {
            if (order[root] != 0 || byIndex[root] == null) {
                continue;
            }
            order[root] = ++counter;
            low[root] = counter;
            stack[sp++] = root;
            onStack[root] = true;
            int fp = 0;
            frameNode[fp] = root;
            frameStart[fp] = succTop;
            frameNext[fp] = succTop;
            pushSuccessors(root);
            fp++;
            while (fp > 0) {
                int u = frameNode[fp - 1];
                int e = frameNext[fp - 1];
                // the top frame's successors end at the top of the array
                if (e < succTop) {
                    frameNext[fp - 1] = e + 1;
                    int v = succ[e];
                    if (order[v] == 0) {
                        order[v] = ++counter;
                        low[v] = counter;
                        stack[sp++] = v;
                        onStack[v] = true;
                        frameNode[fp] = v;
                        frameStart[fp] = succTop;
                        frameNext[fp] = succTop;
                        pushSuccessors(v);
                        fp++;
                    } else if (onStack[v]) {
                        low[u] = Math.min(low[u], order[v]);
                    }
                    continue;
                }
                fp--;
                succTop = frameStart[fp];
                if (fp > 0) {
                    int parent = frameNode[fp - 1];
                    low[parent] = Math.min(low[parent], low[u]);
                }
                if (low[u] == order[u]) {
                    int w;
                    do {
                        w = stack[--sp];
                        onStack[w] = false;
                        comp[w] = comps;
                    } while (w != u);
                    comps++;
                }
            }
        }
        int[] ranks = new int[n];
        for (int u = 0; u < n; u++) {
            if (comp[u] >= 0) {
                ranks[u] = comps - comp[u];
            }
        }
        return ranks;
    }

    private void pushSuccessors(int u) {
        Pointer pointer = byIndex[u];
        if (pointer == null) {
            throw new IllegalArgumentException("an out edge reaches index " + u
                    + ", which has no pointer");
        }
        for (PointerFlowEdge edge : pointer.getOutEdges()) {
            if (succTop == succ.length) {
                succ = Arrays.copyOf(succ, succ.length * 2);
            }
            succ[succTop++] = edge.target().getIndex();
        }
    }
}
