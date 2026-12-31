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

package pascal.taie.analysis.pta;

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.solver.FlowSum;
import pascal.taie.analysis.pta.core.solver.PluginFlows;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.io.File;
import java.util.ArrayList;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * With the options {@code pfg-plugin-flows} and {@code share-points-to-sets}
 * equal sets of the objects a plugin put into pointers are one set, and every
 * put is told as without sharing.
 */
class SharedPutsTest {

    private static Solver solver;

    /**
     * Puts the objects of each variable, as they come, into the next two
     * variables of its type in the same method as well.
     */
    public static final class Copies implements Plugin {

        @Override
        public void setSolver(Solver solver) {
            SharedPutsTest.solver = solver;
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            JMethod method = csVar.getVar().getMethod();
            if (!method.isApplication()) {
                return;
            }
            List<Var> vars = method.getIR().getVars().stream()
                    .filter(v -> v.getType().equals(csVar.getType())).toList();
            for (int step = 1; step <= 2; ++step) {
                Var other = vars.get((vars.indexOf(csVar.getVar()) + step) % vars.size());
                solver.addVarPointsTo(csVar.getContext(), other, pts);
                pts.forEach(obj -> solver.addVarPointsTo(csVar.getContext(), other, obj));
            }
        }
    }

    private static PluginFlows solve(boolean share) {
        Main.main("-cp", "src/test/resources/pta" + File.pathSeparator
                        + "src/test/resources/pta/basic", "-m", "RedBlackBST",
                "-a", "pta=cs:1-obj;only-app:true;pfg-plugin-flows:true;share-points-to-sets:" + share
                        + ";plugins:[" + Copies.class.getName() + "];");
        PluginFlows flows = solver.getPluginFlows();
        assertNotNull(flows);
        return flows;
    }

    /**
     * The puts as text, sorted: two equal solves may meet them in another order.
     */
    private static List<String> textsOf(Map<PluginFlows.Put, PointsToSet> puts) {
        List<String> texts = new ArrayList<>();
        puts.forEach((put, objects) -> texts.add(put.origin() + " " + put.pointer() + " "
                + objects.objects().map(CSObj::toString).sorted()
                .collect(Collectors.joining(","))));
        Collections.sort(texts);
        return texts;
    }

    /**
     * What the solver counts at each put, counted again from what is kept.
     */
    private static Map<PluginFlows.Origin, FlowSum> sumsOf(Map<PluginFlows.Put, PointsToSet> puts) {
        Map<PluginFlows.Origin, FlowSum> sums = Maps.newMap();
        puts.forEach((put, objects) -> {
            FlowSum sum = sums.computeIfAbsent(put.origin(), o -> new FlowSum());
            objects.forEach(obj -> sum.add(put.pointer().getIndex(), obj.getIndex()));
        });
        return sums;
    }

    private static long pairsOf(Map<PluginFlows.Put, PointsToSet> puts) {
        return puts.values().stream().mapToLong(PointsToSet::size).sum();
    }

    @Test
    void equalPutsShareOneSetAndTellTheSame() {
        PluginFlows apart = solve(false);
        Map<PluginFlows.Put, PointsToSet> each = apart.getPuts();
        List<String> expected = textsOf(each);
        long pairs = pairsOf(each);
        assertEquals(apart.getPutSums(), sumsOf(each));
        assertTrue(each.size() > 20, "the plugin put objects");
        assertEquals(each.size(), differentOf(each));

        PluginFlows together = solve(true);
        Map<PluginFlows.Put, PointsToSet> shared = together.getPuts();
        assertEquals(expected, textsOf(shared));
        assertEquals(pairs, pairsOf(shared));
        assertEquals(together.getPutSums(), sumsOf(shared));
        long contents = shared.values().stream()
                .map(set -> set.objects().map(CSObj::toString).toList()).distinct().count();
        assertTrue(contents < shared.size(), "some puts are equal");
        assertEquals(contents, differentOf(shared), "equal sets are one");
    }

    private static int differentOf(Map<PluginFlows.Put, PointsToSet> puts) {
        Set<PointsToSet> sets = Collections.newSetFromMap(new IdentityHashMap<>());
        sets.addAll(puts.values());
        return sets.size();
    }

    @Test
    void aPutKeepsNoSetOfAPointer() {
        PluginFlows flows = solve(true);
        Set<PointsToSet> sets = Collections.newSetFromMap(new IdentityHashMap<>());
        sets.addAll(flows.getPuts().values());
        assertTrue(solver.getCSManager().pointers().map(Pointer::getPointsToSet)
                .noneMatch(sets::contains));
    }
}
