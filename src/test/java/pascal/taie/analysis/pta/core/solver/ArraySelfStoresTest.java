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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;

import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code array-self-stores}: a store into an array of a value
 * read from the same array is left out. The fixture's methods are analysed
 * without contexts, so each one merges the arrays of both of its callers.
 */
class ArraySelfStoresTest {

    private static final String ON = "array-self-stores:true;";

    private static final List<String> SINKS = List.of(
            "sinkX", "sinkY", "sinkQ", "sinkE", "sinkG", "sinkK");

    /** Reads the types of the fixture's sinks at the fixed point. */
    public static class Sinks implements Plugin {

        static Map<String, Set<String>> types = Maps.newMap();

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            types = Maps.newMap();
            for (String name : SINKS) {
                JField field = World.get().getClassHierarchy()
                        .getClass("SelfStores").getDeclaredField(name);
                PointsToSet pts = solver.getCSManager().getStaticField(field).getPointsToSet();
                types.put(name, pts == null ? Set.of() : pts.objects()
                        .map(o -> o.getObject().getType().getName())
                        .collect(Collectors.toSet()));
            }
        }
    }

    /**
     * Adds a second definition of {@code swap}'s parameter once the
     * parameter holds an array, after the solver has read its stores.
     */
    public static class Redefine implements Plugin {

        private Solver solver;

        private boolean added;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            added = false;
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            Var var = csVar.getVar();
            if (!added && var.getMethod().getName().equals("swap")
                    && var.getMethod().getIR().isParam(var)) {
                added = true;
                CSMethod csMethod = solver.getCSManager()
                        .getCSMethod(csVar.getContext(), var.getMethod());
                Var other = var.getMethod().getIR().getVars().stream()
                        .filter(v -> v != var && v.getType().equals(var.getType()))
                        .findFirst().orElse(var);
                solver.addStmts(csMethod, List.of(new Copy(var, other)));
            }
        }
    }

    /** Takes the context-insensitive call edges and set sizes at the fixed point. */
    public static class Facts implements Plugin {

        static Set<String> edges = Set.of();

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            edges = solver.getCallGraph().edges()
                    .map(e -> e.getCallSite().getCallSite().getContainer() + "@"
                            + e.getCallSite().getCallSite().getIndex() + " -> "
                            + e.getCallee().getMethod())
                    .collect(Collectors.toSet());
            Map<String, Integer> byVar = Maps.newMap();
            for (CSVar var : solver.getCSManager().getCSVars()) {
                PointsToSet pts = var.getPointsToSet();
                byVar.merge(var.getVar().getMethod() + "/" + var.getVar().getName(),
                        pts == null ? 0 : pts.size(), Integer::sum);
            }
            Map<String, Integer> byStableName = Maps.newMap();
            byVar.forEach((key, size) -> byStableName.merge(
                    key.replaceFirst("/%native-arraycopy-([a-z]+)[0-9]+$", "/%native-arraycopy-$1"),
                    size, Integer::sum));
            stableSizes = byStableName;
        }

        /**
         * The summed set sizes per variable, the arraycopy model's
         * temporaries of a method summed per role: their names carry a
         * counter of the order in which the solve meets them.
         */
        static Map<String, Integer> stableSizes = Map.of();
    }

    @AfterEach
    void clear() {
        Sinks.types = Maps.newMap();
        Facts.edges = Set.of();
        Facts.stableSizes = Map.of();
    }

    private static void solveJdk(String options) {
        Main.main("-cp", "src/test/resources/pta/selfstores", "-m", "SelfStoresJdk",
                "-a", "pta=cs:ci;implicit-entries:false;only-app:false;" + options
                        + "plugins:[" + Facts.class.getName() + "];");
    }

    /**
     * With the JDK analysed: on gains no call edge and no set grows, the
     * variables of the arraycopy model keyed without their counter, while
     * the JDK's own self stores (the sift of PriorityQueue, the run reversal
     * of ComparableTimSort) are left out and its stores of null or of an
     * argument are not. It replaces a test that keyed those variables with
     * their counter, which follows the order of the solve: that test failed
     * at "the same variables" on those names only, and the s118 ruling
     * removed it as a wrong expectation.
     */
    @Test
    void onWithTheJdkGainsNothingByStableNames() {
        solveJdk("");
        Set<String> offEdges = Facts.edges;
        Map<String, Integer> offSizes = Facts.stableSizes;
        solveJdk(ON);
        assertTrue(offEdges.containsAll(Facts.edges), "no call edge gained");
        assertEquals(offSizes.keySet(), Facts.stableSizes.keySet(), "the same variables");
        offSizes.forEach((var, size) -> assertTrue(Facts.stableSizes.get(var) <= size, var));
        System.out.println("array-self-stores JDK fixture: smaller sets " + offSizes.entrySet()
                .stream().filter(e -> Facts.stableSizes.get(e.getKey()) < e.getValue()).count()
                + " of " + offSizes.size() + ", call edges " + Facts.edges.size()
                + " of " + offEdges.size());

        ArraySelfStores selfStores = new ArraySelfStores();
        assertEquals(List.of(true, true), skips(selfStores, "java.util.ComparableTimSort",
                "reverseRange"));
        assertTrue(skips(selfStores, "java.util.PriorityQueue", "siftUpComparable")
                .contains(true), "the sift's self store");
        assertTrue(skips(selfStores, "java.util.PriorityQueue", "siftUpComparable")
                .contains(false), "the store of the argument");
        assertEquals(List.of(false), skips(selfStores, "java.util.ArrayList", "fastRemove"),
                "the store of null (the shift is the arraycopy model's)");
    }

    private static List<Boolean> skips(ArraySelfStores selfStores, String cls, String name) {
        JMethod method = World.get().getClassHierarchy().getClass(cls).getDeclaredMethods()
                .stream().filter(m -> m.getName().equals(name)).findFirst().orElseThrow();
        return method.getIR().stmts().filter(s -> s instanceof StoreArray)
                .map(s -> selfStores.skips((StoreArray) s)).toList();
    }

    private static void solve(String options, Class<?> plugin) {
        Main.main("-cp", "src/test/resources/pta/selfstores", "-m", "SelfStores",
                "-a", "pta=cs:ci;implicit-entries:false;only-app:true;" + options
                        + "plugins:[" + plugin.getName() + "];");
    }

    private static Map<String, Set<String>> sinks(String options) {
        solve(options, Sinks.class);
        return Sinks.types;
    }

    /** Off: the self stores of the shared methods mix both callers' arrays. */
    @Test
    void offMixesTheArraysOfOneMethod() {
        assertEquals(Map.of(
                        "sinkX", Set.of("A", "B"),
                        "sinkY", Set.of("A", "B"),
                        "sinkQ", Set.of("C", "D"),
                        "sinkE", Set.of("E", "F"),
                        "sinkG", Set.of("G"),
                        "sinkK", Set.of("K")),
                sinks(""));
    }

    /**
     * On: the self stores of {@code swap}, {@code shift} (the arraycopy
     * model) and {@code viaCopy} are left out, so each array keeps its own
     * object; the store after the parameter's reassignment, the store
     * whose base is defined in a loop and the stores after the loop-carried
     * reassignments of a parameter ({@code loopCarried},
     * {@code loopCarriedCast}: the value was read from the array of the
     * previous turn) stay.
     */
    @Test
    void onLeavesOutOnlyTheSelfStores() {
        assertEquals(Map.of(
                        "sinkX", Set.of("A"),
                        "sinkY", Set.of("B"),
                        "sinkQ", Set.of("C", "D"),
                        "sinkE", Set.of("E", "F"),
                        "sinkG", Set.of("G"),
                        "sinkK", Set.of("K")),
                sinks(ON));
    }

    /** A later definition of a variable that a left-out store relies on ends the run. */
    @Test
    void anAddedDefinitionOfAReliedOnVariableEndsTheRun() {
        solve("", Redefine.class);
        AnalysisException failed = assertThrows(AnalysisException.class,
                () -> solve(ON, Redefine.class));
        assertEquals(true, failed.getMessage().startsWith("array-self-stores:"),
                failed.getMessage());
    }
}
