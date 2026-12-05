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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.MethodSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowEdge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.graph.flowgraph.ObjectFlowGraph;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code pfg-transfer-union}: programs whose flow between two
 * pointers has several transfers (or kinds) lose none of it, in any order.
 * The results without the option are pinned next to those with it.
 */
public class TransferUnionTest {

    private static final String CONFLICTS = "src/test/resources/pta/conflicts";

    private static final String UNION = "pfg-transfer-union:true;pfg-transfer-union-verify:true;";

    private static final String TAINT =
            "taint-config:src/test/resources/pta/conflicts/taint-config.yml;";

    private static final String LAMBDA = "handle-invokedynamic:true;";

    private static final String PROFILE = "call-hubs:true;share-points-to-sets:true;"
            + "pack-cold-sets:4;pack-cold-deltas:4;lambda-shared-edges:true;"
            + "lambda-deterministic-order:true;";

    /** Takes the verifier's line. Public: the analysis loads it by name. */
    public static class LineReader implements Plugin {

        static String line = "";

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        /**
         * The types that the first parameter of {@code walk} holds when its
         * first lambda call edge comes (its caller is {@code walk} too).
         */
        static Set<String> atLateEdge;

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            CSMethod callee = edge.getCallee();
            if (atLateEdge == null && edge.getKind() == CallKind.OTHER
                    && callee.getMethod().getName().equals("walk")) {
                Var from = callee.getMethod().getIR().getParam(0);
                atLateEdge = solver.getPointsToSetOf(
                                solver.getCSManager().getCSVar(callee.getContext(), from))
                        .objects().map(o -> o.getObject().getType().getName())
                        .collect(Collectors.toCollection(TreeSet::new));
            }
        }

        /** The results of VarHandle#get get its argument, unfiltered. */
        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            csMethod.getMethod().getIR().forEach(stmt -> {
                if (stmt instanceof Invoke get && !get.isDynamic() && get.getResult() != null
                        && get.getMethodRef().getName().equals("get")
                        && get.getMethodRef().getDeclaringClass().getName()
                                .equals("java.lang.invoke.VarHandle")) {
                    Context context = csMethod.getContext();
                    solver.addPFGEdge(
                            solver.getCSManager().getCSVar(context, get.getInvokeExp().getArg(0)),
                            solver.getCSManager().getCSVar(context, get.getResult()),
                            FlowKind.RETURN);
                }
            });
        }

        @Override
        public void onFinish() {
            line = ((DefaultSolver) solver).transferUnionLine();
        }
    }

    @AfterEach
    void clear() {
        System.clearProperty("spd.order.seed");
        LineReader.line = "";
    }

    private static void run(String classPath, String main, String options) {
        LineReader.line = "";
        LineReader.atLateEdge = null;
        Main.main("-cp", "src/test/resources/pta", "-cp", classPath, "-m", main,
                "-a", "pta=implicit-entries:false;only-app:true;" + options
                        + "plugins:[" + LineReader.class.getName() + "];");
        System.out.println("union " + main + " " + options + ": " + LineReader.line);
    }

    private static long count(String name) {
        return CallHubsEquivalenceTest.counter(LineReader.line, name);
    }

    private static PointerAnalysisResult result() {
        return World.get().getResult(PointerAnalysis.ID);
    }

    /** The types in the sets of the returned variables of a method. */
    private static Set<String> returned(String main, String method) {
        PointerAnalysisResult pta = result();
        return pta.getVars().stream()
                .filter(v -> v.getMethod().getDeclaringClass().getName().equals(main)
                        && v.getMethod().getName().equals(method)
                        && v.getMethod().getIR().getReturnVars().contains(v))
                .flatMap(v -> pta.getPointsToSet(v).stream())
                .map(o -> o.getType().getName())
                .collect(Collectors.toCollection(TreeSet::new));
    }

    @Test
    void theVerifyModeNeedsTheOption() {
        assertThrows(RuntimeException.class,
                () -> run(CONFLICTS, "CastPairs", "pfg-transfer-union-verify:true;"));
    }

    @Test
    void offIsAsItWas() {
        run(CONFLICTS, "CastPairs", "cs:ci;");
        assertEquals("", LineReader.line);
        assertEquals(Set.of("CastPairs$A"), returned("CastPairs", "castThenCopy"));
        assertEquals(Set.of("CastPairs$A"), returned("CastPairs", "twoCasts"));
        assertEquals(Set.of("CastPairs$A", "CastPairs$B"), returned("CastPairs", "copyThenCast"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type"})
    void castsLoseNothing(String cs) {
        for (String more : List.of("", PROFILE)) {
            run(CONFLICTS, "CastPairs", UNION + "cs:" + cs + ";" + more);
            assertCastsAreWhole();
            assertTrue(count("united") >= 4, LineReader.line);
            assertEquals(0, count("unchecked"));
        }
    }

    private static void assertCastsAreWhole() {
        Set<String> both = Set.of("CastPairs$A", "CastPairs$B");
        assertEquals(both, returned("CastPairs", "castThenCopy"));
        assertEquals(both, returned("CastPairs", "twoCasts"));
        assertEquals(both, returned("CastPairs", "copyThenCast"));
        assertEquals(both, returned("CastPairs", "recursiveParameter"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"-g", "-g:none"})
    void castsInClassFilesLoseNothing(String debug, @TempDir Path dir) {
        compile(dir, dir, CONFLICTS + "/CastPairs.java", debug);
        run(dir.toString(), "CastPairs", UNION + "cs:ci;");
        assertCastsAreWhole();
    }

    /** The casts that the program passes at run time are in the result. */
    @Test
    void twoFiltersDoNotBecomeIdentity() {
        run(CONFLICTS, "FilterPair", UNION + "cs:ci;");
        // a C reaches the casts and passes neither
        assertEquals(Set.of("FilterPair$A", "FilterPair$B"), returned("FilterPair", "twoCasts"));
        run(CONFLICTS, "FilterPair", "cs:ci;");
        assertEquals(Set.of("FilterPair$A"), returned("FilterPair", "twoCasts"));
    }

    /** The object flow graph has one edge per kind, in every order. */
    @Test
    void theObjectFlowGraphHasEveryKind() {
        run(CONFLICTS, "CastPairs", UNION + "cs:ci;");
        Set<FlowKind> both = Set.of(FlowKind.LOCAL_ASSIGN, FlowKind.CAST);
        assertEquals(both, kindsToReturn("castThenCopy"));
        assertEquals(both, kindsToReturn("copyThenCast"));
        assertEquals(Set.of(FlowKind.CAST), kindsToReturn("twoCasts"));
        run(CONFLICTS, "CastPairs", "cs:ci;");
        assertEquals(Set.of(FlowKind.CAST), kindsToReturn("castThenCopy"));
        assertEquals(Set.of(FlowKind.LOCAL_ASSIGN), kindsToReturn("copyThenCast"));
    }

    private static Set<FlowKind> kindsToReturn(String method) {
        ObjectFlowGraph ofg = result().getObjectFlowGraph();
        Var ret = result().getVars().stream()
                .filter(v -> v.getMethod().getName().equals(method)
                        && v.getMethod().getIR().getReturnVars().contains(v))
                .findFirst().orElseThrow();
        Var param = ret.getMethod().getIR().getParam(0);
        return ofg.getOutEdgesOf(ofg.getVarNode(param)).stream()
                .filter(e -> e.target() == ofg.getVarNode(ret))
                .map(FlowEdge::kind).collect(Collectors.toSet());
    }

    @Test
    void plainAndLambdaCallAgreeWithTheHubs() {
        run(CONFLICTS, "MixedCall", UNION + "cs:ci;" + LAMBDA);
        assertTrue(count("pairs") >= 2, LineReader.line);
        Map<String, Set<String>> off = varSets();
        run(CONFLICTS, "MixedCall", UNION + "cs:ci;call-hubs:true;" + LAMBDA);
        assertEquals(off, varSets());
    }

    @Test
    void reflectiveAndPlainStoreAreBothKept() {
        run(CONFLICTS, "ReflectiveStore", UNION + "cs:ci;reflection-members:true;");
        assertTrue(count("pairs") >= 3, LineReader.line);
    }

    /** The store after a taint transfer, whose edge is of the kind OTHER. */
    @ParameterizedTest
    @CsvSource({"true", "false"})
    void storeAfterATaintTransferIsKept(boolean union) {
        Set<Set<String>> results = new HashSet<>();
        for (int seed = 0; seed < 12; ++seed) {
            seed(seed);
            run(CONFLICTS, "TaintStore", (union ? UNION : "") + "cs:ci;" + TAINT);
            Set<String> held = result().getInstanceFields().stream()
                    .filter(f -> f.getField().getName().equals("f"))
                    .flatMap(f -> f.getObjects().stream())
                    .map(Object::toString).filter(o -> o.contains("new java.lang.Object"))
                    .collect(Collectors.toCollection(TreeSet::new));
            if (union) {
                assertEquals(2, held.size(), held + " seed " + seed);
            } else if (seed == 0) {
                assertTrue(held.size() < 2, held.toString());
            }
            results.add(held);
        }
        // without the option the facts themselves depend on the order
        assertEquals(union, results.size() == 1, results.toString());
    }

    private static void seed(int seed) {
        if (seed > 0) {
            System.setProperty("spd.order.seed", Integer.toString(seed));
        } else {
            System.clearProperty("spd.order.seed");
        }
    }

    /**
     * An interface missing from the class path: the filter of the lambda
     * edge passes no object of a class that implements it, so that the first
     * transfer decides without the option; with it every order keeps edges
     * that pass the same. (The sets of the parameters are empty in both.)
     */
    @Test
    void theOrderOfAPairWithAMissingInterfaceDoesNotMatter(@TempDir Path dir)
            throws IOException {
        Path missing = Files.createDirectory(dir.resolve("missing"));
        Path main = Files.createDirectory(dir.resolve("main"));
        Path source = dir.resolve("Missing.java");
        Files.writeString(source, "public interface Missing {}");
        compile(missing, missing, source.toString(), "-g");
        source = dir.resolve("Phantom.java");
        Files.writeString(source, PHANTOM);
        compile(main, missing, source.toString(), "-g");
        Set<Map<String, Set<String>>> without = Stream.iterate(0, s -> s + 1).limit(8)
                .map(s -> solvePhantom(main, s, "")).collect(Collectors.toSet());
        // the sets are equal (the arguments are cast before the call), the
        // edges that the pairs keep are not
        assertTrue(without.size() > 1, "the program does not depend on the order");
        Map<String, Set<String>> expected = solvePhantom(main, 0, UNION);
        for (int seed = 0; seed < 8; ++seed) {
            assertEquals(expected, solvePhantom(main, seed, UNION), "seed " + seed);
            assertTrue(count("pairs") > 0, LineReader.line);
            // a plain call reaches both methods, so their parameters take all
            assertEquals(Set.of("[PARAMETER_PASSING] [Identity]"), intoParameter("Plain"));
            assertEquals(Set.of("[PARAMETER_PASSING] [Identity]"), intoParameter("Either"));
        }
    }

    /** The edges into the parameter of a method of Phantom. */
    private static Set<String> intoParameter(String className) {
        Set<String> edges = new TreeSet<>();
        result().getCSVars().forEach(v -> v.getOutEdges().forEach(e -> {
            if (e.target() instanceof CSVar to
                    && to.getVar().getMethod().getDeclaringClass().getSimpleName()
                            .equals("Phantom$" + className)
                    && to.getVar().getMethod().getName().equals("f")
                    && to.getVar() == to.getVar().getMethod().getIR().getParam(0)) {
                edges.add(e.kinds() + " " + passes(e));
            }
        }));
        return edges;
    }

    /** What an edge passes, whichever covered transfers it stores besides. */
    private static List<String> passes(PointerFlowEdge edge) {
        Set<String> names = edge.getTransfers().stream()
                .map(t -> t.getClass().getSimpleName())
                .collect(Collectors.toCollection(TreeSet::new));
        if (names.contains("Identity")) {
            names.remove("TypeFilter");
        }
        return List.copyOf(names);
    }

    /**
     * An Object meets the narrower parameter of a lambda edge: the lambda
     * edge passes the objects of that type, in every order and with hubs.
     * The program has no pair with two offers: it shows nothing about the
     * union, only that lambda filters and hubs are right next to it.
     */
    @Test
    void anErasedCallPassesTheObjectsOfTheParametersType() {
        Map<String, Set<String>> expected = null;
        for (String more : List.of("", "call-hubs:true;", PROFILE)) {
            for (int seed = 0; seed < 4; ++seed) {
                seed(seed);
                run(CONFLICTS, "ErasedCall", UNION + "cs:ci;" + LAMBDA + more);
                String at = more + " seed " + seed;
                assertEquals(Set.of("ErasedCall$Good", "ErasedCall$Bad"),
                        types(param("ErasedCall", "erased", 1)), at);
                assertEquals(Set.of("ErasedCall$Good"),
                        types(param("ErasedCall$Impl", "f", "ErasedCall$Good")), at);
                assertEquals(Set.of("ErasedCall$Good"), returned("ErasedCall", "erased"), at);
                if (expected == null) {
                    expected = varSets();
                }
                assertEquals(expected, varSets(), at);
                assertEquals(0, count("pairs"), at);
            }
        }
    }

    /**
     * The second filter of a pair comes with a call edge that is made after
     * the source took its objects: only the replay passes them.
     */
    @ParameterizedTest
    @ValueSource(strings = {"", "call-hubs:true;", PROFILE})
    void aLateSecondFilterPassesWhatTheSourceHolds(String more) {
        Set<String> full = Set.of("LateFilter$Round", "LateFilter$Square", "LateFilter$Stone");
        String options = "cs:ci;" + LAMBDA + more;
        run(CONFLICTS, "LateFilter", options);
        assertEquals(full, LineReader.atLateEdge);
        assertEquals(Set.of("LateFilter$Round"), returned("LateFilter", "walk"));
        // without the verify mode: the facts themselves are asserted
        run(CONFLICTS, "LateFilter", "pfg-transfer-union:true;" + options);
        assertEquals(full, LineReader.atLateEdge);
        assertEquals(Set.of("LateFilter$Round", "LateFilter$Square"),
                returned("LateFilter", "walk"));
        Map<String, Set<String>> expected = varSets();
        for (int seed = 0; seed < 8; ++seed) {
            seed(seed);
            run(CONFLICTS, "LateFilter", UNION + options);
            assertEquals(expected, varSets(), "seed " + seed);
            assertTrue(count("united") > 0, LineReader.line);
        }
    }

    /**
     * A plain and a reflective store of one variable that holds an object of
     * another type than the field's: the first one decides without the option.
     */
    @ParameterizedTest
    @ValueSource(strings = {"", "call-hubs:true;", PROFILE})
    void theOrderOfAPlainAndAReflectiveStoreDoesNotMatter(String more) {
        Set<String> all = Set.of("PolymorphicStore$Yes", "PolymorphicStore$No");
        String options = "cs:ci;reflection-members:true;" + more;
        run(CONFLICTS, "PolymorphicStore", options);
        assertEquals(all, fieldTypes("first"));
        assertEquals(Set.of("PolymorphicStore$Yes"), fieldTypes("second"));
        for (int seed = 0; seed < 8; ++seed) {
            seed(seed);
            run(CONFLICTS, "PolymorphicStore", UNION + options);
            assertEquals(all, fieldTypes("first"), "seed " + seed);
            assertEquals(all, fieldTypes("second"), "seed " + seed);
            assertTrue(count("pairs") >= 2, LineReader.line);
        }
    }

    private static Set<String> fieldTypes(String field) {
        return result().getInstanceFields().stream()
                .filter(f -> f.getField().getName().equals(field))
                .flatMap(f -> f.getObjects().stream())
                .map(o -> o.getObject().getType().getName())
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static Var param(String className, String method, int index) {
        return result().getVars().stream()
                .filter(v -> v.getMethod().getDeclaringClass().getName().equals(className)
                        && v.getMethod().getName().equals(method)
                        && v == v.getMethod().getIR().getParam(index))
                .findFirst().orElseThrow();
    }

    /** The only parameter, of the given type, of a method (not its bridge). */
    private static Var param(String className, String method, String type) {
        return result().getVars().stream()
                .filter(v -> v.getMethod().getDeclaringClass().getName().equals(className)
                        && v.getMethod().getName().equals(method)
                        && v.getMethod().getParamType(0).getName().equals(type)
                        && v == v.getMethod().getIR().getParam(0))
                .findFirst().orElseThrow();
    }

    private static Set<String> types(Var var) {
        return result().getPointsToSet(var).stream().map(o -> o.getType().getName())
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static Map<String, Set<String>> solvePhantom(Path main, int seed, String options) {
        seed(seed);
        run(main.toString(), "Phantom", options + "cs:ci;" + LAMBDA);
        Map<String, Set<String>> facts = new HashMap<>(varSets());
        result().getCSVars().forEach(v -> facts.put("edges of " + v, v.getOutEdges().stream()
                .map(e -> e.target() + " " + e.kinds() + " " + passes(e))
                .collect(Collectors.toCollection(TreeSet::new))));
        return facts;
    }

    private static Map<String, Set<String>> varSets() {
        Map<String, Set<String>> sets = new HashMap<>();
        result().getCSVars().forEach(v -> sets.computeIfAbsent(v.toString(), k -> new TreeSet<>())
                .addAll(v.objects().map(Object::toString).toList()));
        sets.values().removeIf(Set::isEmpty);
        return sets;
    }

    private static final String PHANTOM = """
            public class Phantom {
                static class Real implements Missing {}
                interface F { void f(Missing m); }
                static class Plain implements F {
                    public void f(Missing m) { late = m; }
                }
                static class Either implements F {
                    public void f(Missing m) { either = m; }
                }
                static class Other implements F {
                    public void f(Missing m) { other = m; }
                }
                static Object late;
                static Object either;
                static Object other;
                public static void main(String[] args) {
                    Plain plain = new Plain();
                    F a = plain::f;
                    if (args.length > 0) { a = one(plain); }
                    a.f(new Real());
                    Either e = new Either();
                    F b = args.length > 0 ? one(e) : two(e::f);
                    if (args.length > 1) { b = one(new Other()); }
                    b.f(new Real());
                }
                static F one(F f) { return f; }
                static F two(F f) { return f; }
            }
            """;

    private static void compile(Path out, Path classPath, String source, String debug) {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "--release", "17", debug, "-cp", classPath.toString(),
                "-d", out.toString(), source));
    }

    static Stream<Arguments> fixtures() {
        // the option lists of OrderShuffleTest, and the conflict programs
        return Stream.concat(
                OrderShuffleTest.fixtures()
                        .filter(f -> !f.get()[1].equals(MERGED_STRINGS)),
                Stream.of(Arguments.of("conflicts", "CastPairs", ""),
                        Arguments.of("conflicts", "FilterPair", ""),
                        Arguments.of("conflicts", "LateFilter", LAMBDA),
                        Arguments.of("conflicts", "ErasedCall", LAMBDA),
                        Arguments.of("conflicts", "MixedCall", LAMBDA),
                        Arguments.of("conflicts", "ReflectiveStore", "reflection-members:true;"),
                        Arguments.of("conflicts", "PolymorphicStore", "reflection-members:true;"),
                        Arguments.of("conflicts", "TaintStore", TAINT)));
    }

    /**
     * With the option every fixture's result includes the one without it
     * (or equals it, where no pair was offered several transfers), passes
     * the verify mode, and is the same in every order.
     */
    @ParameterizedTest
    @MethodSource("fixtures")
    void everyFixtureKeepsItsFactsInEveryOrder(String dir, String main, String options) {
        List<String> differing = new ArrayList<>();
        for (String cs : List.of("ci", "1-obj", "1-call", "1-type")) {
            for (String more : List.of("", PROFILE)) {
                String all = "only-app:true;" + options + more + "cs:" + cs + ";";
                Map<String, Set<String>> off = OrderShuffleTest.solve(dir, main, all, null);
                Map<String, Set<String>> on = OrderShuffleTest.solve(dir, main, UNION + all, null);
                assertIncluded(off, on, dir + "/" + main + " " + all);
                differing.addAll(OrderShuffleTest.compare(dir, main, UNION + all));
            }
        }
        assertEquals(List.of(), differing, dir + "/" + main);
    }

    /**
     * The contexts of String calls in this one depend under 1-type and
     * 1-call on the order in which strings are merged (p15-a1d F1 and F2),
     * whatever the option: there only the inclusion and the verify mode of
     * every order are checked.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type"})
    void theFixtureOfMergedStrings(String cs) {
        for (String more : List.of("", PROFILE)) {
            String all = "only-app:true;taint-config:src/test/resources/pta/taint/taint-config.yml;"
                    + more + "cs:" + cs + ";";
            Map<String, Set<String>> off = solveMerged(all, null);
            Map<String, Set<String>> on = solveMerged(UNION + all, null);
            assertIncluded(off, on, MERGED_STRINGS + " " + all);
            for (int[] order : OrderShuffleTest.ORDERS) {
                Map<String, Set<String>> shuffled = solveMerged(UNION + all, order);
                if (cs.equals("ci") || cs.equals("1-obj")) {
                    assertEquals(on, shuffled, all + " seed " + order[0]);
                }
            }
        }
    }

    private static final String MERGED_STRINGS = "BackPropagation";

    /** The result without the numbers of the temporaries, drawn in the order. */
    private static Map<String, Set<String>> solveMerged(String options, int[] order) {
        Map<String, Set<String>> result = new TreeMap<>();
        OrderShuffleTest.solve("taint", MERGED_STRINGS, options, order).forEach((key, set) ->
                set.forEach(element -> result
                        .computeIfAbsent(withoutTempNumber(key), k -> new TreeSet<>())
                        .add(withoutTempNumber(element))));
        return result;
    }

    private static String withoutTempNumber(String text) {
        return text.replaceAll("%taint-temp-\\d+", "%taint-temp");
    }

    private static void assertIncluded(Map<String, Set<String>> facts,
                                       Map<String, Set<String>> in, String at) {
        facts.forEach((key, set) -> {
            Set<String> missing = new TreeSet<>(set);
            missing.removeAll(in.getOrDefault(key, Set.of()));
            assertFalse(!missing.isEmpty(), at + ": " + key + " misses " + missing);
        });
    }
}
