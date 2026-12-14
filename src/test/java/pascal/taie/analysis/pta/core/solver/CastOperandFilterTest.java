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
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.FieldRef;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.util.AnalysisException;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.lang.reflect.Field;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Solves with the option {@code cast-operand-filter} against solves without
 * it: the same call edges and the same sets, but for the operands of casts,
 * which hold what the cast passes.
 */
class CastOperandFilterTest {

    private static final String ON = "cast-operand-filter:true;";

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        Probe.clear();
        World.reset();
    }

    private void compile(String name, String code) throws IOException {
        Path file = dir.resolve(name + ".java");
        Files.writeString(file, code);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "8",
                "-d", dir.toString(), file.toString()));
    }

    private void solve(String main, String options, Class<? extends Plugin> plugin) {
        Probe.clear();
        Main.main("-cp", dir.toString(), "-m", main, "-a",
                "pta=implicit-entries:false;only-app:true;" + options
                        + "plugins:[" + plugin.getName() + "];");
    }

    /**
     * Values of several classes through fields, arrays, calls of static and
     * of overridden methods, and casts of what they give.
     */
    private static String program(String name, Random random) {
        StringBuilder code = new StringBuilder("class " + name + " {\n");
        code.append("  interface I { Object get(); }\n");
        int classes = 5;
        for (int i = 0; i < classes; ++i) {
            code.append("  static class T").append(i)
                    .append(i > 1 ? " extends T" + random.nextInt(i) : "")
                    .append(i % 2 == 0 ? " implements I" : "").append(" {\n    Object f;\n")
                    .append("    public Object get() { return f").append(random.nextBoolean()
                            ? "" : " == null ? new T" + random.nextInt(classes) + "() : s0")
                    .append("; }\n    void hit").append(i).append("() { s")
                    .append(random.nextInt(4)).append(" = this; }\n  }\n");
        }
        code.append("  static Object s0, s1, s2, s3;\n  static Object[] a = new Object[4];\n")
                .append("  static Object id(Object o) { return o; }\n");
        int methods = 6;
        for (int m = 0; m < methods; ++m) {
            code.append("  static Object m").append(m).append("(Object p) {\n");
            for (int s = 0; s < 14; ++s) {
                int t = random.nextInt(classes);
                String field = "s" + random.nextInt(4);
                String other = "s" + random.nextInt(4);
                String value = switch (random.nextInt(7)) {
                    case 0 -> "a[0]";
                    case 1 -> "id(" + other + ")";
                    case 2 -> "m" + random.nextInt(methods) + "(" + other + ")";
                    case 3 -> "((T0) " + other + ").f";
                    case 4 -> "((T1) " + other + ").get()";
                    case 5 -> "p";
                    default -> other;
                };
                code.append("    ").append(switch (random.nextInt(8)) {
                    case 0 -> field + " = new T" + t + "();";
                    case 1 -> "((T" + t + ") " + value + ").hit" + t + "();";
                    case 2 -> field + " = (T" + t + ") " + value + ";";
                    case 3 -> "a[1] = (T" + t + ") " + value + ";";
                    case 4 -> field + " = (I) " + value + ";";
                    case 5 -> "((T" + t + ") " + value + ").f = " + other + ";";
                    case 6 -> "{ Object v = " + value + "; if (v instanceof T" + t
                            + ") { " + field + " = (T" + t + ") v; } }";
                    default -> field + " = new T" + t + "[]{(T" + t + ") " + value + "};";
                }).append('\n');
            }
            code.append("    return ").append(random.nextBoolean()
                    ? "s" + random.nextInt(4) : "(T" + random.nextInt(classes) + ") id(p)")
                    .append(";\n  }\n");
        }
        return code.append("  public static void main(String[] args) {\n")
                .append("    for (T0 t = new T0(); ; ) { s0 = m0(t); t.get(); }\n  }\n}\n").toString();
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;", "cs:1-call;", "cs:1-obj;", "cs:1-type;",
            "cs:ci;pfg-transfer-union:true;pfg-transfer-union-verify:true;",
            "cs:1-call;share-points-to-sets:true;pfg-transfer-union:true;",
            "cs:ci;call-hubs:true;share-points-to-sets:true;pack-cold-deltas:1;",
            "cs:ci;tag-code-bits:true;pending-merge-memo:true;word-merges:true;"})
    void theResultIsTheSameButForTheOperands(String options) throws IOException {
        int dropped = 0;
        for (int seed = 0; seed < 12; ++seed) {
            String main = "P" + seed;
            compile(main, program(main, new Random(seed)));
            solve(main, options, Probe.class);
            assertFalse(Probe.on);
            Map<String, Set<String>> expected = Map.copyOf(Probe.SETS);
            Set<String> edges = Set.copyOf(Probe.EDGES);
            int dropsOff = Probe.drops;
            solve(main, options + ON, Probe.class);
            assertTrue(Probe.on);
            assertTrue(edges.size() > 3, main);
            assertEquals(edges, Set.copyOf(Probe.EDGES), main);
            assertEquals(expected, Map.copyOf(Probe.SETS), main);
            assertTrue(Probe.drops <= dropsOff, main);
            dropped += dropsOff - Probe.drops;
        }
        assertTrue(dropped > 0, "the option dropped no object");
    }

    private static final String CASES = """
            class Cases {
              interface I { }
              static class T implements I { Object f; }
              static class U implements I { }
              static Object sink, held;
              static Object[] objects = {new T(), new U()};
              static Object source() { return objects[0]; }

              static void call() { sink = (T) source(); }
              static void load() { sink = (T) held; }
              static void element() { sink = (T) objects[0]; }
              static void array() { sink = (T[]) source(); }
              static void nested() { sink = (T[][]) source(); }

              static void parameter(Object p) { sink = (T) p; }
              static void iface() { sink = (I) source(); }
              static void ifaceArray() { sink = (I[]) source(); }
              static void objectArray() { sink = (Object[]) source(); }
              static void primitives() { sink = (int[]) source(); }
              static void twice() { Object v = source(); held = (T) v; sink = v; }
              static void twoCasts() { Object v = source(); held = (T) v; sink = (U) v; }
              static void tested() { Object v = source(); if (v instanceof T) { sink = (T) v; } }
              static void argument() { Object v = source(); parameter(v); sink = (T) v; }
              static void receiver() { Object v = source(); v.hashCode(); sink = (T) v; }
              static void locked() { Object v = source(); synchronized (v) { sink = (T) v; } }
              static Object returned() { Object v = source(); held = (T) v; return v; }
              static void caught() {
                try { source(); } catch (RuntimeException e) { sink = (IllegalStateException) e; }
              }
              static void allocated() { Object v = new T(); sink = (T) v; }
              static void constant() { sink = (T) (Object) "text"; }
              static void lambda() { sink = (T) (Object) (Runnable) () -> { }; }
              Object self() { return (T) (Object) this; }

              public static void main(String[] args) {
                held = new T(); held = new U();
                call(); load(); element(); array(); nested();
                parameter(held); iface(); ifaceArray(); objectArray(); primitives(); twice();
                twoCasts(); tested(); argument(); receiver(); locked(); returned(); caught();
                allocated(); constant(); lambda(); new Cases().self();
              }
            }
            """;

    @Test
    void anOperandIsUsedByNothingButACastToAClass() throws IOException {
        compile("Cases", CASES);
        solve("Cases", "cs:ci;" + ON, Probe.class);
        assertEquals(Set.of("call", "load", "element", "array", "nested"),
                Set.copyOf(Probe.OPERANDS.values()));
        assertEquals(5, Probe.OPERANDS.size(), Probe.OPERANDS.toString());
        assertEquals(0, Probe.drops, "an operand holds only what its cast passes");
        solve("Cases", "cs:ci;", Probe.class);
        assertTrue(Probe.drops > 0);
    }

    /**
     * An offer with a filter other than that of Object keeps it: in its
     * place the filter of the cast would pass more.
     */
    @Test
    void anotherFilterStays() throws IOException {
        compile("Narrow", """
                class Narrow {
                  static class T { }
                  static class U extends T { }
                  static Object source = new T(), other = new U();
                  static Object sink;
                  public static void main(String[] args) {
                    source = other;
                    sink = (T) (Object) (U) source;
                  }
                }
                """);
        solve("Narrow", "cs:ci;", Probe.class);
        Map<String, Set<String>> expected = Map.copyOf(Probe.SETS);
        solve("Narrow", "cs:ci;" + ON, Probe.class);
        assertEquals(expected, Map.copyOf(Probe.SETS));
    }

    @Test
    void theOptionIsOffByDefault() throws IOException {
        compile("Cases", CASES);
        solve("Cases", "", Probe.class);
        assertFalse(Probe.on);
    }

    @ParameterizedTest
    @ValueSource(strings = {"advanced:zipper-e;cs:1-obj;", "advanced:collection;cs:1-obj;",
            "reflection-inference:solar;", "spring:true;", "taint-config:none.yml;"})
    void isRefusedWhereOthersReadOperands(String options) throws IOException {
        compile("Cases", CASES);
        ConfigException refused = assertThrows(ConfigException.class,
                () -> solve("Cases", options + ON, Probe.class));
        assertTrue(refused.getMessage().startsWith("cast-operand-filter is refused with"),
                refused.getMessage());
    }

    /**
     * Lambda bodies under creation contexts with operands of casts: in
     * {@code lambda$mk$0} the result of {@code id(a)}, in
     * {@code lambda$mkNew$1} the result of the constructor reference's call,
     * whose object of the creation context demotes the body.
     */
    private static final String LAMBDAS = """
            class Lcc {
              interface F { Object get(); }
              static class T { Object f; }
              static class U { }
              static Object sink, held;
              static Object id(Object o) { return o; }
              static F mk(Object a, Object b, T c) {
                return () -> { T t = (T) id(a); c.f = b; return t; };
              }
              static F mkNew(F q) { return () -> (T) q.get(); }
              static Object call1(F f) { return f.get(); }
              static Object call2(F f) { return f.get(); }
              public static void main(String[] args) {
                F f1 = mk(new T(), new T(), new T());
                F f2 = mk(new T(), new U(), new T());
                F f3 = mk(new U(), new U(), new T());
                sink = call1(f1);
                sink = call1(f2);
                held = call2(f3);
                F g = mkNew(T::new);
                sink = call1(g);
                held = call2(g);
              }
            }
            """;

    private static final String CREATION_CONTEXTS = "lambda-creation-contexts:true;";

    private static final String CREATION_VERIFY = "spd.lambda.creation.verify";

    /**
     * With {@code lambda-creation-contexts} the option gives the result
     * without it but for the operands, and with it the analysis has only
     * context-insensitive facts of the analysis without it.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:1-call;", "cs:1-obj;",
            "cs:1-call;share-points-to-sets:true;call-hubs:true;lambda-shared-edges:true;"
                    + "lambda-own-args-direct:true;lambda-deterministic-order:true;"})
    void withLambdaCreationContextsTheResultIsTheSameButForTheOperands(String options)
            throws IOException {
        String previous = System.setProperty(CREATION_VERIFY, "true");
        try {
            compile("Lcc", LAMBDAS);
            solve("Lcc", options + CREATION_CONTEXTS, Probe.class);
            assertFalse(Probe.on);
            Map<String, Set<String>> expected = Map.copyOf(Probe.SETS);
            Set<String> edges = Set.copyOf(Probe.EDGES);
            int dropsOff = Probe.drops;
            solve("Lcc", options + CREATION_CONTEXTS + ON, Probe.class);
            assertTrue(Probe.on);
            assertEquals(edges, Set.copyOf(Probe.EDGES), options);
            assertEquals(expected, Map.copyOf(Probe.SETS), options);
            assertTrue(Probe.drops < dropsOff, options + dropsOff + " " + Probe.drops);
            // lambda$mk$0 under a creation context, lambda$mkNew$1 demoted
            assertEquals(Set.of(true), calleeContexts("lambda$mk$"), options);
            assertEquals(Set.of(false, true), calleeContexts("lambda$mkNew$"), options);
            Set<String> ciEdges = Set.copyOf(Probe.CI_EDGES);
            Map<String, Set<String>> ciSets = Map.copyOf(Probe.CI_SETS);
            solve("Lcc", options + ON, Probe.class);
            assertTrue(Probe.on);
            assertEquals(Set.of(false), calleeContexts("lambda$mk$"), options);
            assertTrue(Probe.CI_EDGES.containsAll(ciEdges), options);
            int removed = 0;
            for (Map.Entry<String, Set<String>> entry : ciSets.entrySet()) {
                Set<String> without = Probe.CI_SETS.getOrDefault(entry.getKey(), Set.of());
                assertTrue(without.containsAll(entry.getValue()), options + entry);
                removed += without.size() - entry.getValue().size();
            }
            for (Map.Entry<String, Set<String>> entry : Probe.CI_SETS.entrySet()) {
                if (!ciSets.containsKey(entry.getKey())) {
                    removed += entry.getValue().size();
                }
            }
            // under 1-call each call of mk is a creation of its own: f1 and
            // f2 are apart at call1, so the field of f1's c has no U (id merges
            // the results of all its calls, so not the field of t)
            if (options.startsWith("cs:1-call;")) {
                assertTrue(removed > 0, options);
            }
        } finally {
            if (previous == null) {
                System.clearProperty(CREATION_VERIFY);
            } else {
                System.setProperty(CREATION_VERIFY, previous);
            }
        }
    }

    /**
     * @return whether the call edges of the last solve into the methods whose
     * name starts with {@code prefix} enter a creation context, per edge
     */
    private static Set<Boolean> calleeContexts(String prefix) {
        Set<Boolean> found = new TreeSet<>();
        for (String edge : Probe.EDGES) {
            // the callee node is "context:method", and a context may name
            // a call site inside the method
            String callee = edge.substring(edge.indexOf(" -> ") + 4);
            int split = callee.lastIndexOf("]:");
            if (callee.substring(split + 2).contains(prefix)) {
                found.add(callee.substring(0, split).contains("creation "));
            }
        }
        return found;
    }

    @ParameterizedTest
    @ValueSource(classes = {AddsAUse.class, AddsALoad.class, AddsAnEdge.class,
            AddsAnotherCast.class})
    void aUseOutsideTheIrEndsTheRun(Class<? extends Plugin> plugin) throws IOException {
        compile("Cases", CASES);
        solve("Cases", "cs:ci;", plugin);
        assertTrue(Extra.acted, "the same without the option");
        AnalysisException failed = assertThrows(AnalysisException.class,
                () -> solve("Cases", "cs:ci;" + ON, plugin));
        // the first two by their statement, the others by their edge alone
        String text = plugin == AddsAUse.class || plugin == AddsALoad.class
                ? "cast-operand-filter: an added statement uses " : " flows to ";
        assertTrue(failed.getMessage().startsWith("cast-operand-filter: ")
                && failed.getMessage().contains(text), failed.getMessage());
    }

    /**
     * The filter of the cast that is a variable's only use, or null.
     */
    private static Transfer filterOf(CastOperandFilter operands, CSVar variable) {
        Transfer passed = operands.transferOf(
                new PointerFlowEdge(FlowKind.OTHER, variable, variable), Identity.INSTANCE);
        return passed == Identity.INSTANCE ? null : passed;
    }

    /**
     * Records the call edges and, at the end, the set of every pointer; of
     * an operand what its cast passes.
     */
    public static class Probe implements Plugin {

        static final Set<String> EDGES = new TreeSet<>();

        static final Map<String, Set<String>> SETS = new TreeMap<>();

        /** {@link #EDGES} without contexts. */
        static final Set<String> CI_EDGES = new TreeSet<>();

        /** {@link #SETS} without contexts, the union over them. */
        static final Map<String, Set<String>> CI_SETS = new TreeMap<>();

        /** The method of each operand. */
        static final Map<String, String> OPERANDS = new TreeMap<>();

        /** The objects of operands that their casts do not pass. */
        static int drops;

        static boolean on;

        private Solver solver;

        static void clear() {
            EDGES.clear();
            SETS.clear();
            CI_EDGES.clear();
            CI_SETS.clear();
            OPERANDS.clear();
            drops = 0;
            Extra.acted = false;
        }

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            try {
                Field field = DefaultSolver.class.getDeclaredField("castOperandFilter");
                field.setAccessible(true);
                on = field.get(solver) != null;
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EDGES.add(edge.getKind() + " " + edge.getCallSite() + " -> " + edge.getCallee());
            CI_EDGES.add(edge.getKind() + " " + edge.getCallSite().getCallSite().getContainer()
                    + "[" + edge.getCallSite().getCallSite().getIndex() + "] -> "
                    + edge.getCallee().getMethod());
        }

        @Override
        public void onFinish() {
            CastOperandFilter operands =
                    new CastOperandFilter(type -> new TypeFilter(type, solver));
            solver.getCSManager().pointers().forEach(pointer -> {
                PointsToSet held = pointer.getPointsToSet();
                Transfer filter = pointer instanceof CSVar variable
                        ? filterOf(operands, variable) : null;
                if (filter != null) {
                    OPERANDS.put(pointer.toString(),
                            ((CSVar) pointer).getVar().getMethod().getName());
                }
                if (held == null || held.isEmpty()) {
                    return;
                }
                if (filter != null) {
                    PointsToSet passed = filter.apply(
                            new PointerFlowEdge(FlowKind.OTHER, pointer, pointer), held);
                    drops += held.size() - passed.size();
                    held = passed;
                }
                put(pointer, held);
            });
        }

        private static void put(Pointer pointer, PointsToSet held) {
            if (held.isEmpty()) {
                return;
            }
            Set<String> objects = SETS.computeIfAbsent(pointer.toString(), k -> new TreeSet<>());
            held.forEach(object -> objects.add(object.toString()));
            Set<String> ciObjects = CI_SETS.computeIfAbsent(ciKey(pointer),
                    k -> new TreeSet<>());
            held.forEach(object -> ciObjects.add(object.getObject().toString()));
        }

        /**
         * @return the pointer without its contexts and those of its base
         */
        private static String ciKey(Pointer pointer) {
            if (pointer instanceof CSVar variable) {
                return variable.getVar().getMethod() + "/" + variable.getVar().getName();
            }
            if (pointer instanceof InstanceField field) {
                return field.getBase().getObject() + "." + field.getField();
            }
            if (pointer instanceof ArrayIndex index) {
                return index.getArray().getObject() + "[*]";
            }
            return pointer.toString();
        }
    }

    /**
     * Acts once on the operand of {@code Cases#load}, with another variable
     * of the method.
     */
    public abstract static class Extra implements Plugin {

        static boolean acted;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod method) {
            if (method.getMethod().getName().equals("load")) {
                CastOperandFilter operands =
                        new CastOperandFilter(type -> new TypeFilter(type, solver));
                for (Var var : method.getMethod().getIR().getVars()) {
                    CSVar variable = solver.getCSManager().getCSVar(method.getContext(), var);
                    if (filterOf(operands, variable) != null) {
                        acted = true;
                        act(solver, method, variable, new Var(method.getMethod(), "%extra",
                                solver.getTypeSystem().getClassType(ClassNames.OBJECT), -1));
                    }
                }
            }
        }

        abstract void act(Solver solver, CSMethod method, CSVar operand, Var extra);
    }

    /** Adds a statement that uses the operand. */
    public static class AddsAUse extends Extra {
        @Override
        void act(Solver solver, CSMethod method, CSVar operand, Var extra) {
            solver.addStmts(method, List.of(new Copy(extra, operand.getVar())));
        }
    }

    /** Adds a statement that uses the operand, and no edge from it. */
    public static class AddsALoad extends Extra {
        @Override
        void act(Solver solver, CSMethod method, CSVar operand, Var extra) {
            FieldRef field = solver.getHierarchy().getClass("Cases$T")
                    .getDeclaredField("f").getRef();
            solver.addStmts(method, List.of(new LoadField(extra,
                    new InstanceFieldAccess(field, operand.getVar()))));
        }
    }

    /** Adds an edge from the operand. */
    public static class AddsAnEdge extends Extra {
        @Override
        void act(Solver solver, CSMethod method, CSVar operand, Var extra) {
            solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, operand,
                    solver.getCSManager().getCSVar(method.getContext(), extra)));
        }
    }

    /** Adds an edge like the cast's, with the same filter, to another variable. */
    public static class AddsAnotherCast extends Extra {
        @Override
        void act(Solver solver, CSMethod method, CSVar operand, Var extra) {
            CastOperandFilter operands =
                    new CastOperandFilter(type -> new TypeFilter(type, solver));
            solver.addPFGEdge(new PointerFlowEdge(FlowKind.CAST, operand,
                    solver.getCSManager().getCSVar(method.getContext(), extra)),
                    filterOf(operands, operand));
        }
    }
}
