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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import org.jspecify.annotations.Nullable;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelector;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelectorFactory;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.CompositePlugin;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.natives.DoPriviledgedModel;
import pascal.taie.analysis.pta.plugin.reflection.LazyMembers;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.lang.reflect.Field;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collection;
import java.util.Collections;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.TreeSet;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code lambda-creation-contexts} ({@link LambdaCreationContexts})
 * removes facts only, and none that an execution of the program has: each
 * program runs on the JVM and records, at its methods named {@code at...},
 * the class of the argument.
 */
class LambdaCreationContextsTest {

    private static final String VERIFY = "spd.lambda.creation.verify";

    private static final String BASE = "implicit-entries:false;only-app:true;"
            + "handle-invokedynamic:true;reflection-inference:string-constant;"
            + "reflection-members:true;reflection-members-unify:true;";

    /**
     * The options of the client run that the fixtures can have; the window of
     * the cold deltas is small, so that they are packed.
     */
    static final String CLIENT = "handle-invokedynamic:false;"
            + "collect-throw-results:false;log-statistics:false;release-solver-state:true;"
            + "release-pointer-flow-graph:true;share-points-to-sets:true;call-hubs:true;"
            + "lambda-shared-edges:true;lambda-skip-repeated-call:true;"
            + "lambda-shared-receiver-groups:true;lambda-deterministic-order:true;"
            + "lambda-own-args-direct:true;lambda-shared-captured-passes:true;"
            + "pack-cold-deltas:4;";

    /** What each program starts with, after its class line. */
    static final String HEAD = """
                static void none() {}
                static final java.util.Set<String> SEEN =new java.util.TreeSet<>();
                static void see(String at, Object o) {
                    if (o != null) { SEEN.add(at + " " + o.getClass().getName()); }
                }
                interface F { Object get(); default Object twice() { return get(); } }
                interface H { Object of(F f); }
                public static class A {}
                public static class B {}
                public static class C {}
                public static class D {}
                public static class Box { Object f; public Box() {} }
            """;

    private static String previousVerify;

    @TempDir
    private Path dir;

    @BeforeAll
    static void verify() {
        previousVerify = System.setProperty(VERIFY, "true");
    }

    @AfterAll
    static void restore() {
        if (previousVerify == null) {
            System.clearProperty(VERIFY);
        } else {
            System.setProperty(VERIFY, previousVerify);
        }
    }

    /**
     * The facts of a solve without contexts, the classes that reach the
     * {@code at} methods, the methods under creation contexts, and the
     * lambda bodies that one call site calls under a creation context and
     * under another one; the text of the counters of the creation contexts
     * (empty without them); the objects whose kind the guard cache of option
     * {@code perf-guard-cache} keeps, and of them the objects of a creation
     * context (0 without the cache).
     */
    record Run(Set<String> facts, Set<String> seen, Set<CSMethod> created,
               Set<JMethod> demoted, long demotions, String counters,
               int cachedObjects, int cachedContextObjects) {

        Set<String> creations() {
            return created.stream().map(m -> m.getContext().getElementAt(0).toString())
                    .collect(Collectors.toCollection(TreeSet::new));
        }

        /**
         * @return the classes that reach the method {@code at}
         */
        Set<String> at(String at) {
            return seen.stream().filter(s -> s.startsWith(at + " "))
                    .map(s -> s.substring(s.indexOf('$') + 1))
                    .collect(Collectors.toCollection(TreeSet::new));
        }
    }

    private Run solve(String main, String options, boolean on) {
        return solve(dir.toString(), main, options, on);
    }

    static Run solve(String path, String main, String options, Object on) {
        Probe.contexts = null;
        String probe = options.contains("plugins:") ? ""
                : "plugins:[" + Probe.class.getName() + "];";
        Main.main("-cp", path, "-m", main, "-a", "pta=" + BASE + options + probe
                + "lambda-creation-contexts:" + on + ";");
        long demotions = Probe.contexts == null ? 0 : Probe.contexts.demotedBodies();
        String counters = Probe.contexts == null ? "" : Probe.contexts.countsLine();
        int cachedObjects = Probe.contexts == null ? 0 : ((BitSet) Probe.field(
                LambdaCreationContexts.class, Probe.contexts, "decidedObjects")).cardinality();
        int cachedContextObjects = Probe.contexts == null ? 0 : ((BitSet) Probe.field(
                LambdaCreationContexts.class, Probe.contexts, "contextObjects")).cardinality();
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<String> facts = new TreeSet<>();
        pta.getCallGraph().edges().forEach(e -> facts.add(e.getKind() + " "
                + e.getCallSite().getContainer() + "[" + e.getCallSite().getIndex()
                + "] -> " + e.getCallee()));
        pta.getCallGraph().reachableMethods().forEach(m -> facts.add("reached " + m));
        Set<String> seen = new TreeSet<>();
        for (Var var : pta.getVars()) {
            JMethod method = var.getMethod();
            pta.getPointsToSet(var).forEach(obj -> {
                facts.add(method + "/" + var.getName() + " | " + obj);
                if (method.getName().startsWith("at") && method.getParamCount() == 1
                        && method.getDeclaringClass().getName().equals(main)
                        && method.getIR().getParam(0).equals(var)) {
                    seen.add(method.getName() + " " + obj.getType());
                }
            });
        }
        pta.getInstanceFields().forEach(f -> addContent(facts,
                f.getBase().getObject() + "." + f.getField(), f));
        pta.getArrayIndexes().forEach(a -> addContent(facts,
                a.getArray().getObject() + "[*]", a));
        pta.getStaticFields().forEach(f -> addContent(facts, f.getField().toString(), f));
        Set<CSMethod> created = pta.getCSCallGraph().reachableMethods()
                .filter(m -> LambdaCreation.isContext(m.getContext()))
                .collect(Collectors.toSet());
        return new Run(facts, seen, created, demoted(pta), demotions, counters,
                cachedObjects, cachedContextObjects);
    }

    /** Keeps the creation contexts of the running analysis for their counters. */
    public static final class Probe implements Plugin {

        @Nullable
        private static LambdaCreationContexts contexts;

        /** Whether the last analysis ran InvokeDynamicAnalysis. */
        private static boolean handlesInvokedynamic;

        /** The relay pointers of the last analysis, by descriptor. */
        private static Set<String> relays = Set.of();

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        /** The distinct source objects of the last analysis at its last phase end. */
        private static List<LambdaSource> sources = List.of();

        @Override
        public void onPhaseFinish() {
            Set<LambdaSource> found = Collections.newSetFromMap(new IdentityHashMap<>());
            solver.getCallGraph().edges().forEach(e -> {
                if (e instanceof LambdaCallEdge edge
                        && edge.getSource() instanceof LambdaSource source) {
                    found.add(source);
                }
            });
            for (Object plugin : (List<?>) field(CompositePlugin.class,
                    field(DefaultSolver.class, solver, "plugin"), "allPlugins")) {
                if (plugin instanceof LambdaAnalysis) {
                    for (String map : List.of("nonCapturingSources", "capturingSources")) {
                        ((Map<?, ?>) field(LambdaAnalysis.class, plugin, map)).values()
                                .forEach(s -> found.add((LambdaSource) s));
                    }
                    ((Map<?, ?>) field(LambdaAnalysis.class, plugin, "invoInfos")).values()
                            .forEach(i -> ((InstanceInvoInfos) i).forEach(
                                    (site, source) -> found.add(source)));
                    Object table = field(ChainedSources.class, field(
                            LambdaAnalysis.class, plugin, "chainedSources"), "table");
                    for (LambdaSource source : (LambdaSource[]) table) {
                        if (source != null) {
                            found.add(source);
                        }
                    }
                }
            }
            sources = List.copyOf(found);
        }

        @Override
        public void onFinish() {
            Set<String> found = new TreeSet<>();
            solver.getCSManager().mockPointers().forEach(p -> {
                String name = p.getDescriptor().description();
                found.add(name);
                if (p.getAllocation() instanceof CSVar csVar
                        && LambdaCreation.isContext(csVar.getContext())) {
                    found.add(name + " of a creation");
                }
            });
            relays = found;
        }

        @Override
        public void onStart() {
            List<?> plugins = (List<?>) field(CompositePlugin.class,
                    field(DefaultSolver.class, solver, "plugin"), "allPlugins");
            handlesInvokedynamic = false;
            for (Object plugin : plugins) {
                handlesInvokedynamic |= plugin instanceof InvokeDynamicAnalysis;
                if (plugin instanceof LambdaAnalysis) {
                    contexts = (LambdaCreationContexts) field(
                            LambdaAnalysis.class, plugin, "creationContexts");
                }
            }
        }

        private static Object field(Class<?> owner, Object target, String name) {
            try {
                Field field = owner.getDeclaredField(name);
                field.setAccessible(true);
                return field.get(target);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }
    }

    private static void addContent(Set<String> facts, String name, Pointer pointer) {
        PointsToSet pts = pointer.getPointsToSet();
        if (pts != null) {
            pts.objects().forEach(o -> facts.add(name + " | " + o.getObject()));
        }
    }

    private static Set<JMethod> demoted(PointerAnalysisResult pta) {
        Set<String> inside = new TreeSet<>();
        Set<String> outside = new TreeSet<>();
        List<Edge<CSCallSite, CSMethod>> edges = pta.getCSCallGraph().edges().toList();
        for (Edge<CSCallSite, CSMethod> edge : edges) {
            Context context = edge.getCallee().getContext();
            (LambdaCreation.isContext(context) ? inside : outside).add(key(edge));
        }
        return edges.stream()
                .filter(e -> inside.contains(key(e)) && outside.contains(key(e)))
                .map(e -> e.getCallee().getMethod())
                .collect(Collectors.toSet());
    }

    private static String key(Edge<CSCallSite, CSMethod> edge) {
        return edge.getCallSite() + " -> " + edge.getCallee().getMethod();
    }

    private void compile(String name, String body) throws IOException {
        compile(name, "", body);
    }

    private void compile(String name, String imports, String body) throws IOException {
        compile(dir, name, imports, body);
    }

    static void compile(Path dir, String name, String imports, String body) throws IOException {
        Path file = dir.resolve(name + ".java");
        Files.writeString(file, imports + "public class " + name + " {\n" + HEAD + body + "}\n");
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "-g:source,lines", "--release", "8",
                "-d", dir.toString(), file.toString()), name);
    }

    /**
     * @return what the program {@code name} records when it runs, without
     * lambda objects
     */
    private Set<String> execute(String name) throws Exception {
        return execute(dir, name);
    }

    static Set<String> execute(Path dir, String name) throws Exception {
        URL[] path = {dir.toUri().toURL()};
        try (URLClassLoader loader = new URLClassLoader(path, null)) {
            Class<?> main = Class.forName(name, true, loader);
            main.getMethod("main", String[].class).invoke(null, (Object) new String[0]);
            Field seen = main.getDeclaredField("SEEN");
            seen.setAccessible(true);
            Set<String> result = new TreeSet<>();
            for (Object s : (Collection<?>) seen.get(null)) {
                if (!s.toString().contains("$$Lambda")) {
                    result.add(s.toString());
                }
            }
            assertFalse(result.isEmpty(), "nothing recorded by " + name);
            return result;
        }
    }

    static Set<String> minus(Set<String> a, Set<String> b) {
        Set<String> result = new TreeSet<>(a);
        result.removeAll(b);
        return result;
    }

    /**
     * Asserts that {@code on} has only facts of {@code off}, and of what the
     * execution recorded everything that {@code off} has.
     */
    private static void assertRefines(Run off, Run on, Set<String> real, String label) {
        assertEquals(Set.of(), minus(on.facts(), off.facts()), "added facts, " + label);
        Set<String> found = new TreeSet<>(real);
        found.retainAll(off.seen());
        assertEquals(Set.of(), minus(found, on.seen()), "lost real effects, " + label);
        assertEquals(Set.of(), off.creations(), label);
    }

    // ---------- the gain ----------

    static final String TWO = """
                static class Sink { Object f; void put(Object o) { f = o; } }
                static class Holder {
                    Sink sink; Object val;
                    Holder(Sink s, Object v) { sink = s; val = v; }
                    F make() { Sink s = sink; Object v = val; return () -> fill(s, v); }
                    F plain() { return () -> new C(); }
                }
                static Object fill(Sink s, Object v) { s.put(v); return v; }
                static Object call(F f) { return f.get(); }
                static void atA(Object o) { see("atA", o); }
                static void atB(Object o) { see("atB", o); }
                static void atPlain(Object o) { see("atPlain", o); }
                public static void main(String[] args) {
                    Sink sa = new Sink();
                    Sink sb = new Sink();
                    Holder ha = new Holder(sa, new A());
                    Holder hb = new Holder(sb, new B());
                    call(ha.make());
                    call(hb.make());
                    atA(sa.f);
                    atB(sb.f);
                    atPlain(call(ha.plain()));
                    atPlain(call(hb.plain()));
                }
            """;

    /**
     * Two creations called at one site keep their captured variables apart;
     * a lambda without captured variables has one context for both contexts
     * that create it.
     */
    @ParameterizedTest
    @ValueSource(strings = {"", CLIENT})
    void twoCreatorsStayApart(String options) throws Exception {
        compile("Two", TWO);
        Run off = solve("Two", "cs:1-obj;" + options, false);
        Run on = solve("Two", "cs:1-obj;" + options, true);
        assertRefines(off, on, execute("Two"), options);
        assertEquals(Set.of("A", "B"), off.at("atA"));
        assertEquals(Set.of("A"), on.at("atA"));
        assertEquals(Set.of("B"), on.at("atB"));
        // one method call for all of them: its result is merged either way
        assertEquals(Set.of("A", "B", "C"), off.at("atPlain"));
        assertEquals(off.at("atPlain"), on.at("atPlain"));
        assertEquals(2, contextsOf(on, "lambda$make$"));
        assertEquals(1, contextsOf(on, "lambda$plain$"));
    }

    private static long contextsOf(Run run, String name) {
        return run.created().stream()
                .filter(m -> m.getMethod().getName().startsWith(name)).count();
    }

    /**
     * Creators whose lambdas one call site calls: two objects that two
     * classes make (K), and one static method called at two sites (M).
     */
    static final String GAIN = """
                static void atCrK0(Object o) { see("atCrK0", o); }
                static void atCrK1(Object o) { see("atCrK1", o); }
                static void atCrM0(Object o) { see("atCrM0", o); }
                static void atCrM1(Object o) { see("atCrM1", o); }
                static class CrS { Object f; }
                static class CrK {
                    final CrS s;
                    final Object v;
                    CrK(CrS s, Object v) { this.s = s; this.v = v; }
                    F mk() { CrS t = s; Object w = v; return () -> { t.f = w; return w; }; }
                }
                static class CrP0 { static CrK of(CrS s, Object v) { return new CrK(s, v); } }
                static class CrP1 { static CrK of(CrS s, Object v) { return new CrK(s, v); } }
                static class Cr {
                    static F mk(CrS s, Object v) { return () -> { s.f = v; return v; }; }
                    static Object call(F f) { return f.get(); }
                    static void run() {
                        CrS k0 = new CrS();
                        CrS k1 = new CrS();
                        CrS m0 = new CrS();
                        CrS m1 = new CrS();
                        call(CrP0.of(k0, new A()).mk());
                        call(CrP1.of(k1, new B()).mk());
                        call(mk(m0, new A()));
                        call(mk(m1, new B()));
                        atCrK0(k0.f);
                        atCrK1(k1.f);
                        atCrM0(m0.f);
                        atCrM1(m1.f);
                    }
                }
            """;

    /** The gain under each kind of context element. */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-call, ''", "1-type, ''", "1-obj, client", "1-call, client",
            "1-type, client"})
    void creatorsStayApart(String cs, String client) throws Exception {
        compile("Gain", GAIN + "    public static void main(String[] args) { Cr.run(); }\n");
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT);
        Run off = solve("Gain", options, false);
        Run on = solve("Gain", options, true);
        assertRefines(off, on, execute("Gain"), options);
        Set<String> both = Set.of("A", "B");
        boolean callSites = cs.equals("1-call");
        for (String at : List.of("atCrK0", "atCrK1", "atCrM0", "atCrM1")) {
            assertEquals(both, off.at(at), at + " " + options);
        }
        assertEquals(callSites ? Set.of("A") : both, on.at("atCrM0"), options);
        assertEquals(callSites ? Set.of("B") : both, on.at("atCrM1"), options);
        assertEquals(Set.of("A"), on.at("atCrK0"), options);
        assertEquals(Set.of("B"), on.at("atCrK1"), options);
    }

    // ---------- doPrivileged ----------

    static final String PRIV = """
                static void atCap(Object o) { see("atCap", o); }
                static void atFree(Object o) { see("atFree", o); }
                static void atLate(Object o) { see("atLate", o); }
                static void atEx(Object o) { see("atEx", o); }
                static PrivilegedAction<Object> cap(F t) { return () -> t.get(); }
                static PrivilegedAction<Object> cap2(F t) { return () -> t.get(); }
                static PrivilegedExceptionAction<Object> ex(F t) { return () -> t.get(); }
                static Object free() { F t = Box::new; return t.get(); }
                static class Caller {
                    Object go(PrivilegedAction<Object> a) {
                        return AccessController.doPrivileged(a);
                    }
                    Object go2(PrivilegedAction<Object> a) {
                        return AccessController.doPrivileged(a, null);
                    }
                    Object goEx(PrivilegedExceptionAction<Object> a) throws Exception {
                        return AccessController.doPrivileged(a);
                    }
                }
            %s
                public static void main(String[] args) throws Exception {
                    atCap(new Caller().go(cap(demote(Box::new))));
                    atLate(new Caller().go2(cap2(late(Box::new))));
                    PrivilegedAction<Object> a = () -> { F t = Box::new; return t.get(); };
                    atFree(new Caller().go(a));
                    atFree(new Caller().go(Priv::free));
                    F t = Box::new;
                    atEx(new Caller().goEx(ex(t)));
                }
            """;

    /**
     * The model of doPrivileged adds an edge of its own beside each call of
     * run, also into a body under its creation context.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-call, client", "1-type, client"})
    void doPrivilegedOfDemotedBodies(String cs, String client) throws Exception {
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT);
        for (int[] lengths : new int[][]{{1, 1}, {30, 1}, {1, 30}}) {
            compile("Priv", "import java.security.*;\n", PRIV.formatted(
                    hops("demote", lengths[0]) + hops("late", lengths[1])));
            String label = options + Arrays.toString(lengths);
            Run off = solve("Priv", options, false);
            Run on = solve("Priv", options, true);
            assertRefines(off, on, execute("Priv"), label);
            for (String at : List.of("atCap", "atLate", "atFree", "atEx")) {
                assertEquals(Set.of("Box"), on.at(at), at + " " + label);
            }
            assertEquals(5, on.demotions(), label);
            PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
            Set<Decisions.Decision> decisions = pta.getResult(Decisions.KEY);
            Set<String> dropped = decisions.stream().filter(one -> one.kind().equals("function-context-dropped"))
                    .map(Decisions.Decision::answer).collect(Collectors.toSet());
            assertEquals(on.demoted().stream().map(JMethod::toString).collect(Collectors.toSet()), dropped, label);
            for (boolean inside : new boolean[]{true, false}) {
                assertEquals(5, pta.getCSCallGraph().edges()
                        .filter(DoPriviledgedModel::isDoPrivilegedEdge)
                        .filter(e -> LambdaCreation.isContext(e.getCallee().getContext())
                                == inside)
                        .map(e -> e.getCallee().getMethod()).distinct().count(), label + inside);
            }
        }
    }

    /** The same program as the fixture of LambdaTest, without a demotion. */
    @ParameterizedTest
    @ValueSource(strings = {"1-obj", "1-call", "1-type"})
    void doPrivilegedOfTheLambdaFixture(String cs) {
        String path = "src/test/resources/pta/lambda";
        Run off = solve(path, "NativeModelWithLambda", "cs:" + cs + ";", false);
        Run on = solve(path, "NativeModelWithLambda", "cs:" + cs + ";", true);
        assertEquals(Set.of(), minus(on.facts(), off.facts()));
        // without contexts the option cannot remove a call edge here
        assertEquals(off.facts(), on.facts());
        assertEquals(3, contextsOf(on, "lambda$doPrivilegedWithLambda$"));
    }

    // ---------- objects that differ per context ----------

    private static final String CTOR = """
                static class User {
                    Object v;
                    User(Object v) { this.v = v; }
                    Object box(F s) { Box b = (Box) s.get(); b.f = v; return b.f; }
                    Object plain(F s) { Box b = (Box) s.get(); b.f = v; return b.f; }
                    Object arr(F s) { Object[] a = (Object[]) s.get(); a[0] = v; return a[0]; }
                }
                static Object mkBox() { F t = Box::new; return t.get(); }
                static Object mkRefl() {
                    try { return Box.class.newInstance(); } catch (Exception e) { return null; }
                }
                static Object mkArr() { return java.util.Arrays.copyOf(new Object[1], 1); }
                static F late(F s) { return s; }
            %s
                public static void main(String[] args) {
                    User a = new User(new A());
                    User b = new User(new B());
                    F s1 = () -> mkBox();
                    F s2 = () -> mkRefl();
                    F s3 = () -> mkArr();
                    F s4 = () -> s1.get();
                    F s5 = Main::mkBox;
                    F s6 = s1::get;
                    F s7 = Box::new;
                    F s8 = () -> s7.get();
                    F s9 = () -> new Box();
            %s
                    Object last = a.box(late(s1));
                    at0(last);
                }
            """;

    static String ctor() {
        StringBuilder probes = new StringBuilder("    static void at0(Object o) { see(\"at0\", o); }\n");
        StringBuilder calls = new StringBuilder();
        for (int i = 1; i <= 9; ++i) {
            String method = i == 3 ? "arr" : i == 9 ? "plain" : "box";
            for (String user : List.of("a", "b")) {
                String probe = "at" + user.toUpperCase() + i;
                probes.append("    static void ").append(probe).append("(Object o) { see(\"")
                        .append(probe).append("\", o); }\n");
                calls.append("        ").append(probe).append("(").append(user).append('.')
                        .append(method).append("(s").append(i).append("));\n");
            }
        }
        return CTOR.formatted(probes, calls).replace("Main::", "Ctor::");
    }

    /**
     * The objects of constructor references, reflective creations and
     * {@code Arrays.copyOf} in a body or below it differ per caller without
     * the option; one object per creation would merge what the callers store
     * into it, so the body is demoted.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-call, client", "1-type, ''"})
    void contextObjectsStayPerCaller(String cs, String client) throws Exception {
        compile("Ctor", ctor());
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT);
        Run off = solve("Ctor", options, false);
        Run on = solve("Ctor", options, true);
        assertRefines(off, on, execute("Ctor"), options);
        for (int i = 1; i <= 9; ++i) {
            assertEquals(off.at("atA" + i), on.at("atA" + i), "s" + i + " " + options);
            assertTrue(on.at("atA" + i).contains("A"), "s" + i + " " + options);
        }
        if (cs.equals("1-obj")) {
            assertEquals(Set.of("A"), on.at("atA1"));
            assertEquals(Set.of("A"), on.at("atA4"));
            assertEquals(Set.of("A"), on.at("atA8"));
            assertTrue(on.demoted().stream().anyMatch(m -> m.getName().equals("mkBox")));
            // new Box() has the empty heap context either way
            assertEquals(Set.of("A", "B"), on.at("atA9"));
        }
        assertFalse(on.demoted().isEmpty(), options);
    }

    static final String LATE = """
                static F kept;
                static void atEarly(Object o) { see("atEarly", o); }
                static void atLate(Object o) { see("atLate", o); }
                static class Caller { Object call(F f) { return f.get(); } }
                static F mk(F t) { return () -> t.get(); }
                static class Early { static Object early(F f) { return f.get(); } }
                public static void main(String[] args) {
                    F f = mk(pick());
                    atEarly(new Caller().call(f));
                    kept = hopF(f, 12);
                    atLate(hop(3));
                    atLate(Early.early(kept));
                }
                static F pick() { return hopF(Box::new, 4); }
                static F hopF(F f, int n) { return n == 0 ? f : hopF(f, n - 1); }
                static Object hop(int n) {
                    return n == 0 ? new Caller().call(kept) : hop(n - 1);
                }
            """;

    /**
     * A demotion after the calls are in the call graph, and calls after the
     * demotion, both get the call without the option.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, client", "1-type, client"})
    void earlyAndLateCallsOfADemotedBody(String cs, String client) throws Exception {
        compile("Late", LATE);
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT);
        Run off = solve("Late", options, false);
        Run on = solve("Late", options, true);
        assertRefines(off, on, execute("Late"), options);
        assertEquals(Set.of("Box"), on.at("atEarly"), options);
        assertEquals(Set.of("Box"), on.at("atLate"), options);
        assertTrue(on.demotions() > 0, options);
    }

    static final String CHAIN = """
                static void at(Object o) { see("at", o); }
                static F mk(F t) { return () -> t.get(); }
                static class Caller { Object call(H h, F f) { return h.of(f); } }
                public static void main(String[] args) {
                    at(new Caller().call(F::get, mk(Box::new)));
                }
            """;

    /**
     * A call of a demoted body through a method reference, at a call site
     * with an argument: the argument is no argument of the body.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-call, client", "1-type, client"})
    void chainedCallsOfADemotedBody(String cs, String client) throws Exception {
        compile("Chain", CHAIN);
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT);
        Run off = solve("Chain", options, false);
        Run on = solve("Chain", options, true);
        assertRefines(off, on, execute("Chain"), options);
        assertEquals(Set.of("Box"), on.at("at"), options);
        assertEquals(1, on.demotions(), options);
    }

    static final String FORMS = """
                static void atEarly(Object o) { see("atEarly", o); }
                static void atLate(Object o) { see("atLate", o); }
                static void atFree(Object o) { see("atFree", o); }
                static void atBoth(Object o) { see("atBoth", o); }
                static F mk(F t) { return () -> t.get(); }
                static F mkBoth(F t) { return () -> t.get(); }
                static Object free() { F t = Box::new; return t.get(); }
                static class Caller {
                    Object chained(H h, F f) { return h.of(f); }
                    Object both(F f) { return f.get(); }
                }
            %s
                public static void main(String[] args) {
                    F f = mk(demote(Box::new));
                    atEarly(new Caller().chained(F::get, f));
                    atLate(new Caller().chained(F::get, late(f)));
                    atFree(new Caller().chained(F::get, Forms::free));
                    Caller c = new Caller();
                    F x = mkBoth(Box::new);
                    atBoth(c.both(direct(x)));
                    atBoth(c.both(chain(x::get)));
                }
            """;

    /** A chain of calls that the argument passes before the result has it. */
    static String hops(String name, int length) {
        StringBuilder text = new StringBuilder();
        for (int i = 0; i < length; ++i) {
            text.append("    static F ").append(i == 0 ? name : name + i).append("(F f) { return ")
                    .append(i + 1 < length ? name + (i + 1) + "(f)" : "f").append("; }\n");
        }
        return text.toString();
    }

    /**
     * Calls of demoted bodies in both forms, with and without captured
     * variables: before and after the demotion, and one call site with both
     * forms, either of them first.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, shared", "1-obj, client", "1-call, ''", "1-call, client",
            "1-type, shared"})
    void bothFormsOfCallsOfDemotedBodies(String cs, String client) throws Exception {
        String options = "cs:" + cs + ";" + switch (client) {
            case "" -> "";
            case "shared" -> "lambda-shared-edges:true;";
            default -> CLIENT;
        };
        for (int[] lengths : new int[][]{{1, 1, 1, 30}, {1, 30, 30, 1}, {30, 1, 1, 30},
                {30, 60, 30, 1}}) {
            compile("Forms", FORMS.formatted(hops("demote", lengths[0]) + hops("late", lengths[1])
                    + hops("direct", lengths[2]) + hops("chain", lengths[3])));
            String label = options + Arrays.toString(lengths);
            Run off = solve("Forms", options, false);
            Run on = solve("Forms", options, true);
            assertRefines(off, on, execute("Forms"), label);
            for (String at : List.of("atEarly", "atLate", "atFree", "atBoth")) {
                assertEquals(Set.of("Box"), on.at(at), at + " " + label);
            }
            assertEquals(3, on.demotions(), label);
            PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
            // lambda-own-args-direct makes the call through x::get, which
            // passes on the call site's own arguments, the call site's own
            // call of x: one direct edge instead of a chained one beside it
            Set<Boolean> expected = options.contains("lambda-own-args-direct:true;")
                    ? Set.of(true) : Set.of(true, false);
            for (boolean inside : new boolean[]{true, false}) {
                Set<Boolean> forms = pta.getCSCallGraph().edges()
                        .filter(e -> e.getCallSite().getCallSite().getContainer().getName()
                                .equals("both"))
                        .filter(e -> e.getCallee().getMethod().getName()
                                .startsWith("lambda$mkBoth$"))
                        .filter(e -> LambdaCreation.isContext(e.getCallee().getContext())
                                == inside)
                        .map(e -> ((LambdaCallEdge) e).getSource().getSamArgs() == null)
                        .collect(Collectors.toSet());
                assertEquals(expected, forms, label + inside);
            }
        }
    }

    /**
     * All sources of a solve, those of the replaced edges too, are interned:
     * one object per invokedynamic, context and arguments.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, client", "1-call, client"})
    void oneSourceObjectPerValue(String cs, String client) throws Exception {
        compile("Chain", CHAIN);
        compile("Forms", FORMS.formatted(hops("demote", 30) + hops("late", 1)
                + hops("direct", 1) + hops("chain", 30)));
        compile("Gain", GAIN + "    public static void main(String[] args) { Cr.run(); }\n");
        for (String main : List.of("Chain", "Forms", "Gain")) {
            for (boolean ownArgs : new boolean[]{false, true}) {
                String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT)
                        + "lambda-own-args-direct:" + ownArgs + ";";
                Run on = solve(main, options, true);
                assertEquals(!main.equals("Gain"), on.demotions() > 0, main + options);
                List<LambdaSource> sources = Probe.sources;
                assertEquals(new HashSet<>(sources).size(), sources.size(), main + options);
                long chained = sources.stream().filter(LambdaSource::isChained).count();
                assertEquals(main.equals("Forms") || main.equals("Chain"), chained > 0,
                        main + options);
                assertTrue(sources.stream().filter(s -> !s.isChained())
                        .allMatch(LambdaSource.OfCreation.class::isInstance), main + options);
            }
        }
    }

    static final String LAZY = """
                static void atA(Object o) { see("atA", o); }
                static Object member() {
                    try { return Box.class.getDeclaredField("f"); }
                    catch (NoSuchFieldException e) { return null; }
                }
                static class Caller { Object call(F f) { return f.get(); } }
                public static void main(String[] args) {
                    F f = () -> member();
                    atA(new Caller().call(f));
                    atA(new Caller().call(f));
                }
            """;

    /** The lazy member placeholder of a creation context is a context object. */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-type, client"})
    void placeholdersStayPerCaller(String cs, String client) throws Exception {
        compile("Members", LAZY);
        String options = "cs:" + cs + ";reflection-members-lazy:0;"
                + (client.isEmpty() ? "" : CLIENT);
        Run off = solve("Members", options, false);
        Run on = solve("Members", options, true);
        Set<String> real = execute("Members");
        assertRefines(off, on, real, options);
        assertEquals(Set.of("atA java.lang.reflect.Field"), real);
        assertEquals(real, on.seen(), options);
        // under a call site the body's member() has the context of its call
        assertEquals(cs.equals("1-call") ? 0 : 1, on.demotions(), options);
    }

    // ---------- the other objects and pointers of a site or a context ----------

    private static final String ANNOS = """
                @java.lang.annotation.Retention(java.lang.annotation.RetentionPolicy.RUNTIME)
                @interface Mark {}
                static class Fake implements Mark {
                    public Class<? extends Annotation> annotationType() { return Mark.class; }
                }
                static class FakeA extends Fake {}
                static class FakeB extends Fake {}
                static class Target { public static void m(@Mark Object o) {} }
                static void atA(Object o) { see("atA", o); }
                static void atB(Object o) { see("atB", o); }
                static void atInner(Object o) { see("atInner", o); }
                static void atOuter(Object o) { see("atOuter", o); }
                static Object annos() {
                    try {
                        return Target.class.getDeclaredMethod("m", Object.class)
                                .getParameterAnnotations();
                    } catch (NoSuchMethodException e) {
                        return null;
                    }
                }
                static class User {
                    final Annotation v;
                    User(Annotation v) { this.v = v; }
                    Object go(F f) {
                        Annotation[][] x = (Annotation[][]) f.get();
                        Annotation[] y = x[0];
                        y[0] = v;
                        return y[0];
                    }
                    Object outer(F f) {
                        Annotation[][] x = (Annotation[][]) f.get();
                        Annotation[] y = {v};
                        x[0] = y;
                        return x[0][0];
                    }
                }
                public static void main(String[] args) {
                    Annotation[][] x = (Annotation[][]) annos();
                    atInner(x[0]);
                    User a = new User(new FakeA());
                    User b = new User(new FakeB());
                    F f = () -> annos();
                    F g = () -> f.get();
                    F h = Annos::annos;
                    atA(a.go(f)); atB(b.go(f));
                    atA(a.go(g)); atB(b.go(g));
                    atA(a.go(h)); atB(b.go(h));
                    atA(a.outer(f)); atB(b.outer(h));
                    atOuter(f.get());
                }
            """;

    /**
     * The arrays of parameter annotations: the outer one reaches the result
     * under the empty heap context and the inner one under the context of
     * the call, in which the outer one's elements are kept, too.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-call, client"})
    void parameterAnnotations(String cs, String client) throws Exception {
        compile("Annos", "import java.lang.annotation.Annotation;\n", ANNOS);
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT);
        Run off = solve("Annos", options, false);
        Run on = solve("Annos", options, true);
        Set<String> real = execute("Annos");
        assertTrue(real.containsAll(Set.of("atA Annos$FakeA", "atB Annos$FakeB")));
        assertRefines(off, on, real, options);
        assertTrue(on.facts().stream().anyMatch(f -> f.contains("ParamAnnotations")), options);
        assertEquals(off.at("atOuter"), on.at("atOuter"), options);
        assertEquals(off.seen(), on.seen(), options);
        assertTrue(on.seen().contains("atA Annos$FakeA"), options);
        System.out.println("[zsb] atInner " + options + " off=" + off.at("atInner"));
        assertFalse(off.at("atInner").isEmpty(), options);
        assertEquals(off.at("atInner"), on.at("atInner"), options);
        assertTrue(on.demotions() > 0, options);
    }

    private static final String ARRAYS = """
                public static class BoxA extends Box {}
                public static class BoxB extends Box {}
                public static class BoxC extends Box {}
                static void atA(Object o) { see("atA", o); }
                static void atB(Object o) { see("atB", o); }
                static void atIn(Object o) { see("atIn", o); }
                static void atMain(Object o) { see("atMain", o); }
                static Object arr() {
                    int[] d = {1, 1, 1};
                    return java.lang.reflect.Array.newInstance(Box.class, d);
                }
                static Object arrIn() {
                    int[] d = {1, 1, 1};
                    return java.lang.reflect.Array.newInstance(Box.class, d);
                }
                static class User {
                    final Box[][] v;
                    final Box b;
                    User(Box[][] v, Box b) { this.v = v; this.b = b; }
                    Object go(F f) {
                        Object[] x = (Object[]) f.get();
                        x[0] = v;
                        Box[][][] y = (Box[][][]) x;
                        return y[0][0][0];
                    }
                    Object in(F f) {
                        Box[][][] x = (Box[][][]) f.get();
                        x[0][0][0] = b;
                        return x[0][0][0];
                    }
                }
                public static void main(String[] args) {
                    User a = new User(new Box[][]{{new BoxA()}}, new BoxA());
                    User b = new User(new Box[][]{{new BoxB()}}, new BoxB());
                    F f = () -> arr();
                    F g = () -> f.get();
                    F h = Arrays::arr;
                    atA(a.go(f)); atB(b.go(f));
                    atA(a.go(g)); atB(b.go(g));
                    atA(a.go(h)); atB(b.go(h));
                    F i = () -> arrIn();
                    atIn(a.in(i)); atIn(b.in(i));
                    Box[][][] m = (Box[][][]) arrIn();
                    m[0][0][0] = new BoxC();
                    atMain(m[0][0][0]);
                }
            """;

    /** The nested arrays of a reflective creation of three dimensions. */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-call, client"})
    void nestedReflectiveArrays(String cs, String client) throws Exception {
        compile("Arrays", ARRAYS);
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT);
        Run off = solve("Arrays", options, false);
        Run on = solve("Arrays", options, true);
        Set<String> real = execute("Arrays");
        assertTrue(real.containsAll(Set.of("atA Arrays$BoxA", "atB Arrays$BoxB",
                "atIn Arrays$BoxA", "atMain Arrays$BoxC")));
        assertRefines(off, on, real, options);
        assertTrue(on.facts().stream().anyMatch(f -> f.contains("ReflectiveObj")
                && f.contains("[0]")), options);
        assertEquals(off.seen(), on.seen(), options);
        assertTrue(on.at("atA").contains("BoxA") && on.at("atB").contains("BoxB"), options);
        if (cs.equals("1-obj")) {
            assertEquals(Set.of("BoxA"), on.at("atA"), options);
            assertEquals(Set.of("BoxB"), on.at("atB"), options);
        }
        assertTrue(on.demotions() > 0, options);
    }

    private static final String TAINT = """
                static Object tainted = new D();
                static Object src() { return new A(); }
                static Object[] srcs() { return new Object[]{new B()}; }
                static Object par(Object p) { return p; }
                static Object move(Object p) { return p; }
                static void sink(Object o) { }
                static void at(Object o) { see("at", o); }
                static void sinkClean(Object o) { sink(o); }
                static void sinkKept(Object o) { sink(o); }
                static void sinkCall(Object o) { sink(o); }
                static void sinkArray(Object o) { sink(o); }
                static void sinkField(Object o) { sink(o); }
                static void sinkParam(Object o) { sink(o); }
                static void sinkMove(Object o) { sink(o); }
                static void sinkDemoted(Object o) { sink(o); }
                static void sinkChained(Object o) { sink(o); }
                static class S { Object f; }
                static class K {
                    final S s;
                    final Object v;
                    K(S s, Object v) { this.s = s; this.v = v; }
                    F mk() { S t = s; Object w = v; return () -> { t.f = w; return w; }; }
                }
                static class P0 { static K of(S s, Object v) { return new K(s, v); } }
                static class P1 { static K of(S s, Object v) { return new K(s, v); } }
                static class Caller { Object call(F f) { return f.get(); } }
                static F mkMove(Object v) { return () -> move(v); }
                static F mkBox(F t) {
                    return () -> { Box b = (Box) t.get(); b.f = src(); return b; };
                }
                public static void main(String[] args) {
                    S k0 = new S();
                    S k1 = new S();
                    Caller c = new Caller();
                    c.call(P0.of(k0, src()).mk());
                    c.call(P1.of(k1, new C()).mk());
                    sinkKept(k0.f);
                    sinkClean(k1.f);
                    F call = () -> src();
                    sinkCall(call.get());
                    F array = () -> srcs()[0];
                    sinkArray(array.get());
                    F field = () -> tainted;
                    sinkField(field.get());
                    F param = () -> par(new C());
                    sinkParam(param.get());
                    sinkMove(mkMove(src()).get());
                    Box b = (Box) new Caller().call(mkBox(Box::new));
                    sinkDemoted(b.f);
                    F chained = call::get;
                    sinkChained(chained.get());
                    at(b);
                }
            """;

    /** @return the sinks that a solve of the program found tainted objects in */
    private static Set<String> taintedSinks() {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<?> flows = pta.getResult("pascal.taie.analysis.pta.plugin.taint.TaintAnalysis");
        Set<String> sinks = new TreeSet<>();
        for (Object flow : flows) {
            Matcher m = Pattern.compile("void sink([A-Z]\\w*)\\(").matcher(flow.toString());
            if (m.find()) {
                sinks.add(m.group(1));
            }
        }
        return sinks;
    }

    /** Taint objects made and moved in bodies of every kind, and kept apart. */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-call, client", "1-type, ''",
            "1-type, client"})
    void taintObjects(String cs, String client) throws Exception {
        compile("Taint", TAINT);
        String options = "cs:" + cs + ";taint-config:src/test/resources/pta/lambda/"
                + "creation-taint.yml;" + (client.isEmpty() ? "" : CLIENT)
                // the taint plugin reads the pointer flow graph at the finish
                + "release-pointer-flow-graph:false;";
        Run off = solve("Taint", options, false);
        Set<String> all = taintedSinks();
        Run on = solve("Taint", options, true);
        Set<String> found = taintedSinks();
        assertRefines(off, on, execute("Taint"), options);
        Set<String> real = new TreeSet<>(Set.of("Kept", "Call", "Array", "Field", "Param",
                "Move", "Demoted", "Chained"));
        assertEquals(real, found, options);
        real.add("Clean");
        assertEquals(real, all, options);
        assertTrue(on.facts().stream().anyMatch(f -> f.contains("TaintObj")), options);
        assertTrue(on.demotions() > 0, options);
    }

    private static final String RELAYS = """
                interface S { void put(Object o); Object got(); }
                static class S1 implements S {
                    Object f; public void put(Object o) { f = o; } public Object got() { return f; }
                }
                static class S2 implements S {
                    Object f; public void put(Object o) { f = o; } public Object got() { return f; }
                }
                static class S3 implements S {
                    Object f; public void put(Object o) { f = o; } public Object got() { return f; }
                }
                static final S[] ALL = {new S1(), new S2(), new S3()};
                static int next;
                static S any() { return ALL[next++ % 3]; }
                static class T { Object f; }
                static void atA(Object o) { see("atA", o); }
                static void atB(Object o) { see("atB", o); }
                static void atPut(Object o) { see("atPut", o); }
                static void atTarget(Object o) { see("atTarget", o); }
                static Object target(Object o) { atTarget(o); return o; }
                static Object invoke(Object[] args) {
                    try {
                        return Relays.class.getDeclaredMethod("target", Object.class)
                                .invoke(null, args);
                    } catch (Exception e) {
                        return null;
                    }
                }
                static Object put(S s, Object v) { s.put(v); return s.got(); }
                static class K {
                    final T t;
                    final Object v;
                    final Object[] args;
                    K(T t, Object v, Object[] args) { this.t = t; this.v = v; this.args = args; }
                    F mkPut() { Object w = v; return () -> put(any(), w); }
                    F mkArgs() { T u = t; Object[] a = args;
                        return () -> { u.f = invoke(a); return u.f; }; }
                    F mkBoth(F b) { Object w = v; Object[] a = args;
                        return () -> { b.get(); put(any(), w); return invoke(a); }; }
                }
                static class P0 { static K of(T t, Object v, Object[] a) { return new K(t, v, a); } }
                static class P1 { static K of(T t, Object v, Object[] a) { return new K(t, v, a); } }
                static Object call(F f) { return f.get(); }
                public static void main(String[] args) {
                    T ta = new T();
                    T tb = new T();
                    K a = P0.of(ta, new A(), new Object[]{new A()});
                    K b = P1.of(tb, new B(), new Object[]{new B()});
                    for (int i = 0; i < 4; ++i) {
                        atPut(call(a.mkPut()));
                        atPut(call(b.mkPut()));
                    }
                    call(a.mkArgs());
                    call(b.mkArgs());
                    atA(ta.f);
                    atB(tb.f);
                    F box = Box::new;
                    atPut(call(a.mkBoth(box)));
                    atPut(call(b.mkBoth(box)));
                }
            """;

    /**
     * The relay pointers of call hubs, whose members are call sites under
     * creation contexts and under replaced ones, and those of the argument
     * arrays of reflective calls.
     */
    @ParameterizedTest
    @ValueSource(strings = {"1-obj", "1-call"})
    void relayPointers(String cs) throws Exception {
        compile("Relays", RELAYS);
        Run plain = solve("Relays", "cs:" + cs + ";", true);
        for (String hubs : List.of("", "call-batching:batched;call-hubs:true;", CLIENT)) {
            String options = "cs:" + cs + ";" + hubs;
            Run off = solve("Relays", options, false);
            Run on = solve("Relays", options, true);
            PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
            Set<String> real = execute("Relays");
            assertTrue(real.containsAll(Set.of("atA Relays$A", "atB Relays$B",
                    "atPut Relays$A", "atPut Relays$B", "atTarget Relays$A",
                    "atTarget Relays$B")));
            assertEquals(Set.of(), minus(real, off.seen()), options);
            assertRefines(off, on, real, options);
            assertEquals(plain.facts(), on.facts(), options);
            assertEquals(Set.of("A", "B"), off.at("atA"), options);
            if (!cs.equals("1-call")) {
                // under a call site invoke(...) has the context of its call
                assertEquals(Set.of("A"), on.at("atA"), options);
                assertEquals(Set.of("B"), on.at("atB"), options);
            }
            assertTrue(on.demotions() > 0, options);
            if (!cs.equals("1-call")) {
                assertTrue(Probe.relays.contains("ReflectiveArgsRelay of a creation"), options);
            }
            assertTrue(Probe.relays.contains("ReflectiveArgsRelay"), options);
            if (!hubs.isEmpty()) {
                assertTrue(Probe.relays.contains("CallHubRelay"), options);
                for (boolean inside : new boolean[]{true, false}) {
                    boolean members = pta.getCSCallGraph().reachableMethods()
                            .filter(m -> m.getMethod().getName().equals("put")
                                    && m.getMethod().isStatic())
                            .filter(m -> LambdaCreation.isContext(m.getContext()) == inside)
                            .flatMap(m -> pta.getCSCallGraph().callSitesIn(m))
                            .anyMatch(s -> s.getHubCount() > 0);
                    if (!cs.equals("1-call")) {
                        assertTrue(members, "a member " + inside + " " + options);
                    }
                }
            }
        }
    }

    // ---------- every way into a body ----------

    static final String WAYS = """
                static class Ex extends RuntimeException {
                    Object o;
                    Ex(Object o) { this.o = o; }
                }
                static class Lazy {
                    static Object x = init();
                    static Object init() { Object c = new C(); atClinit(c); return c; }
                }
                interface S extends F, java.io.Serializable {}
                static Object make() { Object o = new A(); atMake(o); return o; }
                static Object pass(Object v) { atPass(v); return v; }
                static F capture(Object v) { return () -> pass(v); }
                static Object synBody(Object v) { atSynBody(v); return v; }
                static F syn(Object v) { return () -> synBody(v); }
                static S ser(String v) { return () -> serBody(v); }
                static Object serBody(Object v) { atSerBody(v); return v; }
                static Object boom(Object v) { throw new Ex(v); }
                static F thrower(Object v) { return () -> boom(v); }
                static F nested(Object v) {
                    return () -> { F in = () -> pass(v); return in.get(); };
                }
                static F curried(Object v) {
                    return () -> { F in = () -> pass(v); return in; };
                }
            %s
                public static void main(String[] args) throws Throwable {
                    atCall(capture(new A()).get());
                    F f = capture(new B());
                    F r = f::get;
                    atChained(r.get());
                    H h = F::get;
                    atUnbound(h.of(capture(new C())));
                    atDefault(capture(new D()).twice());
                    F m = Ways::make;
                    atRef(m.get());
                    atDirect(make());
                    atReflect(Ways.class.getDeclaredMethod("make").invoke(null));
                    atReflectRun(F.class.getMethod("get").invoke(capture(new D())));
                    java.lang.invoke.MethodHandle mh = java.lang.invoke.MethodHandles.lookup()
                            .findStatic(Ways.class, "make",
                                    java.lang.invoke.MethodType.methodType(Object.class));
                    Object handled = (Object) mh.invoke();
                    atHandle(handled);
                    for (java.lang.reflect.Method x : Ways.class.getDeclaredMethods()) {
                        if (x.getName().startsWith("lambda$syn$")) {
                            x.setAccessible(true);
                            atSynthetic(x.invoke(null, new Object[]{new D()}));
                        }
                    }
                    java.io.ByteArrayOutputStream out = new java.io.ByteArrayOutputStream();
                    java.io.ObjectOutputStream oos = new java.io.ObjectOutputStream(out);
                    oos.writeObject(ser("text"));
                    oos.flush();
                    Object in = new java.io.ObjectInputStream(
                            new java.io.ByteArrayInputStream(out.toByteArray())).readObject();
                    atDeser(((F) in).get());
                    atSer(ser("more").get());
                    try { thrower(new A()).get(); } catch (Ex e) { atCaught(e.o); }
                    F z = () -> Lazy.x;
                    atLazy(z.get());
                    atNested(nested(new B()).get());
                    atCurried(((F) curried(new C()).get()).get());
                    F bx = () -> new Box();
                    Box b1 = (Box) bx.get();
                    b1.f = new D();
                    atHeap(b1.f);
                }
            """;

    static final List<String> WAY_PROBES = List.of("atClinit", "atMake", "atPass",
            "atSynBody", "atSerBody", "atCall", "atChained", "atUnbound", "atDefault", "atRef",
            "atDirect", "atReflect", "atReflectRun", "atHandle", "atSynthetic", "atDeser",
            "atSer", "atCaught", "atLazy", "atNested", "atCurried", "atHeap");

    /** The ways that the analysis without the option does not follow, all of them. */
    private static final Set<String> WAY_HOLES = Set.of("atHandle", "atDeser");

    static String probes(List<String> names) {
        return names.stream()
                .map(p -> "    static void " + p + "(Object o) { see(\"" + p + "\", o); }\n")
                .collect(Collectors.joining());
    }

    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-call, client", "1-type, ''",
            "1-type, client"})
    void everyWayIntoABody(String cs, String client) throws Exception {
        compile("Ways", WAYS.formatted(probes(WAY_PROBES)));
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT);
        Set<String> real = execute("Ways");
        for (String probe : WAY_PROBES) {
            assertTrue(real.stream().anyMatch(s -> s.startsWith(probe + " ")), probe);
        }
        Run off = solve("Ways", options, false);
        Run on = solve("Ways", options, true);
        assertRefines(off, on, real, options);
        Set<String> holes = minus(real, off.seen()).stream()
                .map(s -> s.substring(0, s.indexOf(' ')))
                .collect(Collectors.toCollection(TreeSet::new));
        assertEquals(new TreeSet<>(WAY_HOLES), holes, "holes of the base, " + options);
        assertEquals(minus(real, off.seen()), minus(real, on.seen()), options);
        // the method reference enters make under a creation context, and the
        // direct and the reflective call do not
        assertEquals(1, contextsOf(on, "make"));
        assertTrue(on.facts().contains("reached <Ways: java.lang.Object make()>"));
        assertFalse(on.creations().isEmpty());
        // lambda objects of a creation context demote nothing
        assertTrue(on.demoted().stream().noneMatch(
                m -> m.getName().startsWith("lambda$curried$")), options);
    }

    private static final String ONE_ARG = """
                interface One { Object apply(Object o); }
                static class User {
                    Object v;
                    User(Object v) { this.v = v; }
                    Object go(One g) { return g.apply(v); }
                    Object get(One g) { Object x = g.apply(v); return g.apply(x); }
                }
                static One capture(Object c) { return x -> x == null ? c : x; }
                static Object same(Object o) { return o; }
                static void atA(Object o) { see("atA", o); }
                static void atB(Object o) { see("atB", o); }
                static void atC(Object o) { see("atC", o); }
                public static void main(String[] args) {
                    User a = new User(new A());
                    User b = new User(new B());
                    One g = x -> x;
                    atA(a.go(g));
                    atB(b.go(g));
                    One r = OneArg::same;
                    atA(a.get(r));
                    atB(b.get(r));
                    atC(new User(new D()).go(capture(new C())));
                }
            """;

    /** The body of a lambda with a parameter keeps its callers apart. */
    @ParameterizedTest
    @ValueSource(strings = {"", CLIENT})
    void lambdasWithParametersKeepTheirContexts(String options) throws Exception {
        compile("OneArg", ONE_ARG);
        Run off = solve("OneArg", "cs:1-obj;" + options, false);
        Run on = solve("OneArg", "cs:1-obj;" + options, true);
        assertRefines(off, on, execute("OneArg"), options);
        assertEquals(off.facts(), on.facts());
        assertEquals(Set.of("A"), on.at("atA"));
        assertEquals(Set.of(), on.creations());
    }

    // ---------- termination ----------

    static final String NEST = """
                static int n;
                static void at(Object o) { see("at", o); }
                static Object go(F s) { return n++ < 5 ? mk(s).get() : s.get(); }
                static F mk(F s) { return () -> go(s); }
                static F more(F s) { return () -> n++ < 9 ? more(more(s)).get() : s.get(); }
                static F own(F[] self) { return () -> n++ < 12 ? self[0].get() : new B(); }
                public static void main(String[] args) {
                    at(mk(() -> new A()).get());
                    at(more(() -> new C()).get());
                    F[] self = new F[1];
                    self[0] = own(self);
                    at(self[0].get());
                }
            """;

    /**
     * Lambdas created by their own bodies: only the creations outside of a
     * creation context have one.
     */
    @ParameterizedTest
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, client", "1-type, client"})
    void nestingEnds(String cs, String client) throws Exception {
        compile("Nest", NEST);
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT);
        Run off = solve("Nest", options, false);
        Run on = solve("Nest", options, true);
        assertRefines(off, on, execute("Nest"), options);
        assertEquals(Set.of("A", "B", "C"), on.at("at"), options);
        assertTrue(on.creations().stream().noneMatch(
                s -> s.indexOf("creation") != s.lastIndexOf("creation")), options);
        if (cs.equals("1-obj")) {
            // of mk, of more and own, and of the two lambdas of main
            assertEquals(5, on.creations().size(), on.creations().toString());
        }
    }

    // ---------- the hook ----------

    /** Selectors whose contexts read other contexts have no such context. */
    @Test
    void selectorsOfOtherLimitsHaveNone() throws IOException {
        compile("Two", TWO);
        for (String cs : List.of("ci", "2-obj", "1-obj-1h", "2-call", "2-type", "1-call-1h")) {
            Run off = solve("Two", "cs:" + cs + ";", false);
            Run on = solve("Two", "cs:" + cs + ";", true);
            assertEquals(off.facts(), on.facts(), cs);
            assertEquals(Set.of(), on.creations(), cs);
        }
    }

    @Test
    void hookOfTheSelectors() {
        LambdaCreation creation = new LambdaCreation(null, null);
        for (String cs : List.of("1-obj", "1-call", "1-type")) {
            ContextSelector selector = ContextSelectorFactory.makePlainSelector(cs);
            Context context = selector.selectLambdaBodyContext(creation, null);
            assertNotNull(context, cs);
            assertTrue(LambdaCreation.isContext(context), cs);
            assertSame(context, selector.selectLambdaBodyContext(
                    new LambdaCreation(null, null), null), cs);
            assertFalse(LambdaCreation.isContext(selector.getEmptyContext()), cs);
            assertNotNull(ContextSelectorFactory.makeSelectiveSelector(cs, m -> true, o -> true)
                    .selectLambdaBodyContext(creation, null), cs);
            assertNull(ContextSelectorFactory.makeSelectiveSelector(cs, m -> false, o -> true)
                    .selectLambdaBodyContext(creation, null), cs);
        }
        for (String cs : List.of("ci", "2-obj", "1-obj-1h", "2-obj-0h")) {
            assertNull(ContextSelectorFactory.makePlainSelector(cs)
                    .selectLambdaBodyContext(creation, null), cs);
        }
    }

    @Test
    void refusesInteractiveTaint() throws IOException {
        compile("Two", TWO);
        assertFails("taint-interactive-mode", () -> solve(
                "Two", "cs:1-obj;taint-interactive-mode:true;", true));
    }

    @Test
    void refusesAndroidMode() {
        AnalysisOptions options = new AnalysisOptions(Map.of(
                "taint-interactive-mode", false,
                "reflection-inference", "string-constant"));
        LambdaCreationContexts.checkOptions("x", options, false);
        assertFails("Android mode", () ->
                LambdaCreationContexts.checkOptions("x", options, true));
    }

    /**
     * Its objects of unknown classes hold the context of their call site.
     */
    @Test
    void refusesSolarInference() throws IOException {
        compile("Two", TWO);
        String solar = "cs:1-obj;reflection-inference:solar;";
        assertFails("reflection-inference: solar", () -> solve("Two", solar, true));
        solve("Two", solar, false);
        Run none = solve("Two", "cs:1-obj;reflection-inference:null;", true);
        assertFalse(none.creations().isEmpty());
    }

    /**
     * That option only adds the analysis of the invokedynamics that make no
     * lambda objects; the lambda analysis runs without it.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, client", "1-type, client"})
    void worksWithoutHandleInvokedynamic(String cs, String client) throws Exception {
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT);
        compile("Gain", GAIN + "    public static void main(String[] args) { Cr.run(); }\n");
        compile("Ctor", ctor());
        for (String main : List.of("Gain", "Ctor")) {
            String without = options + "handle-invokedynamic:false;";
            Run with = solve(main, options + "handle-invokedynamic:true;", true);
            assertTrue(Probe.handlesInvokedynamic);
            Run off = solve(main, without, false);
            Run on = solve(main, without, true);
            assertFalse(Probe.handlesInvokedynamic);
            assertRefines(off, on, execute(main), main + without);
            assertFalse(on.creations().isEmpty(), without);
            assertEquals(with.creations(), on.creations(), without);
            assertEquals(with.facts(), on.facts(), without);
            assertEquals(with.demotions(), on.demotions(), without);
            assertEquals(main.equals("Ctor"), on.demotions() > 0, without);
        }
    }

    // ---------- the verify mode ----------

    private static void assertFails(String text, Runnable run) {
        Throwable thrown = assertThrows(Throwable.class, run::run);
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            if (t.getMessage() != null && t.getMessage().contains(text)) {
                return;
            }
        }
        throw new AssertionError("no failure with \"" + text + "\"", thrown);
    }

    @ParameterizedTest
    @CsvSource({"Two, SetAdder, holds", "Two, FieldWriter, has contents",
            "Two, DirectCaller, enters a creation",
            "Two, Demoter, enters a demoted body alone",
            "Two, LongContext, one of the elements", "Members, MemberContext, a member placeholder"})
    void verifyFails(String main, String plugin, String text) throws IOException {
        compile(main, main.equals("Two") ? TWO : LAZY);
        String options = "cs:1-obj;reflection-members-lazy:0;plugins:["
                + getClass().getName() + "$" + plugin + "];";
        assertFails(text, () -> solve(main, options, true));
        System.clearProperty(VERIFY);
        try {
            solve(main, options, true);
        } finally {
            System.setProperty(VERIFY, "true");
        }
    }

    /** Adds something wrong for each method under a creation context. */
    abstract static class Wrong implements Plugin {

        protected Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            if (LambdaCreation.isContext(csMethod.getContext())
                    && csMethod.getMethod().getName().startsWith("lambda$make$")) {
                add(csMethod);
            }
        }

        abstract void add(CSMethod csMethod);
    }

    /** Marks every body demoted at a phase's end, without the replaced edges. */
    public static final class Demoter extends Wrong {

        @Override
        void add(CSMethod csMethod) {
        }

        @Override
        public void onPhaseFinish() {
            List<?> plugins = (List<?>) Probe.field(CompositePlugin.class,
                    Probe.field(DefaultSolver.class, solver, "plugin"), "allPlugins");
            for (Object plugin : plugins) {
                if (plugin instanceof LambdaAnalysis) {
                    Object contexts = Probe.field(LambdaAnalysis.class, plugin, "creationContexts");
                    ((Map<?, ?>) Probe.field(LambdaCreationContexts.class, contexts, "bodyOf"))
                            .values().forEach(Demoter::demote);
                }
            }
        }

        private static void demote(Object body) {
            try {
                Field demoted = body.getClass().getDeclaredField("demoted");
                demoted.setAccessible(true);
                demoted.setBoolean(body, true);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }
    }

    /** Reaches a method under a context of a creation and another element. */
    public static final class LongContext extends Wrong {

        @Override
        void add(CSMethod csMethod) {
            Object creation = csMethod.getContext().getElementAt(0);
            Context context = new TrieContext.Factory<>().make(creation, creation);
            solver.addCSMethod(solver.getCSManager().getCSMethod(context,
                    solver.getHierarchy().getClass("Two").getDeclaredMethod("none")));
        }
    }

    /** Reaches a method under a context of a placeholder of a creation context. */
    public static final class MemberContext extends Wrong {

        @Override
        void add(CSMethod csMethod) {
        }

        @Override
        public void onPhaseFinish() {
            solver.getCSManager().getObjects().stream()
                    .filter(o -> LazyMembers.isPlaceholder(o.getObject()))
                    .filter(o -> LambdaCreation.isContext(LazyMembers.context(o.getObject())))
                    .findFirst()
                    .ifPresent(o -> solver.addCSMethod(solver.getCSManager().getCSMethod(
                            new TrieContext.Factory<>().make((Object) o.getObject()),
                            LazyMembers.site(o.getObject()).getContainer()
                                    .getDeclaringClass().getDeclaredMethod("none"))));
        }
    }

    /** Adds an object of a creation context by a set that it makes. */
    public static final class SetAdder extends Wrong {

        @Override
        void add(CSMethod csMethod) {
            PointsToSet pts = solver.makePointsToSet();
            pts.addObject(solver.getCSManager().getCSObj(csMethod.getContext(),
                    solver.getHeapModel().getMockObj(() -> "Wrong", "wrong",
                            csMethod.getMethod().getDeclaringClass().getType())));
            solver.addVarPointsTo(csMethod.getContext(),
                    csMethod.getMethod().getIR().getParam(1), pts);
        }
    }

    /** Puts an object into the elements of a lambda object of a creation context. */
    public static final class FieldWriter extends Wrong {

        @Override
        void add(CSMethod csMethod) {
            solver.getCSManager().getObjects().stream()
                    .filter(o -> LambdaAnalysis.isLambdaObj(o.getObject()))
                    .findFirst()
                    .ifPresent(o -> solver.addPointsTo(solver.getCSManager().getArrayIndex(
                            solver.getCSManager().getCSObj(csMethod.getContext(),
                                    o.getObject())), o));
        }
    }

    /** Calls a body under its creation context from the entry. */
    public static final class DirectCaller extends Wrong {

        @Override
        void add(CSMethod csMethod) {
            solver.getCallGraph().entryMethods().findFirst().ifPresent(entry ->
                    entry.getMethod().getIR().invokes(false)
                            .filter(i -> i.isStatic()).findFirst()
                            .ifPresent(i -> solver.addCallEdge(new Edge<>(
                                    pascal.taie.analysis.graph.callgraph.CallKind.STATIC,
                                    solver.getCSManager().getCSCallSite(entry.getContext(), i),
                                    csMethod))));
        }
    }

    // ---------- random programs ----------

    /**
     * Each body of a pair calls a constructor reference: with
     * {@code lambda-new-heap-context:caller} its object has the creation
     * context, which demotes every pair body, so the pairs gain nothing and
     * the demotions are counted; with {@code selector} (heap limit 0) no
     * body is demoted and the pairs keep apart.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, client, caller", "1-call, client, caller", "1-obj, client, selector",
            "1-call, client, selector"})
    void randomProgramsOnlyLoseFacts(String cs, String client, String newHeap) throws Exception {
        String options = "cs:" + cs + ";" + (client.isEmpty() ? "" : CLIENT)
                + "lambda-new-heap-context:" + newHeap + ";";
        boolean demoting = newHeap.equals("caller");
        long removed = 0;
        long creations = 0;
        long removedOfCreators = 0;
        long demotions = 0;
        long effects = 0;
        long removedOfPairs = 0;
        long pairCreations = 0;
        long pairsApart = 0;
        for (int seed = 0; seed < 12; ++seed) {
            String main = "R" + seed;
            compile(main, new Program(seed).text());
            Set<String> real = execute(main);
            Run off;
            Run on;
            try {
                off = solve(main, options, false);
                on = solve(main, options, true);
            } catch (Throwable t) {
                throw new AssertionError("solve failed, seed " + seed + " " + options, t);
            }
            assertRefines(off, on, real, main + " " + options);
            assertEquals(Set.of(), minus(real, off.seen()), "missed by the base, " + main);
            for (String fact : minus(off.facts(), on.facts())) {
                if (fact.contains("$Pr") || fact.contains("atPr")) {
                    ++removedOfPairs;
                } else if (fact.contains("Cr")) {
                    ++removedOfCreators;
                } else {
                    ++removed;
                }
            }
            // the creations of the fixed part are counted apart
            creations += on.creations().stream()
                    .filter(c -> !c.contains("$Cr") && !c.contains("$Pr")).count();
            pairCreations += on.creations().stream().filter(c -> c.contains("$Pr")).count();
            demotions += on.demotions();
            effects += real.stream().filter(s -> !s.startsWith("at0 ")
                    && !s.startsWith("atCr") && !s.startsWith("atPr")).count();
            for (int pair = 0; pair < Program.PAIRS; ++pair) {
                int p = pair;
                for (String sink : List.of("0x", "1x")) {
                    assertEquals(1, real.stream()
                            .filter(s -> s.startsWith("atPr" + p + sink + " ")).count(), main);
                }
                if (on.at("atPr" + p + "0x").size() < off.at("atPr" + p + "0x").size()) {
                    ++pairsApart;
                }
            }
            assertTrue(real.containsAll(Set.of("atCrK0 " + main + "$A", "atCrK1 " + main + "$B",
                    "atCrM0 " + main + "$A", "atCrM1 " + main + "$B")), main);
        }
        System.out.println("[zsb] " + options + " removed=" + removed + " of creators="
                + removedOfCreators + " creations=" + creations + " demotions=" + demotions
                + " effects=" + effects + "; pairs: removed=" + removedOfPairs + " creations="
                + pairCreations + " apart=" + pairsApart + " of " + 12 * Program.PAIRS);
        assertTrue(removedOfCreators > 0, options);
        if (!demoting) {
            assertTrue(removedOfPairs >= 50, options + removedOfPairs);
            assertTrue(pairsApart >= 5, options + pairsApart);
        }
        assertTrue(pairCreations > 0, options);
        assertTrue(creations > 0, options);
        if (demoting) {
            assertTrue(demotions >= 10, options + demotions);
        }
        assertTrue(effects >= 200, options + effects);
    }

    /**
     * Makes programs of static and instance methods that make, pass, store,
     * call and catch; each statement is guarded and the calls are counted, so
     * that the program ends.
     */
    private static final class Program {

        private static final int METHODS = 3;

        private static final int POOLS = 3;

        private final Random random;

        private final StringBuilder text = new StringBuilder();

        private final StringBuilder probes = new StringBuilder();

        private static final int PAIRS = 4;

        private int names;

        /** The choices of the pairs, apart so that the rest does not change with them. */
        private final Random pairRandom;

        private Program(long seed) {
            random = new Random(seed * 31 + 7);
            pairRandom = new Random(seed * 17 + 3);
        }

        /**
         * Two creators with different captured variables, made by objects or
         * by a static method, whose lambda objects are used at the same two
         * sites: directly, through a method reference, in a creation's body
         * of another lambda, and with bodies that demote or that call on.
         */
        private void pair(int p) {
            String n = "Pr" + p;
            boolean objects = pairRandom.nextInt(3) > 0;
            String made = switch (pairRandom.nextInt(5)) {
                // each body uses q: the analysis fails for a lambda that no variable gets
                case 0 -> "{ q.get(); t.f = w; return w; }";
                case 1 -> "{ q.get(); return " + n + ".fill(t, w); }";
                case 2 -> "{ Object b = q.get(); t.f = w; return b; }";
                case 3 -> "{ q.get(); F in = () -> " + n + ".fill(t, w); return in.get(); }";
                default -> "{ q.get(); t.put(w); return t.f; }";
            };
            int first = pairRandom.nextInt(4);
            int second = (first + 1 + pairRandom.nextInt(3)) % 4;
            text.append("""
                        static void at@0x(Object o) { see("at@0x", o); }
                        static void at@1x(Object o) { see("at@1x", o); }
                        static void at@2x(Object o) { see("at@2x", o); }
                        static void at@3x(Object o) { see("at@3x", o); }
                        static class @S { Object f; void put(Object o) { f = o; } }
                        static class @K {
                            final @S s; final Object v;
                            @K(@S s, Object v) { this.s = s; this.v = v; }
                            F mk() { @S t = s; Object w = v; F q = Box::new; return () -> %s; }
                        }
                        static class @A { static @K of(@S s, Object v) { return new @K(s, v); } }
                        static class @B { static @K of(@S s, Object v) { return new @K(s, v); } }
                        static class @ {
                            static Object fill(@S s, Object v) { s.f = v; return v; }
                            static F mk(@S t, Object w) { F q = Box::new; return () -> %s; }
                            Object go(F f) { return f.get(); }
                            static Object call(F f) { return f.get(); }
                            static Object one(F f) { return %s; }
                            static Object two(F f) { return %s; }
                            static void run() {
                                @S s0 = new @S();
                                @S s1 = new @S();
                                F f0 = %s;
                                F f1 = %s;
                                at@2x(one(f0)); at@3x(one(f1));
                                at@3x(two(f1)); at@2x(two(f0));
                                at@0x(s0.f); at@1x(s1.f);
                            }
                        }
                    """.replace("@", n).formatted(made, made, use(n), use(n),
                    objects ? n + "A.of(s0, new " + "ABCD".charAt(first) + "()).mk()"
                            : "mk(s0, new " + "ABCD".charAt(first) + "())",
                    objects ? n + "B.of(s1, new " + "ABCD".charAt(second) + "()).mk()"
                            : "mk(s1, new " + "ABCD".charAt(second) + "())"));
        }

        private String use(String n) {
            return switch (pairRandom.nextInt(5)) {
                case 0 -> "f.get()";
                case 1 -> n + ".call(f)";
                case 2 -> "new " + n + "().go(f)";
                case 3 -> n + ".call(f::get)";
                default -> "((H) F::get).of(f)";
            };
        }

        private int pool() {
            return random.nextInt(POOLS);
        }

        private String text() {
            text.append("""
                        static int fuel = 400;
                        static class Stop extends Error {}
                        static class Ex extends RuntimeException {
                            Object o;
                            Ex(Object o) { this.o = o; }
                        }
                        static void burn() {
                            if (--fuel < 0) { throw new Stop(); }
                            if (fuel % 40 == 0) { throw new RuntimeException(); }
                        }
                    """).append(GAIN);
            for (int p = 0; p < PAIRS; ++p) {
                pair(p);
            }
            for (int i = 0; i < POOLS; ++i) {
                text.append("    static Object o").append(i).append("; static F p").append(i)
                        .append("; static M m").append(i).append(" = new M();\n");
            }
            for (int i = 0; i < METHODS; ++i) {
                text.append("    static Object s").append(i).append("(Object v, F w) {\n");
                body(5);
                text.append("    static F mk").append(i).append("(Object v, F w) { return () -> s")
                        .append(pool()).append("(v, w); }\n");
                text.append("    static Object z").append(i)
                        .append("() { return s").append(pool()).append("(o").append(pool())
                        .append(", p").append(pool()).append("); }\n");
            }
            text.append("    static class M {\n        Object a;\n")
                    .append("    F ret(F w) { return () -> w.get(); }\n");
            for (int i = 0; i < METHODS; ++i) {
                text.append("    F mk").append(i).append("(Object v, F w) { return () -> s")
                        .append(pool()).append("(v, w); }\n")
                        .append("    F cur").append(i).append("(Object v, F w) { ")
                        .append("return () -> { F in = () -> s").append(pool())
                        .append("(v, w); return in.get(); }; }\n")
                        .append("    Object c").append(i).append("(Object v, F w) {\n");
                body(3);
            }
            text.append("    }\n    public static void main(String[] args) {\n");
            text.append("        Cr.run();\n");
            for (int p = 0; p < PAIRS; ++p) {
                text.append("        Pr").append(p).append(".run();\n");
            }
            text.append("        try {\n");
            for (int i = 0; i < POOLS; ++i) {
                text.append("            o").append(i).append(" = new ")
                        .append("ABCD".charAt(random.nextInt(4))).append("(); p").append(i)
                        .append(" = ").append(i == 0 ? "Box::new" : "m" + i + ".mk" + i + "(o"
                                + (i - 1) + ", p" + (i - 1) + ")").append(";\n");
            }
            for (int i = 0; i < METHODS; ++i) {
                text.append("            s").append(i).append("(o").append(pool()).append(", p")
                        .append(pool()).append(");\n            m").append(pool()).append(".c")
                        .append(i).append("(o").append(pool()).append(", p").append(pool())
                        .append(");\n");
            }
            text.append("        } catch (Stop | RuntimeException e) { see(\"end\", null); }\n    }\n");
            // so that each seed records something
            text.append("    static void at0(Object o) { see(\"at0\", o); }\n")
                    .append("    static { at0(new Object()); }\n");
            return text.append(probes).toString();
        }

        /** The rest of a method with the parameters v and w. */
        private void body(int statements) {
            text.append("        burn();\n        Object x = v;\n");
            for (int i = 0; i < statements; ++i) {
                text.append("        try { ").append(statement()).append(" }\n")
                        .append("        catch (Ex e) { x = e.o; } ")
                        .append("catch (RuntimeException e) { burn(); }\n        ");
                probe("x");
            }
            text.append("        return x;\n    }\n");
        }

        private void probe(String value) {
            int n = names++;
            probes.append("    static void at").append(n).append("x(Object o) { see(\"at")
                    .append(n).append("x\", o); }\n");
            text.append("at").append(n).append("x(").append(value).append(");\n");
        }


        private String statement() {
            int n = names++;
            int i = pool();
            int j = random.nextInt(METHODS);
            return switch (random.nextInt(17)) {
                case 0 -> "x = new " + "ABCD".charAt(random.nextInt(4)) + "();";
                case 1 -> "o" + i + " = x;";
                case 2 -> "x = o" + i + ";";
                case 3 -> "x = p" + i + ".get();";
                case 4 -> "x = w.get();";
                case 5 -> "p" + i + " = m" + pool() + ".mk" + j + "(x, p" + pool() + ");";
                case 6 -> "p" + i + " = mk" + j + "(x, w);";
                case 7 -> "m" + i + ".a = x;";
                case 8 -> "x = m" + i + ".a;";
                case 9 -> "Object t" + n + " = p" + i + ".get(); if (t" + n + " instanceof Box) "
                        + "{ Box b" + n + " = (Box) t" + n + "; b" + n + ".f = v; x = b" + n
                        + ".f; }";
                case 10 -> "H h" + n + " = F::get; x = h" + n + ".of(p" + i + ");";
                case 11 -> "F r" + n + " = p" + i + "::get; p" + pool() + " = r" + n + ";";
                case 12 -> "p" + i + " = Box::new;";
                case 15 -> "p" + i + " = m" + pool() + ".ret(p" + pool() + ");";
                case 13 -> "p" + i + " = m" + pool() + ".cur" + j + "(x, p" + pool() + ");";
                case 14 -> "if (fuel % 3 == 0) { throw new Ex(x); }";
                default -> "F q" + n + " = () -> z" + j + "(); x = q" + n + ".get();";
            };
        }
    }
}
