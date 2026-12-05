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

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.CompositePlugin;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code lambda-creation-contexts} together with
 * {@code lambda-own-args-direct} and {@code lambda-shared-captured-passes},
 * under the options of the client run and both verify modes. The last two
 * options change no fact, whether the first one is on or off; the first one
 * removes facts only, and none that an execution of the program has.
 */
class LambdaCreationJoinTest {

    private static final String LAMBDA_VERIFY = "spd.lambda.verify";

    private static final String CREATION_VERIFY = "spd.lambda.creation.verify";

    private static final String BASE = "implicit-entries:false;only-app:true;"
            + "handle-invokedynamic:false;reflection-inference:string-constant;"
            + "reflection-members:true;reflection-members-unify:true;";

    /**
     * The options of the client run that the fixtures can have, without those
     * that the combinations set; the window of the cold deltas is small, so
     * that they are packed.
     */
    private static final String CLIENT = "collect-throw-results:false;log-statistics:false;"
            + "release-solver-state:true;release-pointer-flow-graph:true;"
            + "share-points-to-sets:true;call-hubs:true;lambda-shared-edges:true;"
            + "lambda-skip-repeated-call:true;lambda-shared-receiver-groups:true;"
            + "lambda-deterministic-order:true;pack-cold-deltas:4;";

    /** The calls that the S1 verify mode looks up again. */
    private static final String VERIFY_CASES = """
                static void atStatic(Object o) { see("atStatic", o); }
                static void atNew(Object o) { see("atNew", o); }
                static Object a() { return new A(); }
                public static void main(String[] args) {
                    F f = Single::a;
                    F r = f::get;
                    atStatic(r.get());
                    F n = Box::new;
                    F m = n::get;
                    F g = () -> m.get();
                    atNew(g.get());
                }
            """;

    /**
     * Each kind of creation, called by a site itself, through one and through
     * two method references, with and without the site's own arguments; the
     * captured constructor references demote before or after the calls.
     */
    private static final String JOIN = """
                static class Hold {
                    Object v;
                    Hold(Object v) { this.v = v; }
                    F mk() { Object w = v; return () -> pick(w); }
                }
                static class P0 { static Hold of(Object v) { return new Hold(v); } }
                static class P1 { static Hold of(Object v) { return new Hold(v); } }
                static Object pick(Object w) { return w; }
                static F ref(F t) { return () -> t.get(); }
                static F ref2(F t) { return () -> t.get(); }
                static F ref3(F t) { F u = t::get; return () -> u.get(); }
                static Object a() { return new C(); }
                static class Caller {
                    Object self(F f) { return f.get(); }
                    Object own(F f) { F o = f::get; return o.get(); }
                    Object next(F f) { F o = f::get; F n = o::get; return n.get(); }
                    Object of(F f) { H h = F::get; return h.of(f); }
                    Object ofOwn(F f) { F o = f::get; H h = F::get; return h.of(o); }
                    Object any(boolean b, F f) { F o = f::get; F r = b ? f : o; return r.get(); }
                }
            %s
                static void at(Caller c, F f) {
                    atSelf(c.self(f)); atOwn(c.own(f)); atNext(c.next(f));
                    atOf(c.of(f)); atOfOwn(c.ofOwn(f));
                    atAny(c.any(true, f)); atAny(c.any(false, f));
                }
                public static void main(String[] args) {
                    Caller c = new Caller();
                    Caller d = new Caller();
                    at(c, P0.of(new A()).mk());
                    at(c, P1.of(new B()).mk());
                    at(c, Join::a);
                    F early = ref(demote(Box::new));
                    at(c, early);
                    at(d, late(early));
                    at(d, ref2(Box::new));
                    at(d, ref3(Box::new));
                    at(d, ref(Join::a));
                }
            """;

    private static final List<String> JOIN_PROBES = List.of("atSelf", "atOwn", "atNext", "atOf",
            "atOfOwn", "atAny");

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        System.clearProperty(LAMBDA_VERIFY);
        System.clearProperty(CREATION_VERIFY);
        World.reset();
    }

    /**
     * @param plain     the facts without contexts
     * @param full      the facts with contexts
     * @param seen      the classes that reach the methods named at...
     * @param creations the number of methods under creation contexts
     * @param demotions the number of demoted bodies
     */
    private record Run(Set<String> plain, Set<String> full, Set<String> seen, long creations,
                       long demotions) {
    }

    private static Run solve(String path, String main, String options) {
        Probe.contexts = null;
        String probe = options.contains("plugins:") ? ""
                : "plugins:[" + Probe.class.getName() + "];";
        Main.main("-cp", path, "-m", main, "-a", "pta=" + BASE + options + probe);
        long demotions = Probe.contexts == null ? 0 : Probe.contexts.demotedBodies();
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<String> plain = new TreeSet<>();
        Set<String> full = new TreeSet<>();
        pta.getCSCallGraph().edges().forEach(e -> {
            full.add("edge " + e.getKind() + " " + e.getCallSite() + " -> " + e.getCallee());
            plain.add("edge " + e.getKind() + " " + e.getCallSite().getCallSite() + " in "
                    + e.getCallSite().getContainer().getMethod() + " -> "
                    + e.getCallee().getMethod());
        });
        pta.getCSCallGraph().reachableMethods().forEach(m -> {
            full.add("method " + m);
            plain.add("method " + m.getMethod());
        });
        pta.getCSVars().forEach(v -> add(plain, full,
                v.getVar().getMethod() + "/" + v.getVar().getName(), v));
        pta.getInstanceFields().forEach(f -> add(plain, full,
                f.getBase().getObject() + "." + f.getField(), f));
        pta.getArrayIndexes().forEach(a -> add(plain, full, a.getArray().getObject() + "[*]", a));
        pta.getStaticFields().forEach(f -> add(plain, full, f.getField().toString(), f));
        Set<String> seen = new TreeSet<>();
        for (Var var : pta.getVars()) {
            JMethod method = var.getMethod();
            if (method.getName().startsWith("at") && method.getParamCount() == 1
                    && method.getDeclaringClass().getName().equals(main)
                    && method.getIR().getParam(0).equals(var)) {
                pta.getPointsToSet(var).forEach(o -> seen.add(method.getName() + " " + o.getType()));
            }
        }
        long creations = pta.getCSCallGraph().reachableMethods()
                .filter(m -> LambdaCreation.isContext(m.getContext())).count();
        return new Run(plain, full, seen, creations, demotions);
    }

    private static void add(Set<String> plain, Set<String> full, String name, Pointer pointer) {
        pointer.objects().forEach(o -> {
            plain.add(name + " | " + o.getObject());
            full.add(pointer + " | " + o);
        });
    }

    private static String options(String cs, String variant, boolean creation, boolean ownArgs,
                                  boolean passes) {
        return "cs:" + cs + ";" + variant + "lambda-creation-contexts:" + creation
                + ";lambda-own-args-direct:" + ownArgs
                + ";lambda-shared-captured-passes:" + passes + ";";
    }

    private void compile(String name, String imports, String body) throws IOException {
        compileSource(name, imports + "public class " + name + " {\n"
                + LambdaCreationContextsTest.HEAD + body + "}\n");
    }

    private void compileSource(String name, String source) throws IOException {
        Path at = path(name);
        Files.createDirectories(at);
        Path file = at.resolve(name + ".java");
        Files.writeString(file, source);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "-g:source,lines", "--release", "8",
                "-d", at.toString(), file.toString()), name);
    }

    private Path path(String name) {
        return dir.resolve(name);
    }

    private static String join(int demote, int late) {
        return JOIN.formatted(LambdaCreationContextsTest.probes(JOIN_PROBES)
                + LambdaCreationContextsTest.hops("demote", demote)
                + LambdaCreationContextsTest.hops("late", late));
    }

    /** The program of the joined test of the two other options. */
    private static String joined() throws ReflectiveOperationException {
        Field field = LambdaJoinedOptionsTest.class.getDeclaredField("JOINED");
        field.setAccessible(true);
        return (String) field.get(null);
    }

    /** The name of each program with its execution, or null if it records nothing. */
    private Map<String, @Nullable Set<String>> programs() throws Exception {
        Map<String, @Nullable Set<String>> programs = new LinkedHashMap<>();
        compile("Two", "", LambdaCreationContextsTest.TWO);
        compile("Gain", "", LambdaCreationContextsTest.GAIN
                + "    public static void main(String[] args) { Cr.run(); }\n");
        compile("Ctor", "", LambdaCreationContextsTest.ctor());
        compile("Late", "", LambdaCreationContextsTest.LATE);
        compile("Chain", "", LambdaCreationContextsTest.CHAIN);
        compile("Members", "", LambdaCreationContextsTest.LAZY);
        compile("Ways", "", LambdaCreationContextsTest.WAYS.formatted(
                LambdaCreationContextsTest.probes(LambdaCreationContextsTest.WAY_PROBES)));
        compile("Nest", "", LambdaCreationContextsTest.NEST);
        compile("Forms", "", LambdaCreationContextsTest.FORMS.formatted(
                LambdaCreationContextsTest.hops("demote", 30)
                        + LambdaCreationContextsTest.hops("late", 1)
                        + LambdaCreationContextsTest.hops("direct", 1)
                        + LambdaCreationContextsTest.hops("chain", 30)));
        compile("Priv", "import java.security.*;\n", LambdaCreationContextsTest.PRIV.formatted(
                LambdaCreationContextsTest.hops("demote", 1)
                        + LambdaCreationContextsTest.hops("late", 30)));
        compile("Single", "", VERIFY_CASES);
        for (String name : List.of("Two", "Gain", "Ctor", "Late", "Chain", "Members", "Ways",
                "Nest", "Forms", "Priv", "Single")) {
            programs.put(name, execute(name));
        }
        compileSource("Joined", joined());
        programs.put("Joined", null);
        return programs;
    }

    private Set<String> execute(String name) throws Exception {
        URL[] urls = {path(name).toUri().toURL()};
        try (URLClassLoader loader = new URLClassLoader(urls, null)) {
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

    private static Set<String> minus(Set<String> a, Set<String> b) {
        Set<String> result = new TreeSet<>(a);
        result.removeAll(b);
        return result;
    }

    /** What the combinations of the options did, for the assertions of a test. */
    private static final class Totals {

        private long creations;

        private long demoted;

        private long removed;

        private long receiverCallChecks;

        private long ownArgsChecks;

        private long sharedPassChecks;

        private long solves;
    }

    /** All combinations of the three options and the verify modes. */
    private void assertCombinations(String main, @Nullable Set<String> real, String cs,
                                    String variant, Totals totals) {
        Run[] first = new Run[2];
        for (int i = 0; i < 16; ++i) {
            boolean creation = (i & 1) != 0;
            boolean verify = (i & 8) != 0;
            String options = options(cs, variant, creation, (i & 2) != 0, (i & 4) != 0);
            String label = main + " " + options + " verify " + verify;
            Run run = verify ? verified(main, options, label, totals)
                    : solve(path(main).toString(), main, options);
            ++totals.solves;
            int side = creation ? 1 : 0;
            if (first[side] == null) {
                first[side] = run;
            }
            assertEquals(Set.of(), minus(run.full(), first[side].full()), "added, " + label);
            assertEquals(Set.of(), minus(first[side].full(), run.full()), "lost, " + label);
            assertEquals(first[side].seen(), run.seen(), label);
            assertEquals(first[side].demotions(), run.demotions(), label);
            if (!creation || cs.equals("ci")) {
                assertEquals(0, run.creations(), label);
            }
        }
        Run off = first[0];
        Run on = first[1];
        String label = main + " " + cs + " " + variant;
        assertEquals(Set.of(), minus(on.plain(), off.plain()), "added facts, " + label);
        if (cs.equals("ci") || main.equals("Joined")) {
            // no lambda of Joined has a functional method without parameters
            assertEquals(off.full(), on.full(), label);
        }
        if (real != null) {
            Set<String> found = new TreeSet<>(real);
            found.retainAll(off.seen());
            assertFalse(found.isEmpty(), label);
            assertEquals(Set.of(), minus(found, on.seen()), "lost real effects, " + label);
        }
        totals.creations += on.creations();
        totals.demoted += on.demotions();
        totals.removed += minus(off.plain(), on.plain()).size();
    }

    private Run verified(String main, String options, String label, Totals totals) {
        PrintStream out = System.out;
        ByteArrayOutputStream captured = new ByteArrayOutputStream();
        System.setProperty(LAMBDA_VERIFY, "true");
        System.setProperty(CREATION_VERIFY, "true");
        System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
        Run run;
        try {
            run = solve(path(main).toString(), main, options);
        } finally {
            System.setOut(out);
            System.clearProperty(LAMBDA_VERIFY);
            System.clearProperty(CREATION_VERIFY);
        }
        String text = captured.toString(StandardCharsets.UTF_8);
        Matcher finish = Pattern.compile("lambda verify finish OK .*").matcher(text);
        assertTrue(finish.find(), "no finish line, " + label);
        if (options.contains("lambda-creation-contexts:true")) {
            totals.receiverCallChecks += count(finish.group(), "receiverCallChecks");
            totals.ownArgsChecks += count(finish.group(), "ownArgsChecks");
            totals.sharedPassChecks += count(finish.group(), "sharedPassChecks");
        }
        return run;
    }

    private static long count(String line, String name) {
        Matcher m = Pattern.compile(name + "=(\\d+)").matcher(line);
        assertTrue(m.find(), "no " + name + " in " + line);
        return Long.parseLong(m.group(1));
    }

    private static void print(String test, String cs, Totals t) {
        System.out.println("[zsb-join] " + test + " " + cs + " solves=" + t.solves
                + " creations=" + t.creations + " demoted=" + t.demoted + " removed=" + t.removed
                + " receiverCallChecks=" + t.receiverCallChecks + " ownArgsChecks="
                + t.ownArgsChecks + " sharedPassChecks=" + t.sharedPassChecks);
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call"})
    @Timeout(value = 1800, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theOptionsOfTheClientTogether(String cs) throws Exception {
        Totals totals = new Totals();
        for (Map.Entry<String, @Nullable Set<String>> program : programs().entrySet()) {
            assertCombinations(program.getKey(), program.getValue(), cs, CLIENT, totals);
        }
        print("programs", cs, totals);
        assertTrue(totals.receiverCallChecks > 0 && totals.ownArgsChecks > 0, cs);
        assertTrue(totals.sharedPassChecks > 0, cs);
        assertEquals(!cs.equals("ci"), totals.creations > 0, cs);
        assertEquals(!cs.equals("ci"), totals.removed > 0, cs);
        assertEquals(!cs.equals("ci"), totals.demoted > 0, cs);
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call"})
    @Timeout(value = 1800, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void earlyAndLateDemotionsTogether(String cs) throws Exception {
        for (int[] lengths : new int[][]{{1, 1}, {30, 1}, {1, 30}}) {
            compile("Join", "", join(lengths[0], lengths[1]));
            Set<String> real = execute("Join");
            assertEquals(Set.of("A", "B", "C", "Box"), classes(real, "atOwn"));
            Totals totals = new Totals();
            assertCombinations("Join", real, cs, CLIENT, totals);
            print("join " + lengths[0] + "," + lengths[1], cs, totals);
            assertTrue(totals.receiverCallChecks > 0 && totals.ownArgsChecks > 0, cs);
            assertEquals(!cs.equals("ci"), totals.creations > 0, cs);
            assertEquals(!cs.equals("ci"), totals.demoted > 0, cs);
        }
    }

    private static Set<String> classes(Set<String> seen, String at) {
        Set<String> classes = new TreeSet<>();
        for (String s : seen) {
            if (s.startsWith(at + " ")) {
                classes.add(s.substring(s.indexOf('$') + 1));
            }
        }
        return classes;
    }

    /**
     * The calls that the verify mode of the lambda calls looks up again, by
     * their creation context and without the refused object, each found.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, true", "1-obj, false", "1-call, true", "1-call, false"})
    void theVerifyModeFindsTheCalls(String cs, boolean ownArgs) throws Exception {
        compile("Single", "", VERIFY_CASES);
        Totals totals = new Totals();
        Run run = verified("Single", options(cs, CLIENT, true, ownArgs, true), cs, totals);
        assertTrue(run.seen().containsAll(Set.of("atStatic Single$A", "atNew Single$Box")));
        assertTrue(totals.receiverCallChecks > 0, cs);
        assertTrue(run.creations() > 0, cs);
    }

    /** The same check fails if what it looks up is taken away. */
    @ParameterizedTest
    @CsvSource({"Undemoted, true", "Undemoted, false", "Unknown, true", "Unknown, false"})
    void theVerifyModeFails(String plugin, boolean ownArgs) throws Exception {
        compile("Single", "", VERIFY_CASES);
        String options = options("1-obj", "", true, ownArgs, false)
                + "plugins:[" + getClass().getName() + "$" + plugin + "];";
        System.setProperty(LAMBDA_VERIFY, "true");
        Throwable thrown = assertThrows(Throwable.class,
                () -> solve(path("Single").toString(), "Single", options));
        List<String> messages = new ArrayList<>();
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            messages.add(String.valueOf(t.getMessage()));
        }
        assertTrue(messages.stream().anyMatch(m -> m.contains("lambda receiver call of")
                && m.contains("missing")), messages.toString());
        // without the mode nothing looks
        System.clearProperty(LAMBDA_VERIFY);
        solve(path("Single").toString(), "Single", options);
    }

    /** Keeps the creation contexts of the running analysis for their counters. */
    public static final class Probe implements Plugin {

        private static @Nullable LambdaCreationContexts contexts;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            for (Object plugin : (List<?>) Taker.field(CompositePlugin.class,
                    Taker.field(DefaultSolver.class, solver, "plugin"), "allPlugins")) {
                if (plugin instanceof LambdaAnalysis) {
                    contexts = (LambdaCreationContexts) Taker.field(
                            LambdaAnalysis.class, plugin, "creationContexts");
                }
            }
        }
    }

    /** Takes something away at each phase end, before the finish. */
    abstract static class Taker implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onPhaseFinish() {
            for (Object plugin : (List<?>) field(CompositePlugin.class,
                    field(DefaultSolver.class, solver, "plugin"), "allPlugins")) {
                if (plugin instanceof LambdaAnalysis) {
                    take(plugin);
                }
            }
        }

        abstract void take(Object lambdaAnalysis);

        static Object field(Class<?> owner, Object target, String name) {
            try {
                Field field = owner.getDeclaredField(name);
                field.setAccessible(true);
                return field.get(target);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }

        static void clear(Class<?> owner, Object target, String name) {
            try {
                Field field = owner.getDeclaredField(name);
                field.setAccessible(true);
                field.setBoolean(target, false);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }
    }

    /** Marks every body not demoted. */
    public static final class Undemoted extends Taker {

        @Override
        void take(Object lambdaAnalysis) {
            Object contexts = field(LambdaAnalysis.class, lambdaAnalysis, "creationContexts");
            ((Map<?, ?>) field(LambdaCreationContexts.class, contexts, "bodyOf")).values()
                    .forEach(b -> clear(LambdaCreationContexts.Body.class, b, "demoted"));
        }
    }

    /** Marks the body of every creation unknown. */
    public static final class Unknown extends Taker {

        @Override
        void take(Object lambdaAnalysis) {
            for (String sources : List.of("nonCapturingSources", "capturingSources")) {
                ((Map<?, ?>) field(LambdaAnalysis.class, lambdaAnalysis, sources)).values()
                        .forEach(s -> clear(LambdaSource.OfCreation.class, s, "bodyKnown"));
            }
        }
    }
}
