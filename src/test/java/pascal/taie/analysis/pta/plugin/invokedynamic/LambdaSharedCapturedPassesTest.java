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
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.InvokeDynamic;

import javax.tools.ToolProvider;
import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code lambda-shared-captured-passes} of {@link LambdaAnalysis}
 * keeps the solved result: the points-to sets, pointer flow edges, reachable
 * methods and call edges, each under its context. Where the key is less than
 * (invokedynamic, context), the fixtures lose facts and the verify mode
 * reports it.
 */
class LambdaSharedCapturedPassesTest {

    private static final String VERIFY = "spd.lambda.verify";

    private static final int SEEDS = 4;

    /**
     * Two invokedynamics with one target (javac merges their equal bodies
     * when it writes no debug information) that capture different variables
     * in one context, static and with a captured receiver; and one
     * invokedynamic under two contexts whose callee is one method in one
     * context. All are called directly and through method references, plain
     * and nested, with the arguments of two sites.
     */
    static final String APART = """
            import java.util.function.*;
            public class Apart {
                static Object r;
                static Function wrap(Function f) { return f::apply; }
                static Object site(Function f, Object x) { return f.apply(x); }
                static Object site2(Function f, Object x) { return f.apply(x); }
                static Object pick(Object v, Object x) { return v; }
                static void all(Function f) {
                    r = site(f, new X());
                    r = site(wrap(f), new X());
                    r = site2(wrap(f), new Y());
                    r = site2(wrap(wrap(f)), new Y());
                }
                public static void main(String[] args) {
                    M m = new M();
                    M n = Maker.make();
                    m.both(new A(), new B());
                    n.both(new C(), new D());
                    m.bothThis(new A(), new B());
                    n.bothThis(new C(), new D());
                    all(m.one(new A()));
                    all(n.one(new B()));
                    all(m.one(src()));
                    sink(r);
                }
                static Object src() { return new A(); }
                static void sink(Object o) {}
            }
            class M {
                void both(Object a, Object b) {
                    Function f = y -> Apart.pick(a, y);
                    Function g = y -> Apart.pick(b, y);
                    Apart.all(f);
                    Apart.all(g);
                }
                void bothThis(Object a, Object b) {
                    Function f = y -> keep(a, y);
                    Function g = y -> keep(b, y);
                    Apart.all(f);
                    Apart.all(g);
                }
                Object keep(Object v, Object x) { return v; }
                Function one(Object v) { return y -> Apart.pick(v, y); }
            }
            class N extends M {
                Object keep(Object v, Object x) { return x; }
            }
            class Maker { static M make() { return new N(); } }
            class A {} class B {} class C {} class D {} class X {} class Y {}
            """;

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        System.clearProperty(VERIFY);
        Probe.fault = null;
        Probe.run = null;
        World.reset();
    }

    /**
     * @param passes       the passes of captured variables made
     * @param keysOfSource the keys of the table per source
     * @param keysOfIndy   the keys (invokedynamic, context) of the other
     */
    private record Run(List<String> facts, long passes, int keysOfSource, int keysOfIndy) {
    }

    private static Run solve(String classPath, String main, String options, boolean on) {
        Probe.run = null;
        Main.main("-cp", classPath, "-m", main, "-a", "pta=implicit-entries:false;only-app:true;"
                + "handle-invokedynamic:true;census:true;" + options
                + "lambda-shared-captured-passes:" + on + ";"
                + "plugins:[" + Probe.class.getName() + "];");
        Run run = Probe.run;
        Probe.run = null;
        if (run == null) {
            throw new AssertionError("the probe took no run");
        }
        return run;
    }

    private Run solve(String main, String options, boolean on) {
        return solve(dir.toString(), main, options, on);
    }

    private void compile(String name, String source) throws IOException {
        Path file = dir.resolve(name + ".java");
        Files.writeString(file, source);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "-g:none", "--release", "8",
                // the classes of before, never their sources
                "-cp", dir.toString(), "-sourcepath", dir.resolve("none").toString(),
                "-d", dir.toString(), file.toString()));
    }

    private static String shared(String cs) {
        return "cs:" + cs + ";lambda-shared-edges:true;";
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type", "2-obj"})
    void everyProgramKeepsItsFacts(String cs) throws IOException {
        long passes = 0;
        long sharedPasses = 0;
        for (int seed = 0; seed < 2 * SEEDS; ++seed) {
            String main = "Random" + seed;
            compile(main, RandomLambdaProgram.source(main, seed));
            Run off = solve(main, shared(cs), false);
            assertTrue(off.passes() > 0, main + " " + cs + ": no pass");
            for (String extra : List.of("", "lambda-deterministic-order:true;",
                    "lambda-skip-repeated-call:true;share-points-to-sets:true;"
                            + "lambda-shared-receiver-groups:true;")) {
                Run on = solve(main, shared(cs) + extra, true);
                assertEquals(off.facts(), on.facts(), main + " " + cs + " " + extra);
                assertTrue(on.passes() <= off.passes(), main + " " + cs + " " + extra);
                if (extra.isEmpty()) {
                    passes += off.passes();
                    sharedPasses += on.passes();
                }
            }
        }
        System.out.println("[captured-passes] " + cs + " " + passes + " -> " + sharedPasses);
        assertTrue(sharedPasses > 0, "no pass");
        assertTrue(sharedPasses < passes, "no pass of two sources: " + passes);
    }

    /**
     * Without lambda-shared-edges nothing is passed at the offer, and the
     * option is refused.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type"})
    void withoutSharedEdgesTheOptionIsRefused(String cs) throws IOException {
        compile("Apart", APART);
        Run off = solve("Apart", "cs:" + cs + ";", false);
        assertEquals(0, off.passes() + off.keysOfIndy() + off.keysOfSource());
        Throwable thrown = assertThrows(Throwable.class,
                () -> solve("Apart", "cs:" + cs + ";", true));
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            String message = t.getMessage();
            if (message != null && message.contains("lambda-shared-captured-passes")
                    && message.contains("needs the option lambda-shared-edges")) {
                return;
            }
        }
        throw new AssertionError("another failure", thrown);
    }

    @ParameterizedTest
    @ValueSource(strings = {"Args", "ImpreciseLambdas", "LambdaAddedInterfaces",
            "LambdaConstructor", "LambdaContexts", "LambdaDefaultMethod", "LambdaFieldBase",
            "LambdaInstanceMethod", "LambdaManyInvocations", "LambdaMix", "LambdaReceiver",
            "LambdaReceiverTypes", "LambdaSelfReceiver", "LambdaSharedEdges",
            "LambdaSharedReceiver", "LambdaSharedTargets", "LambdaStaticMethod",
            "NativeModelWithLambda", "Streams"})
    void everyFixtureKeepsItsFacts(String main) {
        for (String cs : List.of("ci", "1-obj", "1-call", "1-type")) {
            Run off = solve("src/test/resources/pta/lambda", main, shared(cs), false);
            Run on = solve("src/test/resources/pta/lambda", main, shared(cs), true);
            assertEquals(off.facts(), on.facts(), main + " " + cs);
        }
    }

    /**
     * The sources that must be told apart keep their flows, and those that
     * differ in the arguments only pass once for all of them.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type", "2-obj"})
    void apartKeepsItsFacts(String cs) throws IOException {
        compile("Apart", APART);
        Run off = solve("Apart", shared(cs), false);
        Run on = solve("Apart", shared(cs), true);
        assertEquals(off.facts(), on.facts());
        if (!cs.equals("1-call")) {
            // under a call-site context the callees of two sites differ
            assertTrue(on.passes() < off.passes(), off.passes() + " -> " + on.passes());
        }
    }

    @Test
    void theTableIsKeyedByIndyAndContext() throws IOException {
        compile("Apart", APART);
        for (String cs : List.of("ci", "1-obj")) {
            Run off = solve("Apart", shared(cs), false);
            assertEquals(0, off.keysOfIndy(), cs);
            Run on = solve("Apart", shared(cs), true);
            assertEquals(0, on.keysOfSource(), cs);
            // the five lambdas, under 1-obj in the contexts of two objects
            assertEquals(cs.equals("ci") ? 5 : 10, on.keysOfIndy(), cs);
            assertTrue(on.keysOfIndy() < off.keysOfSource(), cs);
        }
    }

    /**
     * A key without the invokedynamic loses the flows of a lambda that
     * captured another variable.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj"})
    void capturedVariablesAreToldApart(String cs) throws IOException {
        assertLosesFacts(cs, Fault.NO_INDY);
    }

    /**
     * A key without the context loses the flows of a lambda object that
     * captured the variable under another context.
     */
    @ParameterizedTest
    @ValueSource(strings = {"1-obj", "1-type"})
    void contextsAreToldApart(String cs) throws IOException {
        assertLosesFacts(cs, Fault.NO_CONTEXT);
    }

    private void assertLosesFacts(String cs, Fault fault) throws IOException {
        compile("Apart", APART);
        Run off = solve("Apart", shared(cs), false);
        Probe.fault = fault;
        Run faulty = solve("Apart", shared(cs), true);
        assertNotEquals(off.facts(), faulty.facts());
        assertTrue(faulty.keysOfIndy() > 0, "the table was not replaced");
    }

    @ParameterizedTest
    @CsvSource({"ci, NO_INDY", "1-obj, NO_INDY", "1-obj, NO_CONTEXT", "1-type, NO_CONTEXT"})
    void theVerifyModeFailsAKeyThatIsTooSmall(String cs, Fault fault) throws IOException {
        compile("Apart", APART);
        System.setProperty(VERIFY, "true");
        Probe.fault = fault;
        Throwable thrown = assertThrows(Throwable.class,
                () -> solve("Apart", shared(cs), true));
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            String message = t.getMessage();
            if (message != null && message.contains("lambda verify: captured variable")
                    && message.contains("is not passed to")) {
                return;
            }
        }
        throw new AssertionError("another failure", thrown);
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type", "2-obj"})
    void theVerifyModeAcceptsThePrograms(String cs) throws IOException {
        compile("Apart", APART);
        long checks = 0;
        for (int seed = 0; seed < SEEDS; ++seed) {
            String main = "Random" + seed;
            compile(main, RandomLambdaProgram.source(main, seed));
            checks += verifiedPasses(main, cs);
        }
        long apart = verifiedPasses("Apart", cs);
        if (!cs.equals("1-call")) {
            assertTrue(apart > 0, "no skipped pass checked in Apart");
        }
        assertTrue(checks > 0, "no skipped pass checked");
    }

    private long verifiedPasses(String main, String cs) {
        System.clearProperty(VERIFY);
        Run off = solve(main, shared(cs), false);
        System.setProperty(VERIFY, "true");
        PrintStream out = System.out;
        ByteArrayOutputStream captured = new ByteArrayOutputStream();
        System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
        Run on;
        try {
            on = solve(main, shared(cs), true);
        } finally {
            System.setOut(out);
        }
        assertEquals(off.facts(), on.facts(), main + " " + cs);
        Matcher m = Pattern.compile("lambda verify finish OK .*sharedPassChecks=(\\d+)")
                .matcher(captured.toString(StandardCharsets.UTF_8));
        assertTrue(m.find(), "no finish line");
        long checks = Long.parseLong(m.group(1));
        // a pass per source and callee is either made or checked
        assertTrue(checks <= off.passes(), checks + " of " + off.passes());
        assertTrue(on.passes() + checks >= off.passes(),
                on.passes() + " + " + checks + " of " + off.passes());
        return checks;
    }

    /**
     * A capturing lambda offered to one callee from two sites, one of which
     * passes an argument too many, so that no edge is made: the other one
     * passes the captured variable. The lambda object is of an interface with
     * two methods of one name, which javac does not make: the interface gets
     * the second one after the lambda is compiled. The calls of the later
     * site come later through a chain of calls; in both orders.
     */
    @ParameterizedTest
    @CsvSource({"ci, true", "ci, false", "1-obj, true", "1-obj, false"})
    void anOfferThatDoesNotFitPassesNothing(String cs, boolean misfitFirst) throws IOException {
        compile("Both", "public interface Both { Object go(Object x); }");
        compile("Make", "public class Make {\n"
                + "static Both make(Object v) { return x -> v; } }\nclass Held {}\n");
        compile("Both", "public interface Both { Object go(Object x);"
                + " Object go(Object x, Object y); }");
        String late = "late(late(late(late(f))))";
        compile("Misfit", "public class Misfit {\nstatic Object r;\n"
                + "static Both late(Both b) { return b; }\n"
                + "static void misfit(Both b) { r = b.go(new Object(), new Object()); }\n"
                + "static void fit(Both b) { r = b.go(new Object()); }\n"
                + "public static void main(String[] args) { Both f = Make.make(new Held());\n"
                + "misfit(" + (misfitFirst ? "f" : late) + ");\n"
                + "fit(" + (misfitFirst ? late : "f") + "); } }\n");
        Run off = solve("Misfit", shared(cs), false);
        Run on = solve("Misfit", shared(cs), true);
        assertEquals(off.facts(), on.facts());
        for (Run run : List.of(off, on)) {
            assertEquals(1, run.passes(), "the fitting site passes once");
            assertTrue(run.facts().stream().anyMatch(line -> line.contains("lambda$make$0")
                            && line.contains(" = ") && line.substring(line.indexOf(" = "))
                            .split(" -> ")[0].contains("new Held")),
                    "the lambda body does not get the captured object");
            assertTrue(run.facts().stream().noneMatch(line -> line.startsWith("edge ")
                            && line.contains("misfit") && line.contains("lambda$make$0")),
                    "an edge of the site that does not fit");
        }
    }

    /**
     * The interactive taint mode removes taint objects and edges and solves
     * again with the passes recorded before.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj"})
    void theInteractiveTaintModeKeepsItsFacts(String cs) throws IOException {
        compile("Apart", APART);
        InputStream in = System.in;
        List<Run> runs = new ArrayList<>();
        try {
            for (boolean on : new boolean[]{false, true}) {
                System.setIn(new ByteArrayInputStream(
                        "r\ne\n".getBytes(StandardCharsets.UTF_8)));
                runs.add(solve("Apart", shared(cs) + "taint-interactive-mode:true;"
                        + "taint-config:src/test/resources/pta/lambda/"
                        + "captured-passes-taint.yml;", on));
                assertEquals(-1, System.in.read(), "the second solve did not run");
            }
        } finally {
            System.setIn(in);
        }
        assertEquals(runs.get(0).facts(), runs.get(1).facts());
        assertTrue(runs.get(1).passes() < runs.get(0).passes());
        assertTrue(runs.get(1).facts().stream().anyMatch(
                line -> line.contains("pick(") && line.contains("TaintObj")),
                "no taint object in the callee of the lambda");
    }

    @Test
    void theReleaseDropsBothTables() throws IOException {
        compile("Apart", APART);
        for (boolean on : new boolean[]{false, true}) {
            Run kept = solve("Apart", shared("1-obj"), on);
            assertTrue(kept.keysOfSource() + kept.keysOfIndy() > 0);
            Run released = solve("Apart", shared("1-obj") + "release-solver-state:true;", on);
            assertEquals(0, released.keysOfSource() + released.keysOfIndy(), "option " + on);
            assertEquals(kept.passes(), released.passes(), "option " + on);
        }
    }

    private enum Fault {
        /**
         * The table does not tell the invokedynamics apart.
         */
        NO_INDY,
        /**
         * The table does not tell the contexts apart.
         */
        NO_CONTEXT
    }

    /**
     * A map that has one key for all.
     */
    private static final class OneKey<K, V> extends HashMap<K, V> {

        private static final long serialVersionUID = 1L;

        @Override
        public V computeIfAbsent(K key, Function<? super K, ? extends V> function) {
            return super.computeIfAbsent(null, k -> function.apply(key));
        }

        @Override
        public V replace(K key, V value) {
            return super.replace(null, value);
        }
    }

    /**
     * A map whose values are maps of one key each.
     */
    private static final class OneKeyInside
            extends HashMap<InvokeDynamic, Map<Context, Object>> {

        private static final long serialVersionUID = 1L;

        @Override
        public Map<Context, Object> computeIfAbsent(InvokeDynamic key,
                Function<? super InvokeDynamic, ? extends Map<Context, Object>> function) {
            return super.computeIfAbsent(key, k -> new OneKey<>());
        }
    }

    /**
     * Injects {@link #fault} and takes the facts of the solve.
     */
    public static class Probe implements Plugin {

        private static @Nullable Fault fault;

        private static @Nullable Run run;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            Fault f = fault;
            if (f != null) {
                try {
                    field(LambdaAnalysis.class, "capturedArgsPassedByIndy").set(lambdaAnalysis(),
                            switch (f) {
                                case NO_INDY -> new OneKey<InvokeDynamic, Map<Context, Object>>();
                                case NO_CONTEXT -> new OneKeyInside();
                            });
                } catch (ReflectiveOperationException e) {
                    throw new AssertionError(e);
                }
            }
        }

        @Override
        public void onFinish() {
            List<String> facts = facts();
            LambdaAnalysis lambda = lambdaAnalysis();
            Map<?, ?> bySource = (Map<?, ?>) get(lambda, "capturedArgsPassed");
            Map<?, ?> byIndy = (Map<?, ?>) get(lambda, "capturedArgsPassedByIndy");
            run = new Run(facts, ((LambdaCounters) get(lambda, "counters")).capturedArgsPasses(),
                    bySource.size(),
                    byIndy.values().stream().mapToInt(m -> ((Map<?, ?>) m).size()).sum());
        }

        private List<String> facts() {
            List<String> lines = new ArrayList<>();
            solver.getCSManager().pointers().map(Probe::pointer).forEach(lines::add);
            solver.getCallGraph().reachableMethods().forEach(method -> {
                lines.add("method " + method);
                for (Edge<CSCallSite, CSMethod> edge : method.getEdges()) {
                    lines.add("edge " + edge.getKind() + ' ' + edge
                            + (edge instanceof LambdaCallEdge lambda
                            ? " " + lambda.getSource().capturedCount() + " "
                            + lambda.getSource().getSamArgs() : ""));
                }
            });
            lines.sort(null);
            return List.copyOf(lines);
        }

        private static String pointer(Pointer p) {
            return p + " = " + sorted(p.objects().map(Object::toString).toList())
                    + " -> " + sorted(p.getOutEdges().stream()
                    .map(e -> e.kind() + " " + e.target() + " "
                            + sorted(e.getTransfers().stream()
                            .map(t -> t.getClass().getSimpleName()).toList()))
                    .toList());
        }

        private static String sorted(Collection<String> lines) {
            return lines.stream().sorted().collect(Collectors.joining(", ", "[", "]"));
        }

        private LambdaAnalysis lambdaAnalysis() {
            for (Object plugin : (List<?>) get(get(solver, "plugin"), "allPlugins")) {
                if (plugin instanceof LambdaAnalysis lambda) {
                    return lambda;
                }
            }
            throw new AssertionError("no LambdaAnalysis");
        }

        private static Object get(Object owner, String name) {
            try {
                return field(owner.getClass(), name).get(owner);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(name, e);
            }
        }

        private static Field field(Class<?> owner, String name) throws NoSuchFieldException {
            for (Class<?> c = owner; c != null; c = c.getSuperclass()) {
                for (Field f : c.getDeclaredFields()) {
                    if (f.getName().equals(name)) {
                        f.setAccessible(true);
                        return f;
                    }
                }
            }
            throw new NoSuchFieldException(name);
        }
    }
}
