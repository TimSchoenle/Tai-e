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
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.TestCallSites;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;

import javax.tools.ToolProvider;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Function;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@code lambda-site-sources} of {@link LambdaAnalysis} keeps the
 * solved result: the points-to sets, the reachable methods and the stored
 * call edges, each under its context. The timeouts fail a cycle of method
 * references that does not end; they run the test in a separate thread, as
 * the solver does not check interrupts.
 */
class LambdaSiteSourcesTest {

    private static final String VERIFY = "spd.lambda.verify";

    private static final int SEEDS = 6;

    /**
     * The options that the option needs.
     */
    private static final String NEEDED =
            "lambda-own-args-direct:true;lambda-deterministic-order:true;";

    /**
     * Pseudo option: a seal at each page made.
     */
    private static final String SEAL = "seal-at-one;";

    /**
     * Pseudo option: no counters, as in production.
     */
    private static final String UNCOUNTED = "uncounted;";

    /**
     * The solver options of the production profile, without its releases.
     * Its context selector is not part of this project.
     */
    private static final String PRODUCTION = NEEDED
            + "lambda-heap-context:method;reflection-inference:string-constant;"
            + "reflection-members:true;reflection-members-unify:true;"
            + "collect-throw-results:false;share-points-to-sets:true;call-hubs:true;"
            + "lambda-shared-edges:true;lambda-skip-repeated-call:true;"
            + "lambda-shared-receiver-groups:true;pack-cold-deltas:65536;";

    private static final List<String> VARIANTS = List.of(NEEDED,
            PRODUCTION,
            NEEDED + SEAL,
            NEEDED + "lambda-shared-edges:true;",
            NEEDED + "share-points-to-sets:true;lambda-shared-receiver-groups:true;",
            NEEDED + SEAL + "lambda-skip-repeated-call:true;lambda-edge-prefilter:false;"
                    + "lambda-heap-context:captured;");

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        System.clearProperty(VERIFY);
        Probe.fault = Fault.NONE;
        Probe.seal = false;
        Probe.run = null;
        Probe.probeCalls = false;
        Probe.calls = List.of();
        World.reset();
    }

    /**
     * @param facts     the methods, edges and points-to sets
     * @param direct    the direct pairs of the invocations, over all variables
     * @param distinct  the distinct ones of them, per variable
     * @param instance  the pairs of instance targets in the site sources
     * @param single    the pairs of other targets in the site sources
     * @param calls     the pairs in the chained calls
     * @param sources   the chained sources
     * @param lists     whether every variable holds a list without an index
     * @param siteLine  the counters of the pages, empty without the option
     * @param repeated  the calls of known pairs of site and source, -1 without counters
     * @param skipped   the skipped ones of them, -1 without counters
     */
    private record Run(Set<String> facts, long direct, long distinct, long instance, long single,
                       int calls, int sources, boolean lists, String siteLine,
                       long repeated, long skipped) {

        long counter(String name) {
            Matcher m = Pattern.compile("site_sources_" + name + "=(\\d+)").matcher(siteLine);
            assertTrue(m.find(), name);
            return Long.parseLong(m.group(1));
        }

        boolean reaches(String name) {
            return facts.stream().anyMatch(
                    line -> line.startsWith("method ") && line.contains(" " + name + "("));
        }
    }

    private static Run solve(String classPath, String main, String options, boolean on) {
        Probe.run = null;
        Probe.seal = on && options.contains(SEAL);
        Main.main("-cp", classPath, "-m", main, "-a", "pta=implicit-entries:false;only-app:true;"
                + "handle-invokedynamic:true;census:" + !options.contains(UNCOUNTED) + ";"
                + options.replace(SEAL, "").replace(UNCOUNTED, "")
                + "lambda-site-sources:" + on + ";"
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
                "-cp", dir.toString(), "-d", dir.toString(), file.toString()));
    }

    private void compileCases() throws IOException {
        compile("Cases", LambdaOwnArgsDirectTest.CASES);
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call"})
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void everyCaseKeepsItsFacts(String cs) throws IOException {
        compileCases();
        for (String variant : VARIANTS) {
            String options = "cs:" + cs + ";" + variant;
            Run off = solve("Cases", options, false);
            Run on = solve("Cases", options, true);
            assertEquals(off.facts(), on.facts(), options);
            assertEquals(List.of(), LambdaOwnArgsDirectTest.BODIES.stream()
                    .filter(b -> !on.reaches(b)).toList(), options);
            assertFalse(off.lists(), options);
            assertEquals("", off.siteLine(), options);
            // every direct pair once, in its list and in the set
            assertTrue(on.lists(), options);
            assertEquals(on.direct(), on.distinct(), options);
            assertEquals(on.direct(), on.instance(), options);
            assertEquals(off.direct(), on.direct(), options);
            assertEquals(off.sources(), on.sources(), options);
            // the calls of static methods and constructors moved to the set
            assertEquals(off.calls(), on.calls() + on.single(), options);
            assertTrue(on.single() > 0, options);
            assertEquals(variant.contains(SEAL), on.counter("seals") > 0, options);
            assertEquals(on.instance() + on.single(), on.counter("pairs"), options);
            assertEquals(off.repeated(), on.repeated(), options);
            assertEquals(off.skipped(), on.skipped(), options);
        }
    }

    /**
     * {@code r = r::run}, along one and two method references.
     */
    @ParameterizedTest
    @CsvSource({"ci, ''", "1-obj, ''", "1-call, ''",
            "ci, lambda-shared-edges:true;", "ci, lambda-skip-repeated-call:true;"})
    @Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void aCycleOfMethodReferencesEnds(String cs, String extra) throws IOException {
        compile("Cycle", """
                public class Cycle {
                    static Runnable r; static Runnable a; static Runnable b;
                    public static void main(String[] args) {
                        r = r::run;
                        r.run();
                        a = b::run;
                        b = a::run;
                        a.run();
                        r = () -> body();
                        b = () -> body2();
                    }
                    static void body() {}
                    static void body2() {}
                }
                """);
        String options = "cs:" + cs + ";" + extra + NEEDED;
        Run off = solve("Cycle", options, false);
        Run on = solve("Cycle", options, true);
        assertEquals(off.facts(), on.facts(), options);
        assertTrue(on.reaches("body") && on.reaches("body2"), options);
    }

    /**
     * The drain makes the pair of a non-capturing source, the site's own call
     * meets it later: one repeated call, skipped with the option for it.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call"})
    void aRepeatedCallIsCountedAsBefore(String cs) throws IOException {
        compile("Repeat", """
                public class Repeat {
                    public static void main(String[] args) {
                        U a = Hold::body;
                        U b = a::u;
                        U r = args.length > 0 ? b : late(late(late(late(a))));
                        r.u(new Hold());
                    }
                    static U late(U u) { return u; }
                }
                interface U { Object u(Hold h); }
                class Hold { Object body() { return this; } }
                """);
        for (String skip : List.of("false", "true")) {
            String options = "cs:" + cs + ";" + NEEDED + "lambda-skip-repeated-call:" + skip + ";";
            Run off = solve("Repeat", options, false);
            Run on = solve("Repeat", options, true);
            assertEquals(off.facts(), on.facts(), options);
            assertEquals(1, off.repeated(), options);
            assertEquals(1, on.repeated(), options);
            assertEquals(skip.equals("true") ? 1 : 0, off.skipped(), options);
            assertEquals(off.skipped(), on.skipped(), options);
        }
    }

    /**
     * The runs of production: without counters.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call"})
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theUncountedRunsKeepTheirFacts(String cs) throws IOException {
        compileCases();
        for (String variant : VARIANTS) {
            String options = "cs:" + cs + ";" + variant;
            Run counted = solve("Cases", options, true);
            Run off = solve("Cases", options + UNCOUNTED, false);
            Run on = solve("Cases", options + UNCOUNTED, true);
            assertEquals(-1, on.repeated(), options);
            assertEquals(off.facts(), on.facts(), options);
            assertEquals(counted.facts(), on.facts(), options);
            assertEquals(counted.instance(), on.instance(), options);
            assertEquals(counted.single(), on.single(), options);
            // the set that the probe puts in for the seals counts
            assertEquals(variant.contains(SEAL) ? on.instance() + on.single() : 0,
                    on.counter("pairs"), options);
        }
        String released = "cs:" + cs + ";" + PRODUCTION + UNCOUNTED
                + "release-solver-state:true;release-pointer-flow-graph:true;";
        assertEquals(solve("Cases", released, false).facts(),
                solve("Cases", released, true).facts(), released);
    }

    /**
     * With and without counters, a call is skipped if its pair is present,
     * its source captures nothing and repeated calls are skipped.
     */
    @Test
    void onlyARepeatedCallWithoutCapturesIsSkipped() throws IOException {
        compileCases();
        Probe.probeCalls = true;
        solve("Cases", "cs:ci;" + NEEDED, true);
        List<String> expected = new ArrayList<>();
        for (String counted : List.of("false", "true")) {
            for (String skip : List.of("false", "true")) {
                for (String capturing : List.of("false", "true")) {
                    expected.add("counted=" + counted + " skip=" + skip + " capturing="
                            + capturing + " absent=false present="
                            + (skip.equals("true") && capturing.equals("false")));
                }
            }
        }
        assertEquals(expected, Probe.calls);
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call"})
    @Timeout(value = 900, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void everyRandomProgramKeepsItsFacts(String cs) throws IOException {
        for (int seed = 0; seed < SEEDS; ++seed) {
            String main = "Random" + seed;
            compile(main, RandomLambdaProgram.source(main, seed));
            for (String variant : VARIANTS) {
                String options = "cs:" + cs + ";" + variant;
                Run off = solve(main, options, false);
                Run on = solve(main, options, true);
                assertEquals(off.facts(), on.facts(), main + " " + options);
                assertEquals(off.direct(), on.direct(), main + " " + options);
                assertEquals(on.direct(), on.instance(), main + " " + options);
            }
        }
    }

    @ParameterizedTest
    @ValueSource(strings = {"Args", "ImpreciseLambdas", "LambdaAddedInterfaces",
            "LambdaBothCallTypes", "LambdaConstructor", "LambdaContexts", "LambdaDefaultMethod",
            "LambdaEnterMisses", "LambdaEnterSupertypes", "LambdaFieldBase",
            "LambdaInstanceMethod", "LambdaManyInvocations", "LambdaMix", "LambdaReceiver",
            "LambdaRedundantEdge", "LambdaSelfReceiver", "LambdaSharedEdges",
            "LambdaSharedReceiver", "LambdaSharedTargets", "LambdaStaticMethod",
            "NativeModelWithLambda", "Streams"})
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void everyFixtureKeepsItsFacts(String main) {
        for (String cs : List.of("ci", "1-obj", "1-call")) {
            for (String extra : List.of("", SEAL + "lambda-shared-edges:true;")) {
                String options = "cs:" + cs + ";" + NEEDED + extra;
                Run off = solve("src/test/resources/pta/lambda", main, options, false);
                Run on = solve("src/test/resources/pta/lambda", main, options, true);
                assertEquals(off.facts(), on.facts(), main + " " + options);
            }
        }
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call"})
    void theReleaseDropsThem(String cs) throws IOException {
        compileCases();
        String options = "cs:" + cs + ";" + NEEDED;
        Run kept = solve("Cases", options, true);
        assertTrue(kept.instance() > 0 && kept.single() > 0);
        Run released = solve("Cases", options + "release-solver-state:true;", true);
        assertEquals(kept.facts(), released.facts());
        assertEquals(0, released.instance() + released.single());
    }

    @ParameterizedTest
    @ValueSource(strings = {"", "lambda-own-args-direct:true;",
            "lambda-deterministic-order:true;"})
    void theMissingOptionsAreRefused(String options) throws IOException {
        compileCases();
        assertCause(assertThrows(Throwable.class, () -> solve("Cases", "cs:ci;" + options, true)),
                "lambda-site-sources needs", "lambda-own-args-direct",
                "lambda-deterministic-order");
    }

    /**
     * The first site calls the static target itself: no bit. The second one
     * reaches it through the drain: one bit.
     */
    @Test
    void anOwnStaticCallSetsNoBit() throws IOException {
        compile("Own", """
                public class Own {
                    public static void main(String[] args) {
                        F a = Own::body;
                        a.f(new Object());
                        F b = a::f;
                        b.f(new Object());
                    }
                    static Object body(Object x) { return x; }
                }
                interface F { Object f(Object x); }
                """);
        assertEquals(1, solve("Own", "cs:ci;" + NEEDED, true).single());
    }

    private record Verified(Run run, String output) {
    }

    private Verified verify(String main, String options) {
        System.setProperty(VERIFY, "true");
        PrintStream out = System.out;
        ByteArrayOutputStream captured = new ByteArrayOutputStream();
        System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
        Run run;
        try {
            run = solve(main, options, true);
        } finally {
            System.setOut(out);
            System.clearProperty(VERIFY);
        }
        return new Verified(run, captured.toString(StandardCharsets.UTF_8));
    }

    private static long finishCount(String text, String name) {
        Matcher m = Pattern.compile("lambda verify finish OK .*" + name + "=(\\d+)")
                .matcher(text);
        assertTrue(m.find(), "no finish line");
        return Long.parseLong(m.group(1));
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call"})
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theVerifyModeAcceptsEveryCase(String cs) throws IOException {
        compileCases();
        for (String variant : VARIANTS) {
            String options = "cs:" + cs + ";" + variant;
            Run off = solve("Cases", options, false);
            Verified on = verify("Cases", options);
            assertEquals(off.facts(), on.run().facts(), options);
            long checks = finishCount(on.output(), "siteSourcesChecks");
            assertTrue(checks > 0, options);
            // a check of a listed pair is one lookup; the calls ask more
            assertTrue(finishCount(on.output(), "siteSourcesOracle") > checks, options);
            assertEquals(variant.contains(SEAL), on.run().counter("seals") > 0, options);
        }
    }

    @ParameterizedTest
    @CsvSource({
            "LOST_STATIC, lambda receiver call of",
            "ORACLE_ADD, the oracle",
            "ORACLE_CONTAINS, the oracle",
            "SIZE, 'pairs, the oracle'",
            "LISTED_TWICE, direct pair twice",
            "LOST_PAIRS, pairs of instance targets",
            "LOST_BITS, missing in the site sources",
            "OTHER_VARIABLE, of another receiver variable"})
    @Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theVerifyModeFails(Fault fault, String text) throws IOException {
        compile("Straight", """
                public class Straight {
                    public static void main(String[] args) {
                        F s = Straight::body;
                        F t = s::f;
                        t.f(new X());
                        U p = Hold::first;
                        p.u(new Hold());
                        U q = Hold::second;
                        q.u(new Hold());
                    }
                    static Object body(Object x) { return x; }
                }
                interface F { Object f(Object x); }
                interface U { Object u(Hold h); }
                class X {}
                class Hold {
                    Object first() { return this; }
                    Object second() { return this; }
                }
                """);
        System.setProperty(VERIFY, "true");
        Probe.fault = fault;
        Throwable thrown = assertThrows(Throwable.class,
                () -> solve("Straight", "cs:ci;" + NEEDED, true));
        assertCause(thrown, "lambda verify", text);
    }

    private static void assertCause(Throwable thrown, String... texts) {
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            String message = t.getMessage();
            if (message != null && List.of(texts).stream().allMatch(message::contains)) {
                return;
            }
        }
        throw new AssertionError("another failure", thrown);
    }

    enum Fault {
        NONE,
        /**
         * The calls of targets that are no instance methods are dropped.
         */
        LOST_STATIC,
        /**
         * The set answers that an added pair was present.
         */
        ORACLE_ADD,
        /**
         * The set never holds a pair.
         */
        ORACLE_CONTAINS,
        /**
         * The set counts one pair too many of targets that are no instance
         * methods.
         */
        SIZE,
        /**
         * The invocations of a variable visit each pair twice.
         */
        LISTED_TWICE,
        /**
         * The invocations of the variables of type Hold lose their pairs.
         */
        LOST_PAIRS,
        /**
         * The set holds no pair of an instance target, without an oracle.
         */
        LOST_BITS,
        /**
         * The invocations of a variable are those of another one too.
         */
        OTHER_VARIABLE
    }

    /**
     * Injects {@link #fault} and takes the facts of the solve.
     */
    public static class Probe implements Plugin {

        private static Fault fault = Fault.NONE;

        private static boolean seal;

        private static @Nullable Run run;

        private static boolean probeCalls;

        /**
         * What {@link LambdaAnalysis}' repeatedCall did, a line per mode and
         * source: whether the calls of an absent and a present pair were
         * skipped.
         */
        private static List<String> calls = List.of();

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            switch (fault) {
                case LOST_STATIC -> set("siteSources", new SiteSources() {

                    private final Set<Integer> single = new HashSet<>();

                    @Override
                    int newOrdinal(boolean instanceTarget) {
                        int ordinal = super.newOrdinal(instanceTarget);
                        if (!instanceTarget) {
                            single.add(ordinal);
                        }
                        return ordinal;
                    }

                    @Override
                    boolean add(CSCallSite csCallSite, LambdaSource.Direct source) {
                        return !single.contains(source.ordinal())
                                && super.add(csCallSite, source);
                    }
                });
                case ORACLE_ADD -> set("siteSources", new SiteSources.Verified(new SiteSources() {
                    @Override
                    boolean add(CSCallSite csCallSite, LambdaSource.Direct source) {
                        super.add(csCallSite, source);
                        return false;
                    }
                }));
                case ORACLE_CONTAINS -> set("siteSources",
                        new SiteSources.Verified(new SiteSources() {
                    @Override
                    boolean contains(CSCallSite csCallSite, LambdaSource.Direct source) {
                        return false;
                    }
                }));
                case SIZE -> set("siteSources", new SiteSources.Verified(new SiteSources() {
                    @Override
                    long size(boolean instanceTargets) {
                        return super.size(instanceTargets) + (instanceTargets ? 0 : 1);
                    }
                }));
                case LISTED_TWICE -> setInfos(v -> new InstanceInvoInfos() {
                    @Override
                    void forEach(Visitor<? super CSCallSite, ? super LambdaSource> visitor) {
                        super.forEach(visitor);
                        super.forEach(visitor);
                    }
                });
                case LOST_PAIRS -> setInfos(
                        v -> !v.getVar().getType().getName().equals("Hold")
                        ? new InstanceInvoInfos.PairList() : new InstanceInvoInfos() {
                    @Override
                    boolean add(CSCallSite csCallSite, LambdaSource source) {
                        return true;
                    }
                });
                case LOST_BITS -> set("siteSources", new SiteSources() {

                    private final Set<Integer> instance = new HashSet<>();

                    @Override
                    int newOrdinal(boolean instanceTarget) {
                        int ordinal = super.newOrdinal(instanceTarget);
                        if (instanceTarget) {
                            instance.add(ordinal);
                        }
                        return ordinal;
                    }

                    @Override
                    boolean contains(CSCallSite csCallSite, LambdaSource.Direct source) {
                        return !instance.contains(source.ordinal())
                                && super.contains(csCallSite, source);
                    }
                });
                default -> {
                }
            }
            if (seal) {
                SiteSources sites = new SiteSources(1);
                set("siteSources", Boolean.getBoolean(VERIFY)
                        ? new SiteSources.Verified(sites) : sites);
            }
        }

        private void setInfos(Function<CSVar, InstanceInvoInfos> infos) {
            set("newInvoInfos", infos);
        }

        @Override
        public void onPhaseFinish() {
            if (fault == Fault.OTHER_VARIABLE) {
                checkOtherVariable();
            }
        }

        @SuppressWarnings("unchecked")
        private void checkOtherVariable() {
            Map<CSVar, InstanceInvoInfos> invoInfos =
                    (Map<CSVar, InstanceInvoInfos>) get(lambdaAnalysis(), "invoInfos");
            CSVar used = invoInfos.keySet().stream()
                    .filter(v -> v.getVar().getType().getName().equals("Hold"))
                    .findFirst()
                    .orElseThrow();
            CSVar other = solver.getCSManager().pointers()
                    .filter(CSVar.class::isInstance)
                    .map(CSVar.class::cast)
                    .filter(v -> !invoInfos.containsKey(v))
                    .findFirst()
                    .orElseThrow();
            invoInfos.put(other, Objects.requireNonNull(invoInfos.remove(used)));
            Object verifier = get(lambdaAnalysis(), "verifier");
            try {
                Method check = verifier.getClass().getDeclaredMethod(
                        "checkSiteSources", String.class);
                check.setAccessible(true);
                check.invoke(verifier, "test");
            } catch (InvocationTargetException e) {
                throw new IllegalStateException(e.getCause());
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }

        @Override
        public void onFinish() {
            Set<String> facts = new TreeSet<>();
            solver.getCSManager().pointers().forEach((Pointer p) -> {
                Set<String> objects = p.objects().map(Object::toString)
                        .collect(Collectors.toCollection(TreeSet::new));
                if (!objects.isEmpty()) {
                    facts.add("pts " + p + " = " + objects);
                }
            });
            // each row with its number, so that a lost double edge shows
            solver.getCallGraph().edges().map(Probe::edgeText)
                    .collect(Collectors.groupingBy(row -> row, Collectors.counting()))
                    .forEach((row, count) -> facts.add(row + " x" + count));
            solver.getCallGraph().reachableMethods().forEach(m -> facts.add("method " + m));
            LambdaAnalysis lambda = lambdaAnalysis();
            SiteSources sites = (SiteSources) getOrNull(lambda, "siteSources");
            LambdaCounters counters = (LambdaCounters) getOrNull(lambda, "counters");
            long[] direct = new long[2];
            boolean[] lists = {true};
            for (Object value : ((Map<?, ?>) get(lambda, "invoInfos")).values()) {
                InstanceInvoInfos infos = (InstanceInvoInfos) value;
                lists[0] &= infos instanceof InstanceInvoInfos.PairList;
                Set<List<Object>> seen = new HashSet<>();
                infos.forEach((site, source) -> {
                    if (!source.isChained()) {
                        ++direct[0];
                        seen.add(List.of(site, source));
                    }
                });
                direct[1] += seen.size();
            }
            run = new Run(facts, direct[0], direct[1],
                    sites == null ? 0 : sites.size(true), sites == null ? 0 : sites.size(false),
                    ((ChainedCalls) get(lambda, "chainedCalls")).size(),
                    ((ChainedSources) get(lambda, "chainedSources")).size(), lists[0],
                    sites == null ? "" : sites.line(),
                    counters == null ? -1 : counters.repeatedSiteSourceCalls(),
                    counters == null ? -1 : counters.skippedSiteSourceCalls());
            if (probeCalls) {
                calls = calls(lambda, Objects.requireNonNull(sites),
                        Objects.requireNonNull(counters));
            }
        }

        private List<String> calls(LambdaAnalysis lambda, SiteSources sites,
                                   LambdaCounters counters) {
            List<String> lines = new ArrayList<>();
            LambdaSource.Direct plain = anySource(lambda, "nonCapturingSources");
            LambdaSource.Direct capturing = anySource(lambda, "capturingSources");
            try {
                Method call = LambdaAnalysis.class.getDeclaredMethod("repeatedCall",
                        CSVar.class, CSCallSite.class, LambdaSource.class);
                call.setAccessible(true);
                for (boolean counted : new boolean[]{false, true}) {
                    for (boolean skip : new boolean[]{false, true}) {
                        set("counters", counted ? counters : null);
                        set("skipRepeatedCall", skip);
                        for (LambdaSource.Direct source : List.of(plain, capturing)) {
                            CSVar receiver = TestCallSites.detachedVar(source.getContext(), 0);
                            CSCallSite site = TestCallSites.detached(source.getContext());
                            Object absent = call.invoke(lambda, receiver, site, source);
                            sites.add(site, source);
                            Object present = call.invoke(lambda, receiver, site, source);
                            lines.add("counted=" + counted + " skip=" + skip + " capturing="
                                    + (source == capturing)
                                    + " absent=" + absent + " present=" + present);
                        }
                    }
                }
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            } finally {
                set("counters", counters);
                set("skipRepeatedCall", false);
            }
            return lines;
        }

        private static LambdaSource.Direct anySource(LambdaAnalysis lambda, String name) {
            return ((Map<?, ?>) get(lambda, name)).values().stream()
                    .map(LambdaSource.Direct.class::cast).findFirst().orElseThrow();
        }

        private static String edgeText(Edge<?, ?> edge) {
            return "edge " + edge.getKind() + ' ' + edge.getCallSite() + " -> " + edge.getCallee();
        }

        private LambdaAnalysis lambdaAnalysis() {
            Object composite = get(solver, "plugin");
            for (Object plugin : (List<?>) get(composite, "allPlugins")) {
                if (plugin instanceof LambdaAnalysis lambda) {
                    return lambda;
                }
            }
            throw new AssertionError("no LambdaAnalysis");
        }

        private void set(String name, @Nullable Object value) {
            Object lambda = lambdaAnalysis();
            try {
                field(lambda.getClass(), name).set(lambda, value);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(name, e);
            }
        }

        private static Object get(Object owner, String name) {
            return Objects.requireNonNull(getOrNull(owner, name), name);
        }

        private static @Nullable Object getOrNull(Object owner, String name) {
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
