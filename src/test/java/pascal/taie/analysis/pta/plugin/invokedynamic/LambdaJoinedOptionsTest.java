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
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ReferenceType;

import javax.tools.ToolProvider;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Supplier;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The options {@code lambda-own-args-direct} and
 * {@code lambda-shared-captured-passes} and the remembered callees of a
 * grouping, all on, keep the solved result of all off: the points-to sets,
 * the reachable methods and the call edges as a set, each under its context,
 * and under the same other options the pointer flow edges as a set of
 * (source, target, transfers), where the solve keeps its edges to the end and
 * no hub replaces them. Also where another plugin adds edges of kind OTHER
 * between the variables that the lambda calls pass. The captured passes need
 * {@code lambda-shared-edges}, so variants without it have them off. The
 * options of the client run are in {@link #PRODUCTION}, without its selector
 * 1-scopeHybrid, which is the consumer's: {@code 1-mixed} stands in for it.
 * Not turned off here are the changes that have no option: those of the packed
 * words, of the work list's containment tests and of the edge forms.
 */
class LambdaJoinedOptionsTest {

    private static final String VERIFY = "spd.lambda.verify";

    private static final int SEEDS = 8;

    private static final String FIXTURES = "src/test/resources/pta/lambda";

    /**
     * Pseudo options: the sizes from which an event reuses its work are one;
     * edges of kind OTHER are added.
     */
    private static final String REUSE = "reuse-from-one;";

    private static final String OTHER = "other-edges;";

    private static final String SHARED = "lambda-shared-edges:true;";

    /**
     * The hubs replace pointer flow edges, so these are not compared there.
     */
    private static final String HUBS = "call-hubs:true;";

    /**
     * The flows are gone at the finish.
     */
    private static final String RELEASED_GRAPH = "release-pointer-flow-graph:true;";

    /**
     * The options of the client run that Tai-e has, with windows that small
     * programs leave, and the deterministic order.
     */
    private static final String PRODUCTION = "handle-invokedynamic:false;"
            + "reflection-inference:string-constant;reflection-members:true;"
            + "reflection-members-unify:true;collect-throw-results:false;"
            + "release-solver-state:true;" + RELEASED_GRAPH + "share-points-to-sets:true;"
            + SHARED + "lambda-skip-repeated-call:true;lambda-shared-receiver-groups:true;"
            + "lambda-deterministic-order:true;" + HUBS
            + "pack-cold-deltas:1;pack-cold-sets:1;" + REUSE;

    private static final List<String> VARIANTS = List.of("", SHARED, SHARED + "census:false;",
            SHARED + "lambda-skip-repeated-call:true;lambda-deterministic-order:true;"
                    + "share-points-to-sets:true;lambda-shared-receiver-groups:true;",
            REUSE + SHARED + "lambda-deterministic-order:true;share-points-to-sets:true;"
                    + "pack-cold-sets:4;pack-cold-deltas:4;" + HUBS,
            SHARED + "release-solver-state:true;");

    /**
     * Reaches each of the three changes: several receivers of one class at
     * once, own-arguments calls, and chained sources of one invokedynamic
     * that differ in the arguments only.
     */
    private static final String JOINED = """
            public class Joined {
                static Object sink;
                public static void main(String[] args) {
                    Hold h = new Hold();
                    Hold i = new Hold();
                    Hold j = args.length > 0 ? h : i;
                    all(j::body);
                    all(make(new A()));
                    all(new Maker().make(new B()));
                    all(new Maker().make(new A()));
                }
                static F make(Object v) { return x -> pick(v, x); }
                static Object pick(Object v, Object x) { return v; }
                static void all(F f) {
                    F own = f::f;
                    F next = own::f;
                    H h = F::f;
                    sink = f.f(new X());
                    sink = own.f(new X());
                    sink = next.f(new Y());
                    sink = h.h(f, new X());
                    sink = h.h(f, new Y());
                    sink = h.h(own, new Y());
                    sink = h.h(next, new X());
                    H g = h::h;
                    sink = g.h(next, new X());
                }
            }
            interface F { Object f(Object x); }
            interface H { Object h(F f, Object x); }
            class Hold { Object held; Object body(Object x) { held = x; return this; }
                Object unbound() { return this; } }
            class Maker { F make(Object v) { return x -> keep(v, x); }
                Object keep(Object v, Object x) { return v; } }
            class A {} class B {} class X {} class Y {}
            """;

    /**
     * Calls all of {@link #JOINED}, some of it by reflection, and has a
     * lambda object of one non-capturing invokedynamic under two contexts at
     * one site: the second call is a repeated one.
     */
    private static final String REFLECTIVE = """
            import java.lang.reflect.Method;
            public class Reflective {
                public static void main(String[] args) throws Exception {
                    Joined.main(args);
                    Class<?> c = Class.forName("Called");
                    Method m = c.getMethod("called", F.class);
                    m.invoke(null, Joined.make(new A()));
                    U u = args.length > 0 ? new UMaker().make() : Other.make();
                    u.u(new Hold());
                }
                // not reached: brings the class into the closed world
                static Class<?> world() { return Called.class; }
            }
            class Called {
                public static void called(F f) { Joined.all(f); reached(); }
                static void reached() {}
            }
            interface U { Object u(Hold h); }
            class UMaker { U make() { return Hold::unbound; } }
            class Other { static U make() { return new UMaker().make(); } }
            """;

    private static final String CYCLE = """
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
            """;

    private static final String ORDER = """
            public class %s {
                static Hold lateHold;
                public static void main(String[] args) {
                    Hold h = lateHold;
                    F a = h::body;
                    F b = a::f;
                    F r = args.length > 0 ? %s : late(late(late(late(%s))));
                    r.f(new X());
                    r.f(new Y());
                    F fill = x -> fill(x);
                    delay(delay(delay(delay(delay(delay(delay(fill))))))).f(new X());
                }
                static F late(F f) { return f; }
                static F delay(F f) { return f; }
                static Object fill(Object x) { lateHold = new Hold(); return x; }
            }
            interface F { Object f(Object x); }
            class X {} class Y {}
            class Hold { Object body(Object x) { return x; } }
            """;

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        System.clearProperty(VERIFY);
        Probe.otherFirst = false;
        Probe.run = null;
        World.reset();
    }

    /**
     * @param facts     the methods, call edges and points-to sets
     * @param flows     the pointer flow edges without their kinds
     * @param passes    the passes of captured variables, or -1 without counters
     * @param ownArgs   the own-arguments calls, or -1
     * @param freeGroup the groups of receivers added at once, or -1
     * @param stored    the call edges stored
     * @param engaged   what the other options did
     */
    private record Run(Set<String> facts, Set<String> flows, long passes, long ownArgs,
                       long freeGroup, long stored, Engaged engaged) {

        boolean reaches(String name) {
            return facts.stream().anyMatch(
                    line -> line.startsWith("method ") && line.contains(" " + name + "("));
        }
    }

    /**
     * @param skipped the repeated calls skipped, or -1 without counters
     * @param reused  the large new points-to sets that took the grouping of
     *                an equal one, or -1
     * @param hubs    the call hubs created
     * @param deltas  the cold pending deltas packed
     * @param sets    the cold sets packed
     */
    private record Engaged(long skipped, long reused, long hubs, long deltas, long sets) {
    }

    private static Run solve(String classPath, String main, String options,
                             boolean passes, boolean ownArgs, boolean remember) {
        Probe.run = null;
        Probe.reuse = options.contains(REUSE);
        Probe.otherEdges = options.contains(OTHER);
        Probe.remember = remember;
        Probe.readsFlows = !options.contains(RELEASED_GRAPH);
        String census = options.contains("census:") ? "" : "census:true;";
        String indy = options.contains("handle-invokedynamic:") ? ""
                : "handle-invokedynamic:true;";
        Main.main("-cp", classPath, "-m", main, "-a", "pta=implicit-entries:false;only-app:true;"
                + indy + census
                + options.replace(REUSE, "").replace(OTHER, "")
                + "lambda-shared-captured-passes:" + passes + ";"
                + "lambda-own-args-direct:" + ownArgs + ";"
                + "plugins:[" + Probe.class.getName() + "];");
        Run run = Probe.run;
        Probe.run = null;
        if (run == null) {
            throw new AssertionError("the probe took no run");
        }
        return run;
    }

    private static Run off(String classPath, String main, String options) {
        return solve(classPath, main, options, false, false, false);
    }

    private static Run on(String classPath, String main, String options) {
        return solve(classPath, main, options, options.contains(SHARED), true, true);
    }

    private static void compile(Path dir, String name, String source) throws IOException {
        Files.createDirectories(dir);
        Path file = dir.resolve(name + ".java");
        Files.writeString(file, source);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "-g:none", "--release", "8",
                // the classes of before, never their sources
                "-cp", dir.toString(), "-sourcepath", dir.resolve("none").toString(),
                "-d", dir.toString(), file.toString()));
    }

    /**
     * @return the class path of each main class. The interfaces that are
     * compiled twice get their second method after the lambda is compiled,
     * as javac makes no such lambda object.
     */
    private Map<String, String> programs() throws IOException {
        Map<String, String> programs = new LinkedHashMap<>();
        compile(add(programs, "Cases"), "Cases", LambdaOwnArgsDirectTest.CASES);
        compile(add(programs, "Apart"), "Apart", LambdaSharedCapturedPassesTest.APART);
        compile(add(programs, "Joined"), "Joined", JOINED);
        compile(add(programs, "Cycle"), "Cycle", CYCLE);
        compile(add(programs, "OwnFirst"), "OwnFirst", ORDER.formatted("OwnFirst", "a", "b"));
        compile(add(programs, "DrainFirst"), "DrainFirst",
                ORDER.formatted("DrainFirst", "b", "a"));

        Path two = add(programs, "TwoMain");
        Files.createDirectories(two);
        Files.write(two.resolve("Two.class"), LambdaOwnArgsDirectTest.twoCaptured());
        compile(two, "TwoMain", """
                import java.util.function.*;
                public class TwoMain {
                    public static void main(String[] args) {
                        Function a = x -> body(x);
                        Two.make(a, new Object()).get();
                    }
                    static Object body(Object x) { return x; }
                }
                """);

        Path z = add(programs, "ZMain");
        compile(z, "Z", "public interface Z { void run(Idle h); }\nclass Idle { void idle() {} }\n");
        compile(z, "ZMake", "public class ZMake { static Z make() { return Idle::idle; } }\n");
        compile(z, "Z", "public interface Z { void run(Idle h); void run(); }\n"
                + "class Idle { void idle() {} }\n");
        compile(z, "ZMain", "public class ZMain { public static void main(String[] args) {\n"
                + "Z z = ZMake.make(); Runnable r = z::run; r.run(); } }\n");

        Path w = add(programs, "WMain");
        compile(w, "W", "public interface W { Object f(Object x); }\n");
        compile(w, "WMake", "public class WMake {\n"
                + "static W bound(Target t) { return t::target; }\n"
                + "static W wrap(W w) { return w::f; } }\n"
                + "class Target { Object target(Object x) { return x; } }\n");
        compile(w, "W", "public interface W { Object f(Object x); Object f(Object x, Object y); }\n");
        compile(w, "WMain", "public class WMain { public static void main(String[] args) {\n"
                + "WMake.wrap(WMake.bound(new Target())).f(new Object(), new Object()); } }\n");

        Path k = add(programs, "KMain");
        compile(k, "V", "public interface V { Object f(Object x); }\n");
        compile(k, "K", "public interface K { Object g(Object x); }\n");
        compile(k, "KMake", "public class KMake { static K make() { return x -> x; } }\n");
        compile(k, "K", "public interface K extends V { Object g(Object x); }\n");
        compile(k, "KMain", "public class KMain { public static void main(String[] args) {\n"
                + "V v = KMake.make(); V r = v::f; r.f(new Object()); } }\n");

        for (boolean misfitFirst : new boolean[]{true, false}) {
            String name = "Misfit" + (misfitFirst ? "First" : "Last");
            Path m = add(programs, name);
            compile(m, "Both", "public interface Both { Object go(Object x); }");
            compile(m, "Make", "public class Make {\n"
                    + "static Both make(Object v) { return x -> v; } }\nclass Held {}\n");
            compile(m, "Both", "public interface Both { Object go(Object x);"
                    + " Object go(Object x, Object y); }");
            String late = "late(late(late(late(f))))";
            compile(m, name, "public class " + name + " {\nstatic Object r;\n"
                    + "static Both late(Both b) { return b; }\n"
                    + "static void misfit(Both b) { r = b.go(new Object(), new Object()); }\n"
                    + "static void fit(Both b) { r = b.go(new Object()); }\n"
                    + "public static void main(String[] args) { Both f = Make.make(new Held());\n"
                    + "misfit(" + (misfitFirst ? "f" : late) + ");\n"
                    + "fit(" + (misfitFirst ? late : "f") + "); } }\n");
        }
        return programs;
    }

    private Path add(Map<String, String> programs, String main) {
        Path path = dir.resolve(main);
        programs.put(main, path.toString());
        return path;
    }

    private Map<String, String> randomPrograms() throws IOException {
        Map<String, String> programs = new LinkedHashMap<>();
        for (int seed = 0; seed < SEEDS; ++seed) {
            String main = "Random" + seed;
            compile(add(programs, main), main, RandomLambdaProgram.source(main, seed));
        }
        return programs;
    }

    /**
     * Each variant with all changes on against itself with all off, and
     * against the plain options with all off.
     */
    private static void assertKeepsFacts(String classPath, String main, String cs) {
        Run plain = off(classPath, main, "cs:" + cs + ";");
        for (String variant : VARIANTS) {
            String options = "cs:" + cs + ";" + variant;
            Run off = off(classPath, main, options);
            Run on = on(classPath, main, options);
            assertEquals(plain.facts(), off.facts(), main + " off " + options);
            assertEquals(plain.facts(), on.facts(), main + " on " + options);
            if (!variant.contains(HUBS)) {
                assertEquals(off.flows(), on.flows(), main + " flows " + options);
            }
        }
        for (String variant : List.of(OTHER, OTHER + SHARED,
                OTHER + SHARED + "lambda-deterministic-order:true;")) {
            String options = "cs:" + cs + ";" + variant;
            Run off = off(classPath, main, options);
            Run on = on(classPath, main, options);
            assertEquals(off.facts(), on.facts(), main + " " + options);
            assertEquals(off.flows(), on.flows(), main + " flows " + options);
        }
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type", "2-obj"})
    @Timeout(value = 1800, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void everyCaseKeepsItsFacts(String cs) throws IOException {
        programs().forEach((main, path) -> assertKeepsFacts(path, main, cs));
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type", "2-obj"})
    @Timeout(value = 1800, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void everyRandomProgramKeepsItsFacts(String cs) throws IOException {
        randomPrograms().forEach((main, path) -> assertKeepsFacts(path, main, cs));
    }

    @ParameterizedTest
    @ValueSource(strings = {"Args", "ImpreciseLambdas", "LambdaAddedInterfaces",
            "LambdaBothCallTypes", "LambdaConstructor", "LambdaContexts", "LambdaDefaultMethod",
            "LambdaEnterMisses", "LambdaEnterSupertypes", "LambdaFieldBase",
            "LambdaInstanceMethod", "LambdaManyInvocations", "LambdaMix", "LambdaReceiver",
            "LambdaReceiverTypes", "LambdaRedundantEdge", "LambdaSelfReceiver",
            "LambdaSharedEdges", "LambdaSharedReceiver", "LambdaSharedTargets",
            "LambdaStaticMethod", "NativeModelWithLambda", "Streams"})
    @Timeout(value = 1800, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void everyFixtureKeepsItsFacts(String main) {
        for (String cs : List.of("ci", "1-obj", "1-call", "1-type", "2-obj")) {
            Run plain = off(FIXTURES, main, "cs:" + cs + ";");
            String options = "cs:" + cs + ";" + SHARED;
            Run off = off(FIXTURES, main, options);
            Run on = on(FIXTURES, main, options);
            assertEquals(plain.facts(), on.facts(), main + " " + cs);
            assertEquals(off.flows(), on.flows(), main + " flows " + cs);
        }
    }

    /**
     * Each change alone and each pair of them has the result of all off, so
     * none depends on another one; and each does something in the program.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type", "2-obj", "1-mixed"})
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void everyCombinationKeepsTheFacts(String cs) throws IOException {
        Map<String, String> programs = programs();
        for (String main : List.of("Joined", "Cases", "Apart")) {
            String path = programs.get(main);
            String options = "cs:" + cs + ";" + SHARED;
            Run[] runs = new Run[8];
            assertEquals(off(path, main, "cs:" + cs + ";").facts(),
                    on(path, main, "cs:" + cs + ";").facts(), main + " " + cs);
            for (int i = 0; i < runs.length; ++i) {
                runs[i] = solve(path, main, options, (i & 1) != 0, (i & 2) != 0, (i & 4) != 0);
                String at = main + " " + cs + " combination " + i;
                assertEquals(runs[0].facts(), runs[i].facts(), at);
                assertEquals(runs[0].flows(), runs[i].flows(), at);
            }
            assertEquals(0, runs[0].ownArgs() + runs[0].freeGroup());
            if (main.equals("Cases")) {
                // a site that calls a lambda object itself and by a reference
                assertTrue(runs[2].stored() < runs[0].stored(), "stored edges");
                assertEquals(runs[2].stored(), runs[7].stored());
                assertEquals(runs[0].stored(), runs[5].stored());
            }
            if (main.equals("Joined")) {
                System.out.println("[joined-options] " + cs + " off " + counts(runs[0])
                        + ", passes " + counts(runs[1]) + ", own " + counts(runs[2])
                        + ", both " + counts(runs[3]) + ", all " + counts(runs[7]));
                assertTrue(runs[7].ownArgs() > 0);
                if (!cs.equals("1-call")) {
                    // under a call-site context the callees of two sites differ
                    assertTrue(runs[3].passes() < runs[2].passes(),
                            "passes to share beside the direct calls");
                }
                // an object or type context depends on the receiver
                assertEquals(List.of("ci", "1-call", "1-mixed").contains(cs),
                        runs[7].freeGroup() > 0);
                // the sources that the direct calls leave out pass nothing new
                assertEquals(runs[1].passes(), runs[3].passes());
                assertTrue(runs[2].passes() <= runs[0].passes());
            }
            if (main.equals("Cases")) {
                assertEquals(List.of(), LambdaOwnArgsDirectTest.BODIES.stream()
                        .filter(b -> runs[7].facts().stream().noneMatch(line ->
                                line.startsWith("method ") && line.contains(" " + b + "(")))
                        .toList(), "unreached bodies");
            }
        }
    }

    /**
     * The options of the client run, with all off and all on, each without
     * and with the verify modes; the program calls by reflection.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type", "2-obj", "1-mixed"})
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theOptionsOfTheClientRunKeepTheFacts(String cs) throws IOException {
        Path path = dir.resolve("Reflective");
        compile(path, "Joined", JOINED);
        compile(path, "Reflective", REFLECTIVE);
        String options = "cs:" + cs + ";" + PRODUCTION;
        Run off = off(path.toString(), "Reflective", options);
        Run on = on(path.toString(), "Reflective", options);
        assertEquals(off.facts(), on.facts());
        assertTrue(on.reaches("reached"), "the reflective call");
        assertTrue(on.reaches("unbound"));
        assertTrue(on.ownArgs() > 0);
        assertTrue(on.passes() < off.passes() || cs.equals("1-call"));
        if (!cs.equals("ci") && !cs.equals("1-mixed")) {
            // under these the lambda object has one context
            assertTrue(off.engaged().skipped() > 0 && on.engaged().skipped() > 0,
                    off.engaged() + " " + on.engaged());
        }
        Verified verifiedOff = verify(() -> off(path.toString(), "Reflective", options));
        Verified verifiedOn = verify(() -> on(path.toString(), "Reflective", options));
        assertEquals(off.facts(), verifiedOff.run().facts());
        assertEquals(off.facts(), verifiedOn.run().facts());
        assertEquals(0, count(verifiedOff.output(), "ownArgsChecks"));
        assertTrue(count(verifiedOn.output(), "ownArgsChecks") > 0);
        assertTrue(verifiedOn.output().contains(" skippedCalls=OK"));
    }

    /**
     * The same options on a program with large sets: each of them does what
     * it is for.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-call"})
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theOptionsOfTheClientRunEngage(String cs) throws IOException {
        compile(dir, "Engage", LambdaOwnArgsDirectTest.engageSource());
        for (String variant : List.of(PRODUCTION, REUSE + SHARED
                + "lambda-deterministic-order:true;share-points-to-sets:true;"
                + "pack-cold-sets:1;pack-cold-deltas:1;" + HUBS)) {
            String options = "cs:" + cs + ";" + variant;
            Run off = off(dir.toString(), "Engage", options);
            Run on = on(dir.toString(), "Engage", options);
            assertEquals(off.facts(), on.facts(), options);
            assertTrue(on.ownArgs() > 0, options);
            assertTrue(on.freeGroup() > 0, options);
            for (Engaged engaged : List.of(off.engaged(), on.engaged())) {
                System.out.println("[joined-engaged] " + cs + " " + engaged);
                assertTrue(engaged.hubs() > 0 && engaged.deltas() > 0 && engaged.sets() > 0
                        && engaged.reused() > 0, engaged + " " + options);
            }
        }
    }

    /**
     * An edge of kind OTHER with the parameter's filter was added before the
     * pass: the pass adds nothing, with any key, and check (g) accepts the
     * OTHER edge, which is stored without an object.
     */
    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void theVerifyModeAcceptsAnOtherEdgeOfThePair(boolean passes) throws IOException {
        compile(dir, "Joined", JOINED);
        Probe.otherFirst = true;
        String options = "cs:ci;" + SHARED;
        Run off = solve(dir.toString(), "Joined", options, false, false, false);
        Verified on = verify(() -> solve(dir.toString(), "Joined", options, passes, false, true));
        assertEquals(off.facts(), on.run().facts());
        assertEquals(off.flows(), on.run().flows());
        assertEquals(passes, count(on.output(), "sharedPassChecks") > 0);
    }

    private record Verified(Run run, String output) {
    }

    private static Verified verify(Supplier<Run> solve) {
        PrintStream out = System.out;
        ByteArrayOutputStream captured = new ByteArrayOutputStream();
        System.setProperty(VERIFY, "true");
        System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
        try {
            return new Verified(solve.get(), captured.toString(StandardCharsets.UTF_8));
        } finally {
            System.setOut(out);
            System.clearProperty(VERIFY);
        }
    }

    private static String counts(Run run) {
        return run.passes() + "/" + run.ownArgs() + "/" + run.freeGroup();
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type", "2-obj"})
    @Timeout(value = 1800, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theVerifyModesAcceptAllChangesTogether(String cs) throws IOException {
        Map<String, String> programs = programs();
        programs.putAll(randomPrograms());
        for (String variant : VARIANTS) {
            String options = "cs:" + cs + ";" + variant;
            long passChecks = 0;
            long ownArgsChecks = 0;
            long skippedChecks = 0;
            for (Map.Entry<String, String> program : programs.entrySet()) {
                String main = program.getKey();
                Run off = off(program.getValue(), main, options);
                Verified on = verify(() -> on(program.getValue(), main, options));
                assertEquals(off.facts(), on.run().facts(), main + " " + options);
                String text = on.output();
                passChecks += count(text, "sharedPassChecks");
                ownArgsChecks += count(text, "ownArgsChecks");
                skippedChecks += count(text, "skippedCallChecks");
                assertEquals(0, count(text, "skippedCallsUnchecked"), main + " " + options);
            }
            if (variant.contains(SHARED)) {
                assertTrue(passChecks > 0, "no pass checked, " + options);
            } else {
                assertEquals(0, passChecks, options);
            }
            assertTrue(ownArgsChecks > 0 && skippedChecks > 0,
                    "no call checked, " + options);
        }
    }

    private static long count(String text, String name) {
        Matcher m = Pattern.compile("lambda verify finish OK .*" + name + "=(\\d+)").matcher(text);
        assertTrue(m.find(), "no finish line with " + name);
        return Long.parseLong(m.group(1));
    }

    /**
     * Takes the facts of the solve.
     */
    public static class Probe implements Plugin {

        private static boolean reuse;

        private static boolean otherEdges;

        private static boolean remember;

        private static boolean readsFlows;

        /**
         * Whether {@link #onStart} adds the edges of kind OTHER.
         */
        private static boolean otherFirst;

        private static @Nullable Run run;

        private long hubs;

        private long deltaPacks;

        private long setPacks;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            set("rememberCallee", remember);
            if (reuse) {
                for (String name : List.of("eventEdgesMinInvocations", "thisVarsMinCallees",
                        "deltaGroupsMinObjects")) {
                    set(name, 1);
                }
            }
            if (otherFirst) {
                addOtherEdgeOfCapturedVariable();
            }
        }

        /**
         * Adds the edge from the variable v that Joined.make captures to the
         * parameter of the lambda body, without contexts, with the filter of
         * the parameter's type.
         */
        private void addOtherEdgeOfCapturedVariable() {
            JClass joined = Objects.requireNonNull(
                    solver.getHierarchy().getClass("Joined"));
            JMethod make = Objects.requireNonNull(joined.getDeclaredMethod("make"));
            JMethod body = joined.getDeclaredMethods().stream()
                    .filter(m -> m.getName().startsWith("lambda$make$"))
                    .findFirst().orElseThrow();
            CSManager csManager = solver.getCSManager();
            Context empty = solver.getContextSelector().getEmptyContext();
            CSVar from = csManager.getCSVar(empty, make.getIR().getParam(0));
            Var param = body.getIR().getParam(0);
            solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, from,
                    csManager.getCSVar(empty, param)), param.getType());
        }

        /**
         * A release drops the solver's parts before the finish.
         */
        @Override
        public void onPhaseFinish() {
            hubs = (long) Objects.requireNonNull(get(solver, "hubsCreated"));
            deltaPacks = number(get(solver, "workList"), "coldPacks");
            setPacks = number(get(solver, "interner"), "solePacks");
        }

        /**
         * @return what the method {@code name} of {@code owner} returns, 0 if
         * there is no {@code owner}
         */
        private static long number(@Nullable Object owner, String name) {
            if (owner == null) {
                return 0;
            }
            try {
                Method method = owner.getClass().getDeclaredMethod(name);
                method.setAccessible(true);
                return ((Number) method.invoke(owner)).longValue();
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(name, e);
            }
        }

        /**
         * Adds edges of kind OTHER from the arguments of the site of a
         * lambda call to the parameters and return variables of a lambda
         * body, which only lambda calls reach. All edges of a pair of
         * variables have the filter of the target's type, so the order of
         * the edges does not decide the facts.
         */
        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            CSMethod callee = edge.getCallee();
            if (!otherEdges || !(edge instanceof LambdaCallEdge)
                    || !callee.getMethod().getName().startsWith("lambda$")) {
                return;
            }
            CSCallSite site = edge.getCallSite();
            for (Var arg : site.getCallSite().getInvokeExp().getArgs()) {
                if (arg.getType() instanceof ReferenceType) {
                    CSVar from = solver.getCSManager().getCSVar(site.getContext(), arg);
                    addOtherEdges(from, callee, callee.getMethod().getIR().getParams());
                    addOtherEdges(from, callee, callee.getMethod().getIR().getReturnVars());
                }
            }
        }

        private void addOtherEdges(CSVar from, CSMethod callee, List<Var> targets) {
            for (Var target : targets) {
                if (target.getType() instanceof ReferenceType type) {
                    solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, from,
                            solver.getCSManager().getCSVar(callee.getContext(), target)), type);
                }
            }
        }

        private void set(String name, Object value) {
            try {
                field(LambdaAnalysis.class, name).set(lambdaAnalysis(), value);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(name, e);
            }
        }

        @Override
        public void onFinish() {
            Set<String> facts = new TreeSet<>();
            Set<String> flows = new TreeSet<>();
            solver.getCSManager().pointers().forEach(p -> {
                Set<String> objects = p.objects().map(Object::toString)
                        .collect(Collectors.toCollection(TreeSet::new));
                if (!objects.isEmpty()) {
                    facts.add("pts " + p + " = " + objects);
                }
                if (!readsFlows) {
                    return;
                }
                p.getOutEdges().forEach(e -> flows.add(p + " -> " + e.target() + " "
                        + e.getTransfers().stream().map(t -> t.getClass().getSimpleName())
                        .collect(Collectors.toCollection(TreeSet::new))));
            });
            solver.getCallGraph().edges().forEach(e -> facts.add(
                    "edge " + e.getKind() + ' ' + e.getCallSite() + " -> " + e.getCallee()));
            solver.getCallGraph().reachableMethods().forEach(m -> facts.add("method " + m));
            LambdaCounters counters = (LambdaCounters) get(lambdaAnalysis(), "counters");
            long free = -1;
            if (counters != null) {
                free = counters.calleeFreeGroups(LambdaCounters.PATH_CALL)
                        + counters.calleeFreeGroups(LambdaCounters.PATH_NEW_PTS)
                        + counters.calleeFreeGroups(LambdaCounters.PATH_SHARED);
            }
            run = new Run(facts, flows, counters == null ? -1 : counters.capturedArgsPasses(),
                    counters == null ? -1 : counters.ownArgsCalls(), free,
                    solver.getCallGraph().edges().count(),
                    new Engaged(counters == null ? -1 : counters.skippedSiteSourceCalls(),
                            counters == null ? -1 : counters.deltaGroupingsReused(),
                            hubs, deltaPacks, setPacks));
        }

        private LambdaAnalysis lambdaAnalysis() {
            Object composite = Objects.requireNonNull(get(solver, "plugin"));
            for (Object plugin : (List<?>) Objects.requireNonNull(
                    get(composite, "allPlugins"))) {
                if (plugin instanceof LambdaAnalysis lambda) {
                    return lambda;
                }
            }
            throw new AssertionError("no LambdaAnalysis");
        }

        private static @Nullable Object get(Object owner, String name) {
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
