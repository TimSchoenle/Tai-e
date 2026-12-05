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
import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.Handle;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.util.collection.Sets;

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
import java.util.Collections;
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
 * The option {@code lambda-own-args-direct} of {@link LambdaAnalysis} keeps
 * the solved result: the points-to sets, the reachable methods and the call
 * edges as a set of (kind, call site, callee), each under its context. The
 * call graph may store fewer edges of one call site and callee. The timeouts
 * fail a cycle of method references that does not end; they run the test in
 * a separate thread, as the solver does not check interrupts.
 */
class LambdaOwnArgsDirectTest {

    private static final String VERIFY = "spd.lambda.verify";

    private static final int SEEDS = 8;

    /**
     * Pseudo option: the sizes from which an event reuses its work are one.
     */
    private static final String REUSE = "reuse-from-one;";

    private static final List<String> VARIANTS = List.of("",
            "share-points-to-sets:true;lambda-shared-receiver-groups:true;",
            REUSE + "lambda-shared-edges:true;lambda-deterministic-order:true;"
                    + "share-points-to-sets:true;pack-cold-sets:4;pack-cold-deltas:4;"
                    + "call-hubs:true;",
            "lambda-shared-edges:true;",
            "lambda-deterministic-order:true;",
            "lambda-edge-prefilter:false;lambda-heap-context:captured;",
            "lambda-shared-edges:true;lambda-skip-repeated-call:true;"
                    + "lambda-deterministic-order:true;share-points-to-sets:true;"
                    + "lambda-shared-receiver-groups:true;");

    /**
     * One method per case; each *Body method is reached only through the
     * call of the case.
     */
    static final String CASES = """
            public class Cases {
                static F cycleA; static F cycleB; static F self; static Hold lateHold;
                static F lateF;
                public static void main(String[] args) {
                    both(args.length > 0);
                    static0();
                    constructor();
                    captured1(new X());
                    boundInstance();
                    unboundInner();
                    unboundOuter();
                    nested();
                    levelTwo();
                    twoSources(args.length > 0);
                    cycle();
                    selfCycle();
                    lateReceiver();
                    lateLambda();
                    zero();
                    twoSites();
                    ownFirst(args.length > 0);
                    drainFirst(args.length > 0);
                    new Maker().all(new X());
                    Other.maker().all(new Y());
                }
                // the lambda object is called by the site itself and through a reference
                static void both(boolean c) {
                    F a = x -> bothBody(x);
                    F b = a::f;
                    F r = c ? a : b;
                    r.f(new X());
                }
                static void static0() {
                    F a = Cases::staticBody;
                    F b = a::f;
                    b.f(new X());
                }
                static void constructor() {
                    F a = Cell::new;
                    F b = a::f;
                    ((Cell) b.f(new X())).constructorBody();
                }
                static void captured1(Object v) {
                    F a = x -> captured1Body(v, x);
                    F b = a::f;
                    b.f(new Y());
                }
                static void boundInstance() {
                    Hold h = new Hold();
                    F a = h::boundBody;
                    F b = a::f;
                    b.f(new X());
                }
                static void unboundInner() {
                    U a = Hold::unboundInnerBody;
                    U b = a::u;
                    b.u(new Hold());
                }
                // captures nothing: passes the site's arguments but the first
                static void unboundOuter() {
                    F a = x -> unboundOuterBody(x);
                    H h = F::f;
                    h.h(a, new X());
                }
                static void nested() {
                    F a = x -> nestedBody(x);
                    F b = a::f;
                    F c = b::f;
                    c.f(new X());
                }
                // the second method reference is called with other arguments
                // than the site's: it stays chained
                static void levelTwo() {
                    F a = x -> levelTwoBody(x);
                    F b = a::f;
                    H h = F::f;
                    h.h(b, new X());
                }
                // two sources at one site on one receiver variable
                static void twoSources(boolean c) {
                    Hold k = new Hold();
                    F p = k::twoFirstBody;
                    F q = k::twoSecondBody;
                    F in = c ? p : q;
                    F r = in::f;
                    r.f(new X());
                    U s = Hold::twoThirdBody;
                    U t = Hold::twoFourthBody;
                    U both = c ? s : t;
                    U o = both::u;
                    o.u(new Hold());
                }
                static void cycle() {
                    F m1 = cycleA::f;
                    F m2 = cycleB::f;
                    cycleA = m2;
                    cycleB = m1;
                    cycleB = x -> cycleBody(x);
                    m1.f(new X());
                }
                static void selfCycle() {
                    F r = self::f;
                    self = r;
                    self = x -> selfBody(x);
                    r.f(new X());
                }
                static void lateReceiver() {
                    Hold h = lateHold;
                    F a = h::lateReceiverBody;
                    F b = a::f;
                    b.f(new X());
                    F fill = x -> fillHold(x);
                    late(late(late(fill))).f(new X());
                }
                static F late(F f) { return f; }
                static Object fillHold(Object x) { lateHold = new Hold(); return x; }
                static void lateLambda() {
                    F r = lateF::f;
                    F fill = x -> fillF(x);
                    r.f(new X());
                    late(late(late(fill))).f(new X());
                }
                static Object fillF(Object x) { lateF = y -> lateLambdaBody(y); return x; }
                static void zero() {
                    Runnable a = () -> zeroBody();
                    Runnable b = a::run;
                    b.run();
                }
                // two sites reach one source through two method references
                static void twoSites() {
                    F a = x -> twoSitesBody(x);
                    F b = a::f;
                    F r = b::f;
                    r.f(new X());
                    r.f(new Y());
                }
                // the pair is first made by the site itself, then met by the drain
                static void ownFirst(boolean c) {
                    Hold h = lateHold;
                    F a = h::ownFirstBody;
                    F b = a::f;
                    F r = c ? a : delayOwn(delayOwn(delayOwn(b)));
                    r.f(new X());
                    r.f(new Y());
                }
                static void drainFirst(boolean c) {
                    Hold h = lateHold;
                    F a = h::drainFirstBody;
                    F b = a::f;
                    F r = c ? b : delayDrain(delayDrain(delayDrain(a)));
                    r.f(new X());
                    r.f(new Y());
                }
                static F delayOwn(F f) { return f; }
                static F delayDrain(F f) { return f; }
                static Object twoSitesBody(Object x) { return x; }
                static Object bothBody(Object x) { return x; }
                static Object staticBody(Object x) { return x; }
                static Object captured1Body(Object v, Object x) { return v; }
                static Object unboundOuterBody(Object x) { return x; }
                static Object nestedBody(Object x) { return x; }
                static Object levelTwoBody(Object x) { return x; }
                static Object cycleBody(Object x) { return x; }
                static Object selfBody(Object x) { return x; }
                static Object lateLambdaBody(Object x) { return x; }
                static void zeroBody() {}
            }
            interface F { Object f(Object x); }
            interface H { Object h(F g, Object x); }
            interface U { Object u(Hold h); }
            class X {} class Y {}
            class Cell {
                final Object held;
                Cell(Object x) { held = x; }
                Object constructorBody() { return held; }
            }
            class Hold {
                Object boundBody(Object x) { return x; }
                Object unboundInnerBody() { return this; }
                Object twoFirstBody(Object x) { return x; }
                Object twoSecondBody(Object x) { return x; }
                Object twoThirdBody() { return this; }
                Object twoFourthBody() { return this; }
                Object lateReceiverBody(Object x) { return x; }
                Object ownFirstBody(Object x) { return x; }
                Object drainFirstBody(Object x) { return x; }
            }
            // one invokedynamic under the contexts of two receivers
            class Maker {
                void all(Object v) {
                    F a = bound(v);
                    F b = wrap(a);
                    b.f(new X());
                    wrap(b).f(new Y());
                    F c = this::makerBody;
                    wrap(c).f(v);
                }
                F bound(Object v) { return x -> pick(v, x); }
                F wrap(F f) { return f::f; }
                Object pick(Object v, Object x) { return v; }
                Object makerBody(Object x) { return x; }
            }
            class Other extends Maker {
                static Maker maker() { return new Other(); }
                Object pick(Object v, Object x) { return x; }
            }
            """;

    static final List<String> BODIES = List.of("bothBody", "staticBody",
            "constructorBody", "captured1Body", "boundBody", "unboundInnerBody",
            "unboundOuterBody", "nestedBody", "levelTwoBody", "twoFirstBody", "twoSecondBody",
            "twoThirdBody", "twoFourthBody", "cycleBody", "selfBody", "lateReceiverBody",
            "lateLambdaBody", "zeroBody", "makerBody", "pick", "twoSitesBody", "ownFirstBody",
            "drainFirstBody");

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        System.clearProperty(VERIFY);
        Probe.fault = Fault.NONE;
        Probe.reuse = false;
        Probe.verifierLimit = null;
        Probe.verifierLimitValue = 1;
        Probe.run = null;
        World.reset();
    }

    /**
     * @param facts        the methods, edges and points-to sets, as a set
     * @param edgeRows     the edges as stored, with duplicates
     * @param ownArgsCalls the calls that the option makes direct
     * @param chained      the chained sources
     * @param repeated     the calls of a pair of site and source that the
     *                     receiver variable already has
     */
    private record Run(Set<String> facts, List<String> edgeRows, long ownArgsCalls,
                       int chained, long repeated, List<Arrival> arrivals, Engaged engaged) {

        boolean reaches(String name) {
            return facts.stream().anyMatch(
                    line -> line.startsWith("method ") && line.contains(" " + name + "("));
        }

        long rows(String caller, String callee) {
            return edgeRows.stream()
                    .filter(line -> line.contains(" " + caller + "(") && line.contains(callee))
                    .count();
        }
    }

    /**
     * The state when new receivers arrive at a variable of type Hold that has
     * invocations.
     *
     * @param pairs        the invocations of the variable
     * @param ownArgsCalls the calls that the option has made direct
     * @param repeated     the calls of known pairs
     */
    private record Arrival(int pairs, long ownArgsCalls, long repeated) {
    }

    /**
     * What the options of the variants did.
     *
     * @param reusedDeltas the large new points-to sets that took the grouping
     *                     of an equal one
     * @param hubs         the call hubs created
     * @param deltaPacks   the cold pending deltas packed
     * @param setPacks     the cold sets packed
     */
    private record Engaged(long reusedDeltas, long hubs, long deltaPacks, long setPacks) {
    }

    private static Run solve(String classPath, String main, String options, boolean on) {
        Probe.run = null;
        Probe.reuse = options.contains(REUSE);
        Main.main("-cp", classPath, "-m", main, "-a", "pta=implicit-entries:false;only-app:true;"
                + "handle-invokedynamic:true;census:true;" + options.replace(REUSE, "")
                + "lambda-own-args-direct:" + on + ";"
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

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type", "2-obj"})
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void everyCaseKeepsItsFacts(String cs) throws IOException {
        compile("Cases", CASES);
        for (String variant : VARIANTS) {
            String options = "cs:" + cs + ";" + variant;
            Run off = solve("Cases", options, false);
            Run on = solve("Cases", options, true);
            assertEquals(off.facts(), on.facts(), options);
            assertEquals(List.of(), BODIES.stream().filter(b -> !on.reaches(b)).toList(),
                    "unreached bodies, " + options);
            assertEquals(0, off.ownArgsCalls(), options);
            assertTrue(on.ownArgsCalls() > 0, options);
            assertTrue(on.chained() < off.chained(), options);
            assertTrue(on.edgeRows().size() <= off.edgeRows().size(), options);
        }
    }

    /**
     * Where a site calls a lambda object itself and through a method
     * reference, the call graph stores one edge instead of two: the case in
     * which the solved export of the consumer has one row less.
     */
    @ParameterizedTest
    @ValueSource(strings = {"false", "true"})
    void theDirectCallAndTheOneThroughAReferenceAreOneEdge(String sharedEdges)
            throws IOException {
        compile("Cases", CASES);
        String options = "cs:ci;lambda-shared-edges:" + sharedEdges + ";";
        assertEquals(2, solve("Cases", options, false).rows("both", "lambda$both$"));
        assertEquals(1, solve("Cases", options, true).rows("both", "lambda$both$"));
    }

    /**
     * A method reference that captures none, or is called with other
     * arguments than the site's, makes chained calls also with the option.
     */
    @Test
    void otherArgumentsStayChained() throws IOException {
        compile("Cases", CASES);
        // the two sites of H: F::f on a, F::f on b and from there on a
        assertEquals(3, solve("Cases", "cs:ci;", true).chained());
    }

    /**
     * {@code r = r::run}, along one and two method references.
     */
    @ParameterizedTest
    @CsvSource({"ci, ''", "1-obj, ''", "1-call, ''", "1-type, ''",
            "ci, lambda-deterministic-order:true;", "ci, lambda-shared-edges:true;"})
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
        Run off = solve("Cycle", "cs:" + cs + ";" + extra, false);
        Run on = solve("Cycle", "cs:" + cs + ";" + extra, true);
        assertEquals(off.facts(), on.facts());
        assertTrue(on.reaches("body") && on.reaches("body2"));
        assertEquals(0, on.chained());
    }

    /**
     * A lambda object that captures two variables and whose target is the
     * functional method of the first: it passes the second one on, so its
     * call is not that of the site. javac makes no such lambda object.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type"})
    @Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void twoCapturedVariablesStayChained(String cs) throws IOException {
        Files.write(dir.resolve("Two.class"), twoCaptured());
        compile("TwoMain", """
                import java.util.function.*;
                public class TwoMain {
                    public static void main(String[] args) {
                        Function a = x -> body(x);
                        Two.make(a, new Passed()).get();
                    }
                    static Object body(Object x) { return x; }
                }
                class Passed {}
                """);
        Run off = solve("TwoMain", "cs:" + cs + ";", false);
        Run on = solve("TwoMain", "cs:" + cs + ";", true);
        assertEquals(off.facts(), on.facts());
        assertEquals(1, on.chained());
        assertEquals(0, on.ownArgsCalls());
        assertTrue(on.reaches("body"));
        assertTrue(on.facts().stream().anyMatch(line -> line.startsWith("pts ")
                && line.contains(" body(") && line.contains("new Passed")),
                "the second captured variable reaches the body");
    }

    /**
     * @return class Two: {@code static Supplier make(Function f, Object v)}
     * returns the lambda object of {@code f.apply(v)} made by an
     * invokedynamic of Function.apply that captures both.
     */
    static byte[] twoCaptured() {
        ClassWriter writer = new ClassWriter(ClassWriter.COMPUTE_MAXS);
        writer.visit(Opcodes.V1_8, Opcodes.ACC_PUBLIC, "Two", null, "java/lang/Object", null);
        String descriptor = "(Ljava/util/function/Function;Ljava/lang/Object;)"
                + "Ljava/util/function/Supplier;";
        MethodVisitor make = writer.visitMethod(Opcodes.ACC_PUBLIC | Opcodes.ACC_STATIC,
                "make", descriptor, null, null);
        make.visitCode();
        make.visitVarInsn(Opcodes.ALOAD, 0);
        make.visitVarInsn(Opcodes.ALOAD, 1);
        Type supplied = Type.getMethodType("()Ljava/lang/Object;");
        make.visitInvokeDynamicInsn("get", descriptor,
                new Handle(Opcodes.H_INVOKESTATIC, "java/lang/invoke/LambdaMetafactory",
                        "metafactory", "(Ljava/lang/invoke/MethodHandles$Lookup;"
                        + "Ljava/lang/String;Ljava/lang/invoke/MethodType;"
                        + "Ljava/lang/invoke/MethodType;Ljava/lang/invoke/MethodHandle;"
                        + "Ljava/lang/invoke/MethodType;)Ljava/lang/invoke/CallSite;", false),
                supplied,
                new Handle(Opcodes.H_INVOKEINTERFACE, "java/util/function/Function", "apply",
                        "(Ljava/lang/Object;)Ljava/lang/Object;", true),
                supplied);
        make.visitInsn(Opcodes.ARETURN);
        make.visitMaxs(0, 0);
        make.visitEnd();
        writer.visitEnd();
        return writer.toByteArray();
    }

    /**
     * A site without arguments reaches a lambda object whose target takes
     * its receiver from them: no call. The interface gets its second method
     * after the lambda is compiled, as javac makes no such lambda object.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type"})
    void aTargetWithoutAReceiverIsNotCalled(String cs) throws IOException {
        compile("Z", "public interface Z { void run(Idle h); }\nclass Idle { void idle() {} }\n");
        compile("ZMake", "public class ZMake { static Z make() { return Idle::idle; } }\n");
        compile("Z", "public interface Z { void run(Idle h); void run(); }\n"
                + "class Idle { void idle() {} }\n");
        compile("ZMain", "public class ZMain { public static void main(String[] args) {\n"
                + "Z z = ZMake.make(); Runnable r = z::run; r.run(); } }\n");
        Run off = solve("ZMain", "cs:" + cs + ";", false);
        Run on = solve("ZMain", "cs:" + cs + ";", true);
        assertEquals(off.facts(), on.facts());
        assertFalse(on.reaches("idle"));
    }

    /**
     * A site that passes an argument too many makes no call through the
     * method reference, so the receiver of the inner target does not reach
     * its this variable.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type"})
    void aSiteThatPassesMoreArgumentsCallsNothing(String cs) throws IOException {
        compile("W", "public interface W { Object f(Object x); }\n");
        compile("WMake", "public class WMake {\n"
                + "static W bound(Target t) { return t::target; }\n"
                + "static W wrap(W w) { return w::f; } }\n"
                + "class Target { Object target(Object x) { return x; } }\n");
        compile("W", "public interface W { Object f(Object x); Object f(Object x, Object y); }\n");
        compile("WMain", "public class WMain { public static void main(String[] args) {\n"
                + "WMake.wrap(WMake.bound(new Target())).f(new Object(), new Object()); } }\n");
        Run off = solve("WMain", "cs:" + cs + ";", false);
        Run on = solve("WMain", "cs:" + cs + ";", true);
        assertEquals(off.facts(), on.facts());
        assertFalse(on.reaches("target"));
        // the variables of target; a lambda object's text names it as well
        assertEquals(List.of(), on.facts().stream()
                .filter(line -> line.startsWith("pts ")
                        && line.contains(" target(java.lang.Object)>/")).toList());
    }

    /**
     * A lambda object of another functional method is not called.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type"})
    void aLambdaObjectOfAnotherNameIsNotCalled(String cs) throws IOException {
        compile("V", "public interface V { Object f(Object x); }\n");
        compile("K", "public interface K { Object g(Object x); }\n");
        compile("KMake", "public class KMake { static K make() { return x -> x; } }\n");
        compile("K", "public interface K extends V { Object g(Object x); }\n");
        compile("KMain", "public class KMain { public static void main(String[] args) {\n"
                + "V v = KMake.make(); V r = v::f; r.f(new Object()); } }\n");
        Run off = solve("KMain", "cs:" + cs + ";", false);
        Run on = solve("KMain", "cs:" + cs + ";", true);
        assertEquals(off.facts(), on.facts());
        assertFalse(on.reaches("lambda$make$0"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type"})
    @Timeout(value = 900, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void everyRandomProgramKeepsItsFacts(String cs) throws IOException {
        long calls = 0;
        for (int seed = 0; seed < SEEDS; ++seed) {
            String main = "Random" + seed;
            compile(main, RandomLambdaProgram.source(main, seed));
            Run off = solve(main, "cs:" + cs + ";", false);
            for (String variant : VARIANTS) {
                if (variant.contains("heap-context")) {
                    // changes the contexts of the facts
                    continue;
                }
                Run on = solve(main, "cs:" + cs + ";" + variant, true);
                assertEquals(off.facts(), on.facts(), main + " " + cs + " " + variant);
                calls += on.ownArgsCalls();
            }
        }
        assertTrue(calls > 0, "no own-arguments call");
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
        for (String cs : List.of("ci", "1-obj", "1-call", "1-type")) {
            for (String edges : List.of("", "lambda-shared-edges:true;")) {
                String options = "cs:" + cs + ";" + edges;
                Run off = solve("src/test/resources/pta/lambda", main, options, false);
                Run on = solve("src/test/resources/pta/lambda", main, options, true);
                assertEquals(off.facts(), on.facts(), main + " " + options);
            }
        }
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type", "2-obj"})
    void theReleaseKeepsTheFacts(String cs) throws IOException {
        compile("Cases", CASES);
        Run off = solve("Cases", "cs:" + cs + ";", false);
        Run kept = solve("Cases", "cs:" + cs + ";", true);
        assertEquals(off.facts(), kept.facts());
        for (String graph : List.of("false", "true")) {
            String options = "cs:" + cs + ";release-solver-state:true;"
                    + "release-pointer-flow-graph:" + graph + ";";
            Run released = solve("Cases", options, true);
            assertEquals(kept.facts(), released.facts(), options);
            assertEquals(0, released.chained(), options);
            assertEquals(off.facts(), solve("Cases", options, false).facts(), options);
            Verified verified = verify("Cases", options);
            assertEquals(kept.facts(), verified.run().facts(), options);
            assertTrue(count(verified.output(), "skippedCallChecks") > 0, options);
        }
    }

    /**
     * The pair of the site and the source of {@code a} is made by the site's
     * own call and met by the drain, in either order, while the receivers
     * arrive later; the second site needs a pair of its own.
     */
    @ParameterizedTest
    @CsvSource({"ci, true", "ci, false", "1-obj, true", "1-obj, false", "1-call, true",
            "1-call, false", "1-type, true", "1-type, false"})
    @Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theOwnCallAndTheDrainMeetInBothOrders(String cs, boolean ownFirst) throws IOException {
        compileOrder(ownFirst);
        for (String variant : VARIANTS) {
            String options = "cs:" + cs + ";" + variant;
            Run off = solve("Order", options, false);
            Verified on = verify("Order", options);
            assertEquals(off.facts(), on.run().facts(), options);
            assertTrue(on.run().reaches("body"), options);
            long skipped = count(on.output(), "skippedCallChecks");
            // the later of the two calls of each site finds the pair
            assertEquals(ownFirst ? 2 : 0, skipped, options);
            assertEquals(ownFirst ? 0 : 2, on.run().repeated(), options);
            // both calls of both sites are made when the receivers arrive
            assertEquals(List.of(new Arrival(2, 2, ownFirst ? 0 : 2)), on.run().arrivals(),
                    options);
        }
    }

    /**
     * More skipped calls than the verify mode keeps: its verdict on them is
     * INCOMPLETE, and the one on the other checks stays OK.
     */
    @ParameterizedTest
    @ValueSource(ints = {0, 1})
    void theVerifyModeTellsThatItIsIncomplete(int max) throws IOException {
        compileOrder(true);
        Probe.verifierLimit = "maxSkippedCalls";
        Probe.verifierLimitValue = max;
        Verified on = verify("Order", "cs:ci;");
        assertEquals(2 - max, count(on.output(), "skippedCallsUnchecked"));
        assertEquals(List.of("skippedCalls=INCOMPLETE"), finishVerdicts(on.output()));
    }

    @Test
    void theVerifyModeTellsThatItIsComplete() throws IOException {
        compileOrder(true);
        Verified on = verify("Order", "cs:ci;");
        assertEquals(List.of("skippedCalls=OK"), finishVerdicts(on.output()));
    }

    /**
     * With a time limit the solver may stop with a work list, so nothing is
     * checked against its state and no line says OK.
     */
    @Test
    void theVerifyModeIsPartialWithATimeLimit() throws IOException {
        compileOrder(true);
        Verified on = verify("Order", "cs:ci;time-limit:600;");
        assertTrue(on.output().contains("lambda verify finish PARTIAL "));
        assertFalse(on.output().contains(" OK "));
        assertTrue(on.output().contains(" skippedCallChecks=0 "));
        assertEquals(List.of("skippedCalls=UNCHECKED"), finishVerdicts(on.output()));
    }

    /**
     * @return the last item of each finish line
     */
    private static List<String> finishVerdicts(String text) {
        return text.lines().filter(line -> line.contains("lambda verify finish "))
                .map(line -> line.substring(line.lastIndexOf(' ') + 1)).toList();
    }

    /**
     * The verify mode checks the required pairs one by one: nothing is lost.
     */
    @Test
    void theVerifyModeAcceptsSmallBatches() throws IOException {
        compile("Cases", CASES);
        Probe.verifierLimit = "maxRequiredPairs";
        assertTrue(count(verify("Cases", "cs:1-obj;").output(), "skippedCallChecks") > 0);
    }

    private void compileOrder(boolean ownFirst) throws IOException {
        compile("Order", """
                public class Order {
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
                """.formatted(ownFirst ? "a" : "b", ownFirst ? "b" : "a"));
    }

    /**
     * A program in which the options of the variant with {@link #REUSE} do
     * something: equal large new points-to sets of the receivers of two
     * method references, a plain call site of three callees, large sets that
     * the windows let go.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-call"})
    @Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theReuseHubsAndPacksEngage(String cs) throws IOException {
        compile("Engage", engageSource());
        String options = "cs:" + cs + ";" + REUSE + "lambda-shared-edges:true;"
                + "lambda-deterministic-order:true;share-points-to-sets:true;pack-cold-sets:1;"
                + "pack-cold-deltas:1;call-hubs:true;";
        Run off = solve("Engage", options, false);
        Run on = solve("Engage", options, true);
        assertEquals(off.facts(), on.facts());
        assertTrue(on.reaches("body"));
        Engaged engaged = on.engaged();
        assertTrue(engaged.reusedDeltas() > 0 && engaged.hubs() > 0
                && engaged.deltaPacks() > 0 && engaged.setPacks() > 0, engaged.toString());
        assertTrue(on.ownArgsCalls() > 0);
    }

    /**
     * @return the source text of class Engage
     */
    static String engageSource() {
        StringBuilder s = new StringBuilder("public class Engage {\n");
        for (int i = 0; i <= 20; ++i) {
            s.append("static Hold s").append(i).append(";\n");
        }
        s.append("static Shape shape;\npublic static void main(String[] args) {\n");
        for (int field = 0; field < 4; ++field) {
            s.append("fill").append(field).append("();\n");
        }
        s.append("F a = s20::body; F ra = a::f; ra.f(new X());\n"
                + "F b = s20::body; F rb = b::f; rb.f(new X());\n"
                + "shape = new A(); shape = new B(); shape = new C();\n"
                + "Shape p = shape; p.id(new X());\n}\n");
        for (int field = 0; field < 4; ++field) {
            s.append("static Object z").append(field).append(";\nstatic void fill")
                    .append(field).append("() {\n");
            for (int i = 0; i < 240; ++i) {
                // in turns, so that a pending set leaves a window of one
                s.append(field == 0 ? "s0 = new Hold();" : "").append('z').append(field)
                        .append(" = new X();\n");
            }
            s.append("}\n");
        }
        s.append("static { ");
        for (int i = 1; i <= 20; ++i) {
            s.append('s').append(i).append(" = s").append(i - 1).append("; ");
        }
        s.append("}\n}\ninterface F { Object f(Object x); }\nclass X {}\n"
                + "class Hold { Object body(Object x) { return x; } }\n"
                + "interface Shape { Object id(Object x); }\n");
        for (String name : List.of("A", "B", "C")) {
            s.append("class ").append(name).append(
                    " implements Shape { public Object id(Object x) { return x; } }\n");
        }
        return s.toString();
    }

    @Test
    void theInteractiveTaintModeIsRefused() throws IOException {
        compile("Cases", CASES);
        Throwable thrown = assertThrows(Throwable.class,
                () -> solve("Cases", "cs:ci;taint-interactive-mode:true;", true));
        assertCause(thrown, "lambda-own-args-direct", "taint-interactive-mode");
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call", "1-type"})
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theVerifyModeAcceptsEveryCase(String cs) throws IOException {
        compile("Cases", CASES);
        for (String variant : VARIANTS) {
            String options = "cs:" + cs + ";" + variant;
            Run off = solve("Cases", options, false);
            Verified on = verify("Cases", options);
            assertEquals(off.facts(), on.run().facts(), options);
            String text = on.output();
            assertTrue(count(text, "ownArgsChecks") > 0, options);
            assertTrue(count(text, "skippedCallChecks") > 0, options);
            assertTrue(count(text, "receiverCallChecks") > 0, options);
            assertEquals(0, count(text, "skippedCallsUnchecked"), options);
        }
    }

    private record Verified(Run run, String output) {
    }

    /**
     * @return the run with the option on under the verify mode.
     */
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

    private static long count(String text, String name) {
        Matcher m = Pattern.compile("lambda verify finish OK .*" + name + "=(\\d+)").matcher(text);
        assertTrue(m.find(), "no finish line with " + name);
        return Long.parseLong(m.group(1));
    }

    /**
     * No fixture of this test has a cycle, which a fault would not end.
     */
    @ParameterizedTest
    @CsvSource({
            "NEVER_KNOWN, lambda receiver call of",
            "LOST_STATIC_CALLS, lambda receiver call of",
            "ALWAYS_KNOWN, missing",
            "SITE_IGNORED, missing in the invocations of",
            "LOST_PAIRS, lambda receiver call of",
            "CALL_SITE_IGNORED, lambda receiver call of",
            "STORED_NOT_CALLED, lambda receiver call of",
            "FEWER_ARGUMENTS, passes other arguments than the call site's",
            "OTHER_ARGUMENTS, passes other arguments than the call site's"})
    @Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theVerifyModeFails(Fault fault, String text) throws IOException {
        compile("Straight", """
                public class Straight {
                    public static void main(String[] args) {
                        F s = Straight::body;
                        F t = s::f;
                        t.f(new X());
                        // two sources on one receiver variable: the second
                        // call finds the invocations of the first
                        U p = Hold::first;
                        U q = Hold::second;
                        U in = args.length > 0 ? p : q;
                        U r = in::u;
                        r.u(new Hold());
                        chain();
                    }
                    // two sites that reach one source
                    static void chain() {
                        F a = x -> body(x);
                        F b = a::f;
                        F r = b::f;
                        r.f(new X());
                        r.f(new Y());
                    }
                    static Object body(Object x) { return x; }
                }
                interface F { Object f(Object x); }
                interface U { Object u(Hold h); }
                class X {}
                class Y {}
                class Hold {
                    Object first(){ return this; }
                    Object second() { return this; }
                }
                """);
        assertVerifyFails("Straight", fault, text);
    }

    private void assertVerifyFails(String main, Fault fault, String text) {
        System.setProperty(VERIFY, "true");
        Probe.fault = fault;
        Throwable thrown = assertThrows(Throwable.class, () -> solve(main, "cs:ci;", true));
        assertCause(thrown, "lambda verify", text);
    }

    /**
     * The only drained call is that of a constructor, directly or (passing
     * other arguments than the site's) chained.
     */
    @ParameterizedTest
    @ValueSource(strings = {"F b = a::f; b.f(new X());", "H h = F::f; h.h(a, new X());"})
    @Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theVerifyModeMissesAConstructor(String call) throws IOException {
        compile("Made", "public class Made { public static void main(String[] args) {\n"
                + "F a = Made::new; " + call + " }\n Made() {}\n Made(Object x) {} }\n"
                + "interface F { Object f(Object x); }\n"
                + "interface H { Object h(F g, Object x); }\nclass X {}\n");
        Run off = solve("Made", "cs:ci;", false);
        assertEquals(off.facts(), verify("Made", "cs:ci;").run().facts());
        assertVerifyFails("Made", Fault.STORED_NOT_CALLED, "lambda receiver call of");
    }

    /**
     * Two method references of one target and receiver variable at one site:
     * the pair of the second is stored but not called, and the edge of the
     * first hides that from (site, callee).
     */
    @Test
    @Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    void theVerifyModeTellsTheSourcesApart() throws IOException {
        compile("Same", """
                public class Same {
                    public static void main(String[] args) {
                        Hold h = new Hold();
                        F a = h::body;
                        F b = h::body;
                        F in = args.length > 0 ? a : b;
                        F r = in::f;
                        r.f(new X());
                    }
                }
                interface F { Object f(Object x); }
                class X {}
                class Hold { Object body(Object x) { return x; } }
                """);
        Run off = solve("Same", "cs:ci;", false);
        assertEquals(off.facts(), verify("Same", "cs:ci;").run().facts());
        assertVerifyFails("Same", Fault.PAIR_NOT_CALLED, "edge of source");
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
         * The invocations of a receiver variable never hold a pair.
         */
        NEVER_KNOWN,
        /**
         * The invocations of a receiver variable hold every pair.
         */
        ALWAYS_KNOWN,
        /**
         * The calls of targets that are no instance methods are dropped.
         */
        LOST_STATIC_CALLS,
        /**
         * The invocations of a receiver variable hold a pair if they hold
         * one of its source, at any site.
         */
        SITE_IGNORED,
        /**
         * The invocations of a variable of type Hold lose every pair but
         * answer that they hold it once it was added.
         */
        LOST_PAIRS,
        /**
         * The calls hold a pair if they hold one of its source, at any site.
         */
        CALL_SITE_IGNORED,
        /**
         * The calls store a pair but answer that they had it.
         */
        STORED_NOT_CALLED,
        /**
         * The invocations of a receiver variable that hold a pair of another
         * source at the site store the pair when they are asked for it.
         */
        PAIR_NOT_CALLED,
        /**
         * The verify mode is asked for fewer arguments than the site's.
         */
        FEWER_ARGUMENTS,
        /**
         * The verify mode is asked for as many arguments as the site's, which
         * are other variables.
         */
        OTHER_ARGUMENTS
    }

    /**
     * Injects {@link #fault} and takes the facts of the solve.
     */
    public static class Probe implements Plugin {

        private static Fault fault = Fault.NONE;

        private static boolean reuse;

        /**
         * The field of the verifier to set to
         * {@link #verifierLimitValue}, or null.
         */
        private static @Nullable String verifierLimit;

        private static int verifierLimitValue = 1;

        private static @Nullable Run run;

        private final List<Arrival> arrivals = new ArrayList<>();

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            if (reuse) {
                for (String name : List.of("eventEdgesMinInvocations", "thisVarsMinCallees",
                        "deltaGroupsMinObjects")) {
                    set(name, 1);
                }
            }
            if (verifierLimit != null) {
                set(get(lambdaAnalysis(), "verifier"), verifierLimit, verifierLimitValue);
            }
            switch (fault) {
                case CALL_SITE_IGNORED -> set("chainedCalls", new ChainedCalls() {

                    private final Set<LambdaSource> sources = Sets.newSet();

                    @Override
                    boolean add(CSCallSite csCallSite, LambdaSource source) {
                        return sources.add(source);
                    }

                    @Override
                    boolean contains(CSCallSite csCallSite, LambdaSource source) {
                        return sources.contains(source);
                    }
                });
                case STORED_NOT_CALLED -> set("chainedCalls", new ChainedCalls() {
                    @Override
                    boolean add(CSCallSite csCallSite, LambdaSource source) {
                        super.add(csCallSite, source);
                        return false;
                    }
                });
                case PAIR_NOT_CALLED -> storeAskedPairs();
                case SITE_IGNORED -> ignoreSites();
                case LOST_PAIRS -> losePairs();
                case NEVER_KNOWN -> setInfos(false);
                case ALWAYS_KNOWN -> setInfos(true);
                case LOST_STATIC_CALLS -> set("chainedCalls", new ChainedCalls() {
                    @Override
                    boolean add(CSCallSite csCallSite, LambdaSource source) {
                        return false;
                    }
                });
                default -> {
                }
            }
        }

        private void setInfos(boolean known) {
            Function<CSVar, InstanceInvoInfos> infos = v -> new InstanceInvoInfos() {
                @Override
                boolean contains(CSCallSite csCallSite, LambdaSource source) {
                    return known;
                }
            };
            set("newInvoInfos", infos);
        }

        private void ignoreSites() {
            Function<CSVar, InstanceInvoInfos> infos = v -> new InstanceInvoInfos() {
                @Override
                boolean contains(CSCallSite csCallSite, LambdaSource source) {
                    Set<LambdaSource> sources = Sets.newSet();
                    forEach((site, s) -> sources.add(s));
                    return sources.contains(source);
                }
            };
            set("newInvoInfos", infos);
        }

        private void losePairs() {
            Function<CSVar, InstanceInvoInfos> infos = v -> {
                if (!v.getVar().getType().getName().equals("Hold")) {
                    return new InstanceInvoInfos();
                }
                return new InstanceInvoInfos() {

                    private final Set<List<Object>> lost = Sets.newSet();

                    @Override
                    boolean add(CSCallSite csCallSite, LambdaSource source) {
                        return lost.add(List.of(csCallSite, source));
                    }

                    @Override
                    boolean contains(CSCallSite csCallSite, LambdaSource source) {
                        return lost.contains(List.of(csCallSite, source));
                    }
                };
            };
            set("newInvoInfos", infos);
        }

        private void storeAskedPairs() {
            Function<CSVar, InstanceInvoInfos> infos = v -> new InstanceInvoInfos() {
                @Override
                boolean contains(CSCallSite csCallSite, LambdaSource source) {
                    if (super.contains(csCallSite, source)) {
                        return true;
                    }
                    Set<CSCallSite> sites = Sets.newSet();
                    forEach((site, s) -> sites.add(site));
                    return sites.contains(csCallSite) && add(csCallSite, source);
                }
            };
            set("newInvoInfos", infos);
        }

        private void set(String name, Object value) {
            set(lambdaAnalysis(), name, value);
        }

        private static void set(@Nullable Object owner, String name, Object value) {
            try {
                field(Objects.requireNonNull(owner).getClass(), name).set(owner, value);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(name, e);
            }
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            if (csVar.getVar().getType().getName().equals("Hold")) {
                LambdaAnalysis lambda = lambdaAnalysis();
                Map<?, ?> invoInfos = (Map<?, ?>) Objects.requireNonNull(
                        get(lambda, "invoInfos"));
                LambdaCounters counters = (LambdaCounters) Objects.requireNonNull(
                        get(lambda, "counters"));
                if (invoInfos.get(csVar) instanceof InstanceInvoInfos infos) {
                    arrivals.add(new Arrival(infos.size(), counters.ownArgsCalls(),
                            counters.repeatedSiteSourceCalls()));
                }
            }
        }

        @Override
        public void onPhaseFinish() {
            if (fault == Fault.OTHER_ARGUMENTS || fault == Fault.FEWER_ARGUMENTS) {
                checkOtherArguments();
            }
        }

        private void checkOtherArguments() {
            CSCallSite site = solver.getCallGraph().edges()
                    .map(Edge::getCallSite)
                    .filter(s -> s.getCallSite().getInvokeExp().getArgCount() > 0)
                    .findFirst()
                    .orElseThrow();
            List<CSVar> args = fault == Fault.FEWER_ARGUMENTS ? List.of() : otherArguments(site);
            try {
                Object verifier = Objects.requireNonNull(get(lambdaAnalysis(), "verifier"));
                Method check = verifier.getClass().getDeclaredMethod("checkOwnArgs",
                        CSCallSite.class, LambdaSource.class, List.class);
                check.setAccessible(true);
                check.invoke(verifier, site, null, args);
            } catch (InvocationTargetException e) {
                throw new IllegalStateException(e.getCause());
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }

        /**
         * @return as many variables as {@code site} has arguments, none of
         * them an argument.
         */
        private List<CSVar> otherArguments(CSCallSite site) {
            List<Var> own = site.getCallSite().getInvokeExp().getArgs();
            Var other = site.getCallSite().getContainer().getIR().getVars().stream()
                    .filter(v -> !own.contains(v))
                    .findFirst()
                    .orElseThrow();
            return Collections.nCopies(own.size(),
                    solver.getCSManager().getCSVar(site.getContext(), other));
        }

        @Override
        public void onFinish() {
            Set<String> facts = new TreeSet<>();
            solver.getCSManager().pointers().forEach(p -> {
                Set<String> objects = p.objects().map(Object::toString)
                        .collect(Collectors.toCollection(TreeSet::new));
                if (!objects.isEmpty()) {
                    facts.add("pts " + p + " = " + objects);
                }
            });
            List<String> edgeRows = solver.getCallGraph().edges()
                    .map(Probe::edgeText)
                    .sorted()
                    .toList();
            facts.addAll(edgeRows);
            solver.getCallGraph().reachableMethods().forEach(m -> facts.add("method " + m));
            LambdaAnalysis lambda = lambdaAnalysis();
            LambdaCounters counters = Objects.requireNonNull(
                    (LambdaCounters) get(lambda, "counters"));
            ChainedSources sources = Objects.requireNonNull(
                    (ChainedSources) get(lambda, "chainedSources"));
            run = new Run(facts, edgeRows, counters.ownArgsCalls(), sources.size(),
                    counters.repeatedSiteSourceCalls(), List.copyOf(arrivals),
                    new Engaged(counters.deltaGroupingsReused(), hubs(),
                            number(get(solver, "workList"), "coldPacks"),
                            number(get(solver, "interner"), "solePacks")));
        }

        private long hubs() {
            return (long) Objects.requireNonNull(get(solver, "hubsCreated"));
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

        private static String edgeText(Edge<CSCallSite, CSMethod> edge) {
            return "edge " + edge.getKind() + ' ' + edge.getCallSite() + " -> " + edge.getCallee();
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
