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
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.Handle;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import pascal.taie.Main;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.CallBlockProbe;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.CompositePlugin;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;

import javax.tools.ToolProvider;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.io.UncheckedIOException;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Objects;
import java.util.Random;
import java.util.Set;
import java.util.regex.Pattern;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertIterableEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * An event of {@link LambdaAnalysis} that queues each edge once
 * ({@link LambdaEventEdges}), keeps the this variables of its groupings and
 * takes the grouping of an equal new points-to set
 * ({@link LambdaDeltaGroups}) adds the same facts in the same order as one
 * that does none of these: the same methods, edges, points-to sets and
 * pointer flow edges, with the same pointer and object indexes and the same
 * work list counters. Only the polls of the edges not queued are missing.
 */
class LambdaEventReuseTest {

    /** The fields of {@link LambdaAnalysis} that turn the three off. */
    private static final List<String> THRESHOLDS = List.of(
            "eventEdgesMinInvocations", "thisVarsMinCallees", "deltaGroupsMinObjects");

    private static final String OPTIONS = "implicit-entries:false;only-app:true;"
            + "handle-invokedynamic:true;census:true;lambda-deterministic-order:true;";

    private static final String VERIFY = "spd.lambda.verify";

    private static final Handle METAFACTORY = new Handle(Opcodes.H_INVOKESTATIC,
            "java/lang/invoke/LambdaMetafactory", "metafactory",
            "(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;"
                    + "Ljava/lang/invoke/MethodType;Ljava/lang/invoke/MethodType;"
                    + "Ljava/lang/invoke/MethodHandle;Ljava/lang/invoke/MethodType;)"
                    + "Ljava/lang/invoke/CallSite;", false);

    /** The options of the client run. */
    private static final String CLIENT = "lambda-shared-edges:true;"
            + "lambda-skip-repeated-call:true;share-points-to-sets:true;";

    @TempDir
    private Path dir;

    /**
     * @param iterations the polls of the solve
     */
    private record Run(List<String> events, String workList, List<String> outEdges,
                       long iterations, LambdaCounters counters) {
    }

    private Run solve(String main, String options, int[] thresholds) {
        Probe.thresholds = thresholds;
        Probe.run = null;
        Main.main("-cp", dir.toString(), "-m", main, "-a", "pta=" + OPTIONS + options
                + "plugins:[" + Probe.class.getName() + "];");
        Run run = Probe.run;
        Probe.run = null;
        assertNotNull(run, "the probe took no run");
        return run;
    }

    private static int[] all(int threshold) {
        return new int[]{threshold, threshold, threshold};
    }

    private static int[] only(int which) {
        int[] thresholds = all(Integer.MAX_VALUE);
        thresholds[which] = 1;
        return thresholds;
    }

    /**
     * Asserts that {@code now} equals {@code old}, the run that reuses
     * nothing, but for the polls of the edges it did not queue.
     */
    private static void assertSame(Run old, Run now, String label) {
        assertIterableEquals(old.events(), now.events(), label);
        assertIterableEquals(old.outEdges(), now.outEdges(), label);
        assertEquals(old.workList(), now.workList(), label);
        assertEquals(0, old.counters().edgesRepeatedInEvent(), label);
        assertEquals(0, old.counters().thisUpdatesAgain(), label);
        assertEquals(0, old.counters().largeDeltas(), label);
        assertEquals(old.counters().edgesOffered(), now.counters().edgesOffered(), label);
        assertEquals(old.counters().thisUpdates(), now.counters().thisUpdates(), label);
        assertEquals(old.counters().edgesNew(), now.counters().edgesNew(), label);
        long notQueued = old.counters().edgesHanded() - now.counters().edgesHanded();
        assertEquals(notQueued, old.iterations() - now.iterations(), label);
        long redundant = old.counters().redundantEdges(LambdaCounters.PATH_SHARED)
                - now.counters().redundantEdges(LambdaCounters.PATH_SHARED);
        assertEquals(now.counters().edgesRepeatedInEvent(), notQueued + redundant, label);
    }

    /**
     * @return the run that reuses with the smallest thresholds, which equals
     * the one that reuses nothing
     */
    private Run assertReuseKeeps(String main, String options, String label) {
        Run old = solve(main, options, all(Integer.MAX_VALUE));
        Run now = solve(main, options, all(1));
        assertSame(old, now, label);
        return now;
    }

    private void compile(String name, String source) throws IOException {
        compile(name, source, "-g:source,lines");
    }

    private void compile(String name, String source, String debug) throws IOException {
        Path file = dir.resolve(name + ".java");
        Files.writeString(file, source);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", debug, "--release", "8", "-cp", dir.toString(),
                "-d", dir.toString(), file.toString()));
    }

    /**
     * Random programs: several lambda objects at each site, several target
     * references that reach one callee, chained references with the
     * arguments of the site and with others, captured receivers and
     * variables, and callees that make new receivers.
     */
    @ParameterizedTest
    @ValueSource(strings = {
            "cs:ci;" + CLIENT,
            "cs:1-obj;" + CLIENT + "lambda-shared-receiver-groups:true;pack-cold-deltas:1;",
            "cs:2-obj;" + CLIENT + "pack-cold-deltas:3;pack-cold-sets:1;"
                    + "call-batching:batched;call-hubs:true;",
            "cs:1-type;lambda-shared-edges:true;pack-cold-deltas:2;pack-pending-deltas:false;",
            "cs:1-obj;lambda-shared-edges:false;share-points-to-sets:true;",
            "cs:1-call;" + CLIENT})
    void randomProgramsKeepFactsAndOrder(String options) throws IOException {
        long repeated = 0;
        long again = 0;
        long spared = 0;
        long reused = 0;
        int seeds = options.contains("2-obj") ? 2 : 5;
        for (int seed = 0; seed < seeds; ++seed) {
            String main = "R" + seed;
            compile(main, RandomProgram.make(main, new Random(seed * 31L + 5)));
            Run old = solve(main, options, all(Integer.MAX_VALUE));
            String label = main + " " + options;
            assertFalse(old.events().isEmpty(), label);
            assertSame(old, solve(main, options, all(Integer.MAX_VALUE)), "repeat of " + label);
            Run now = solve(main, options, all(1));
            assertSame(old, now, label);
            repeated += now.counters().edgesRepeatedInEvent();
            again += now.counters().thisUpdatesAgain();
            spared += now.counters().thisUpdatesSpared();
            reused += now.counters().deltaGroupingsReused();
        }
        System.out.println("[event-reuse] " + options + " edges repeated " + repeated
                + ", this updates again " + again + " spared " + spared
                + ", groupings reused " + reused);
        boolean sharedGrouping = !options.contains("1-call");
        assertEquals(sharedGrouping && !options.contains("shared-edges:false"), repeated > 0);
        assertEquals(sharedGrouping, again > 0);
        assertTrue(reused > 0);
    }

    /**
     * Two lambdas of one shape that capture different variables and have one
     * target (javac merges their equal bodies when it writes no debug
     * information), called at one site: a later receiver of a subclass with
     * a private method of the target's name gives a new callee, to which the
     * second, whose edge repeats the first's, passes its variable too.
     */
    @Test
    void repeatedEdgesPassTheirCapturedVariables() throws IOException {
        compile("Cap", """
                import java.util.function.*;
                public class Cap {
                    static Object site(Function f) { return f.apply(new Object()); }
                    static void later() { new CapB().m(new String(), new String()); }
                    public static void main(String[] args) {
                        new CapA().m(new Integer(1), new Long(2));
                    }
                }
                class CapA {
                    Object m(Object a, Object b) {
                        Function f = y -> use(a, y);
                        Function g = y -> use(b, y);
                        Cap.site(f);
                        return Cap.site(g);
                    }
                    Object use(Object a, Object y) { Cap.later(); return a; }
                }
                class CapB extends CapA {
                    Object m(Object a, Object b) {
                        super.m(a, b);
                        Function f = y -> keep(b, y);
                        return Cap.site(f);
                    }
                    Object keep(Object a, Object y) { return y; }
                }
                """, "-g:none");
        Run now = assertReuseKeeps("Cap", "cs:ci;" + CLIENT, "captured");
        assertTrue(now.counters().edgesRepeatedInEvent() > 0, "no repeated edge");
    }

    /**
     * The same with a receiver variable of any kind, which holds many objects
     * under every context (the one javac captures before others is this,
     * which holds one under an object context): two method references, each
     * capturing one more variable of its own, of one target, made in two
     * contexts and called at one site, plainly or through a method reference
     * (chained). Later receivers of subclasses give new callees.
     */
    @ParameterizedTest
    @ValueSource(strings = {
            "plain cs:ci;", "chained cs:ci;", "plain cs:1-obj;", "chained cs:1-obj;",
            "plain cs:2-obj;", "chained cs:2-obj;", "plain cs:1-type;", "chained cs:1-type;",
            "plain cs:1-obj;advanced:collection;", "chained cs:1-obj;advanced:collection;"})
    void capturedVariablesOfAnyReceiver(String program) throws IOException {
        compileAny();
        String main = program.startsWith("plain") ? "AnyPlain" : "AnyChained";
        String options = program.substring(program.indexOf(' ') + 1) + CLIENT;
        Run now = assertReuseKeeps(main, options, program);
        assertTrue(now.counters().edgesRepeatedInEvent() > 0, "no repeated edge: " + program);
    }

    /**
     * Two references to one method called with an argument too many: the
     * grouping is walked twice and no edge is offered, but the receivers
     * reach the callees' this variables.
     */
    @Test
    void calleesTheArgumentsDoNotFit() throws IOException {
        compileAny();
        for (String cs : List.of("cs:ci;", "cs:1-obj;")) {
            Run now = assertReuseKeeps("AnyMisfit", cs + CLIENT, cs);
            assertTrue(now.counters().thisUpdatesAgain() > 1, "this updates again " + cs);
            assertTrue(now.counters().thisUpdates() > now.counters().edgesOffered(), cs);
        }
    }

    /**
     * Writes the programs AnyPlain, AnyChained and AnyMisfit and their
     * class AnyIndy, which javac does not make: its invokedynamics capture a
     * receiver variable and another one, and make lambda objects of an
     * interface of two methods, of which the program calls the other one.
     */
    private void compileAny() throws IOException {
        Files.write(dir.resolve("AnyIndy.class"), anyIndy(true));
        StringBuilder s = new StringBuilder("""
                import java.util.function.*;
                public class AnyPlain {
                    public static void main(String[] args) { Any.start(0); }
                }
                class AnyChained {
                    public static void main(String[] args) { Any.start("c"); }
                }
                class AnyMisfit {
                    public static void main(String[] args) {
                        Any.put(new AnyB());
                        AnyIndy.misfit(Any.h);
                        Any.h.use(null, null);
                    }
                }
                interface AnyG {
                    Object apply(Object a);
                    Object apply(Object a, Object b);
                }
                class Any {
                    static AnyB h;
                    static void put(AnyB b) { h = b; }
                    static void later() {
                        put(new AnyC()); put(new AnyD()); put(new AnyE());
                    }
                    static Object site(Function f) { return f.apply(new Object()); }
                    static Object site2(AnyG g, AnyB b) { return g.apply(b, b); }
                    static Function wrap(Function f) { return f::apply; }
                    static void start(int i) {
                        put(new AnyB());
                        new Any().plain(new Integer(1), new Long(2));
                        new Any().plain(new Short((short) 3), new Byte((byte) 4));
                    }
                    static void start(String s) {
                        put(new AnyB());
                        new Any().chained(new Integer(1), new Long(2));
                        new Any().chained(new Short((short) 3), new Byte((byte) 4));
                    }
                    void plain(Object a, Object b) { AnyIndy.plain(h, a, b); }
                    void chained(Object a, Object b) { AnyIndy.chained(h, a, b); }
                }
                class AnyB extends java.util.AbstractList {
                    public Object get(int i) { return null; }
                    public int size() { return 0; }
                    public Object use(Object a, Object y) { Any.later(); return a; }
                    public Object none() { return this; }
                }
                """);
        for (String c : List.of("AnyC", "AnyD", "AnyE")) {
            s.append("class ").append(c).append(" extends AnyB {\n")
                    .append("public Object use(Object a, Object y) { return a; }\n")
                    .append("public Object none() { return this; } }\n");
        }
        compile("AnyPlain", s.toString());
        // javac does not compile AnyIndy, which refers to the other classes
        Files.write(dir.resolve("AnyIndy.class"), anyIndy(false));
    }

    /**
     * @param stub whether the methods have no bodies, for javac to read
     */
    private static byte[] anyIndy(boolean stub) {
        ClassWriter cw = new ClassWriter(ClassWriter.COMPUTE_MAXS);
        cw.visit(Opcodes.V1_8, Opcodes.ACC_PUBLIC | Opcodes.ACC_SUPER, "AnyIndy", null,
                "java/lang/Object", null);
        for (String name : List.of("plain", "chained")) {
            MethodVisitor mv = cw.visitMethod(Opcodes.ACC_PUBLIC | Opcodes.ACC_STATIC, name,
                    "(LAnyB;Ljava/lang/Object;Ljava/lang/Object;)V", null, null);
            mv.visitCode();
            for (int captured = 1; captured <= 2 && !stub; ++captured) {
                mv.visitVarInsn(Opcodes.ALOAD, 0);
                mv.visitVarInsn(Opcodes.ALOAD, captured);
                mv.visitInvokeDynamicInsn("apply",
                        "(LAnyB;Ljava/lang/Object;)Ljava/util/function/Function;",
                        METAFACTORY,
                        Type.getType("(Ljava/lang/Object;)Ljava/lang/Object;"),
                        new Handle(Opcodes.H_INVOKEVIRTUAL, "AnyB", "use",
                                "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;", false),
                        Type.getType("(Ljava/lang/Object;)Ljava/lang/Object;"));
                if (name.equals("chained")) {
                    mv.visitMethodInsn(Opcodes.INVOKESTATIC, "Any", "wrap",
                            "(Ljava/util/function/Function;)Ljava/util/function/Function;", false);
                }
                mv.visitMethodInsn(Opcodes.INVOKESTATIC, "Any", "site",
                        "(Ljava/util/function/Function;)Ljava/lang/Object;", false);
                mv.visitInsn(Opcodes.POP);
            }
            mv.visitInsn(Opcodes.RETURN);
            mv.visitMaxs(0, 0);
            mv.visitEnd();
        }
        MethodVisitor mv = cw.visitMethod(Opcodes.ACC_PUBLIC | Opcodes.ACC_STATIC, "misfit",
                "(LAnyB;)V", null, null);
        mv.visitCode();
        for (int i = 0; i < 2 && !stub; ++i) {
            mv.visitInvokeDynamicInsn("apply", "()LAnyG;", METAFACTORY,
                    Type.getType("(Ljava/lang/Object;)Ljava/lang/Object;"),
                    new Handle(Opcodes.H_INVOKEVIRTUAL, "AnyB", "none",
                            "()Ljava/lang/Object;", false),
                    Type.getType("(LAnyB;)Ljava/lang/Object;"));
            mv.visitVarInsn(Opcodes.ALOAD, 0);
            mv.visitMethodInsn(Opcodes.INVOKESTATIC, "Any", "site2",
                    "(LAnyG;LAnyB;)Ljava/lang/Object;", false);
            mv.visitInsn(Opcodes.POP);
        }
        mv.visitInsn(Opcodes.RETURN);
        mv.visitMaxs(0, 0);
        mv.visitEnd();
        cw.visitEnd();
        return cw.toByteArray();
    }

    /**
     * In JVMs that number the identity hash codes in the order they are
     * drawn, from the same number on when the solve starts (the threads that
     * build the world draw some before, as it happens), the solves draw as
     * many, each pointer, method and call site has
     * the same one, and the call sites' own edge views, which iterate in hash
     * order, have the same order.
     */
    @Test
    void identityHashCodesAndEdgeViewsStay() throws Exception {
        compile("H", RandomProgram.make("H", new Random(5)));
        for (String options : List.of("cs:ci;" + CLIENT, "cs:1-obj;" + CLIENT
                + "census:false;pack-cold-deltas:1;")) {
            List<String> old = solveInChild("H", options, Integer.MAX_VALUE);
            assertTrue(old.stream().anyMatch(line -> line.startsWith("view ")), options);
            assertTrue(old.stream().anyMatch(line -> line.startsWith("draws ")), options);
            assertIterableEquals(old, solveInChild("H", options, 1), options);
        }
    }

    private List<String> solveInChild(String main, String options, int threshold)
            throws IOException, InterruptedException {
        Path out = dir.resolve("child.out");
        Path log = dir.resolve("child.log");
        Files.deleteIfExists(out);
        Path args = dir.resolve("child.args");
        Files.write(args, List.of("-Xmx1g", "-XX:+UnlockExperimentalVMOptions", "-XX:hashCode=3",
                "-cp", '"' + System.getProperty("java.class.path").replace("\\", "\\\\") + '"',
                Child.class.getName(), main, '"' + dir.toString().replace("\\", "\\\\") + '"',
                '"' + options + '"', String.valueOf(threshold)));
        Process process = new ProcessBuilder(
                Path.of(System.getProperty("java.home"), "bin", "java").toString(), "@" + args)
                .redirectErrorStream(true).redirectOutput(log.toFile()).start();
        assertEquals(0, process.waitFor(), () -> "child JVM: " + log);
        return Files.readAllLines(out);
    }

    /**
     * Solves a program in a JVM of its own: {@link #solveInChild}.
     */
    public static final class Child {

        private Child() {
        }

        public static void main(String[] args) throws IOException {
            Path dir = Path.of(args[1]);
            // an edge's hash code has that of its kind, which is drawn while
            // the world is built
            drawUpTo(1 << 20);
            for (CallKind kind : CallKind.values()) {
                System.identityHashCode(kind);
            }
            // links what both thresholds call, which draws codes of classes
            Probe.thresholds = all(1);
            solve(dir, args[0], args[2]);
            Probe.thresholds = all(Integer.parseInt(args[3]));
            Probe.child = dir.resolve("child.out");
            solve(dir, args[0], args[2]);
        }

        /** Draws codes until the last one is {@code draws}. */
        private static void drawUpTo(int draws) {
            int last;
            do {
                last = System.identityHashCode(new Object());
            } while (last < draws);
            assertEquals(draws, last, "draws before");
        }

        private static void solve(Path dir, String main, String options) {
            Main.main("-cp", dir.toString(), "-m", main, "-a", "pta=" + OPTIONS + options
                    + "plugins:[" + Probe.class.getName() + "];");
        }
    }

    /**
     * The verify mode, which compares each kept grouping and each repeated
     * addition with what they stand for, accepts the random programs and
     * changes no fact.
     */
    @Test
    void theVerifyModeAcceptsRandomPrograms() throws IOException {
        PrintStream out = System.out;
        ByteArrayOutputStream captured = new ByteArrayOutputStream();
        System.setProperty(VERIFY, "true");
        System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
        try {
            for (String cs : List.of("cs:ci;", "cs:1-obj;pack-cold-deltas:1;")) {
                compile("V", RandomProgram.make("V", new Random(5)));
                assertReuseKeeps("V", cs + CLIENT, cs);
            }
        } finally {
            System.setOut(out);
            System.clearProperty(VERIFY);
        }
        assertTrue(Pattern.compile("keptGroupingChecks=[1-9]").matcher(
                captured.toString(StandardCharsets.UTF_8)).find(), "no kept grouping checked");
    }

    /**
     * The verify mode fails a run whose kept grouping has another order than
     * the new points-to set.
     */
    @Test
    void theVerifyModeFailsAWrongKeptGrouping() throws IOException {
        compile("W", RandomProgram.make("W", new Random(5)));
        System.setProperty(VERIFY, "true");
        Probe.wrongGroups = true;
        try {
            Throwable thrown = assertThrows(Throwable.class,
                    () -> solve("W", "cs:ci;" + CLIENT, all(1)));
            String messages = Stream.iterate(thrown, Objects::nonNull, Throwable::getCause)
                    .map(Throwable::getMessage).toList().toString();
            assertTrue(messages.contains("the kept grouping differs"), messages);
        } finally {
            Probe.wrongGroups = false;
            System.clearProperty(VERIFY);
        }
    }

    /**
     * Each of the three alone, so that none relies on another.
     */
    @Test
    void eachAloneKeepsFactsAndOrder() throws IOException {
        String options = "cs:1-obj;" + CLIENT + "pack-cold-deltas:1;";
        for (int seed = 0; seed < 3; ++seed) {
            String main = "A" + seed;
            compile(main, RandomProgram.make(main, new Random(seed + 900L)));
            Run old = solve(main, options, all(Integer.MAX_VALUE));
            for (int i = 0; i < THRESHOLDS.size(); ++i) {
                assertSame(old, solve(main, options, only(i)), THRESHOLDS.get(i));
            }
        }
    }

    /**
     * Without the prefilter every edge is queued, and with the block probe,
     * which counts the polls, too.
     */
    @Test
    void everyEdgeIsQueuedWithoutThePrefilterOrWithTheProbe() throws IOException {
        compile("Q", RandomProgram.make("Q", new Random(77)));
        for (String extra : List.of("lambda-edge-prefilter:false;", "call-block-probe:p1b;")) {
            Run now = assertReuseKeeps("Q", "cs:1-obj;" + CLIENT + extra, extra);
            assertEquals(0, now.counters().edgesRepeatedInEvent(), extra);
        }
    }

    /**
     * The shape of the client's Function.apply sites: thousands of method
     * references, plain and chained, on the receiver variables of one call
     * each, which get equal large new points-to sets one after another; with
     * the thresholds of the product.
     */
    @Test
    void thousandsOfReferencesOnOneVariable() throws IOException {
        compile("Many", ManyReferences.make(60, 25, 240));
        String options = "cs:ci;" + CLIENT
                + "lambda-shared-receiver-groups:true;pack-cold-deltas:64;";
        Run old = solve("Many", options, all(Integer.MAX_VALUE));
        Run now = solve("Many", options, null);
        assertSame(old, now, "many");
        LambdaCounters c = now.counters();
        System.out.println("[event-reuse] many: offered " + c.edgesOffered() + " handed "
                + old.counters().edgesHanded() + " -> " + c.edgesHanded() + " new "
                + c.edgesNew() + " again " + c.thisUpdatesAgain() + " spared "
                + c.thisUpdatesSpared() + " large deltas " + c.largeDeltas() + " reused "
                + c.deltaGroupingsReused());
        assertTrue(c.edgesRepeatedInEvent() > 10 * c.edgesNew(), "repeated edges");
        assertTrue(c.thisUpdatesAgain() > 1000, "this updates again");
        assertTrue(c.thisUpdatesSpared() > 0, "this updates spared");
        assertTrue(c.deltaGroupingsReused() > 0, "groupings reused");
    }

    /**
     * A variable that has a large set when its first invocation comes gets a
     * grouping of its own, which its next, small set extends in place: two
     * variables that get the large set later must not take that one.
     */
    @Test
    void theGroupingOfAVariableIsItsOwn() throws IOException {
        StringBuilder s = new StringBuilder("import java.util.function.*;\npublic class Own {\n"
                + "static Object v;\n"
                + "static Object one(Function f) { Object x = v; return f.apply(x); }\n"
                + "static Object two(Function f) { Object x = s25; return f.apply(x); }\n"
                + "static Object three(Function f) { Object x = s30; return f.apply(x); }\n"
                + "public static void main(String[] args) {\n");
        for (int i = 0; i < 240; ++i) {
            s.append("s0 = new OwnA();\n");
        }
        s.append("f0 = (Function<OwnA, Object>) OwnA::m; d0 = new OwnD(); v = s5; v = d18;\n"
                + "one(f12); two(f12); three(f12);\n}\n");
        for (String chain : List.of("s", "f", "d")) {
            String type = chain.equals("f") ? "Function" : "Object";
            for (int i = 0; i <= 30; ++i) {
                s.append("static ").append(type).append(' ').append(chain).append(i)
                        .append(";\n");
            }
            s.append("static void ").append(chain).append("() {\n");
            for (int i = 1; i <= 30; ++i) {
                s.append(chain).append(i).append(" = ").append(chain).append(i - 1)
                        .append(";\n");
            }
            s.append("}\n");
        }
        s.append("static { s(); f(); d(); }\n}\nclass OwnA { Object m() { return this; } }\n"
                + "class OwnD extends OwnA { Object m() { return this; } }\n");
        compile("Own", s.toString());
        for (String extra : List.of("", "lambda-shared-receiver-groups:true;")) {
            Run now = assertReuseKeeps("Own", "cs:ci;" + CLIENT + extra, "own " + extra);
            assertTrue(now.counters().deltaGroupingsReused() > 0, "own " + extra);
        }
    }

    /**
     * Makes random lambda programs, also for {@link LambdaJoinedPiecesTest}.
     */
    static final class RandomProgram {

        private static final int METHODS = 5;

        private final Random random;

        private final int classes;

        private RandomProgram(Random random) {
            this.random = random;
            this.classes = 5 + random.nextInt(4);
        }

        static String make(String name, Random random) {
            return new RandomProgram(random).source(name);
        }

        private String newObject() {
            return "new C" + random.nextInt(classes) + "()";
        }

        private String holder() {
            return random.nextInt(3) == 0 ? "hm" : "h" + random.nextInt(2);
        }

        /** A statement of a callee. */
        private String body(String main) {
            return switch (random.nextInt(6)) {
                case 0 -> main + ".h0 = " + newObject() + ";";
                case 1 -> main + ".h1 = " + newObject() + "; " + main + ".hm = " + main + ".h0;";
                case 2 -> main + ".grow" + random.nextInt(3) + "();";
                case 3 -> main + ".hm = " + newObject() + ";";
                default -> "";
            };
        }

        /** A method reference, as an expression of the raw type Function. */
        private String reference() {
            int m = random.nextInt(METHODS);
            String n = random.nextInt(classes) + "";
            return switch (random.nextInt(7)) {
                case 0 -> "(Function) (Function<I0, Object>) I0::m" + m;
                case 1 -> "(Function) (Function<I1, Object>) I1::m" + m;
                case 2 -> "(Function) (Function<C" + n + ", Object>) C" + n + "::m" + m;
                case 3 -> "(Function) (Function<B, Object>) h0::n" + m;
                case 4 -> "(Function) (Function<B, Object>) " + newObject() + "::n" + m;
                case 5 -> "(Function) (x -> ((B) x).n" + m + "(h0))";
                default -> "(Function) (Function<B, Object>) B::m" + m;
            };
        }

        private String two() {
            int m = random.nextInt(METHODS);
            return switch (random.nextInt(4)) {
                case 0 -> "(BiFunction) (BiFunction<B, B, Object>) B::n" + m;
                case 1 -> "(BiFunction) (BiFunction<I0, B, Object>) I0::n" + m;
                case 2 -> "(BiFunction) (BiFunction<Function, Object, Object>) Function::apply";
                default -> "(BiFunction) (BiFunction<C0, B, Object>) C0::n" + m;
            };
        }

        private String source(String name) {
            StringBuilder s = new StringBuilder("import java.util.function.*;\n");
            StringBuilder shapes = new StringBuilder();
            for (int m = 0; m < METHODS; ++m) {
                shapes.append("Object m").append(m).append("(); Object n").append(m)
                        .append("(B x); ");
            }
            s.append("interface I0 { ").append(shapes).append("}\n");
            s.append("interface I1 { ").append(shapes).append("}\n");
            s.append("public class ").append(name).append(" {\n");
            s.append("static B h0; static B h1; static Object hm; static Function keep;\n");
            for (int g = 0; g < 3; ++g) {
                // more objects than a small set holds, in one step
                s.append("static void grow").append(g).append("() { Object o;\n");
                for (int i = 0; i < 10 + random.nextInt(12); ++i) {
                    s.append("o = ").append(newObject()).append("; put").append(g)
                            .append("(o);\n");
                }
                s.append("}\n");
                s.append("static void put").append(g).append("(Object o) { ")
                        .append(g == 0 ? "h0 = (B) o;" : g == 1 ? "h1 = (B) o;" : "hm = o;")
                        .append(" }\n");
            }
            // two variables of one holder get equal new points-to sets
            for (int k = 0; k < 3; ++k) {
                s.append("static Object s").append(k).append("(Function f) { Object a = ")
                        .append(holder()).append("; Object b = ").append(holder())
                        .append("; f.apply(b); f.apply(a); return f.apply(b); }\n");
            }
            s.append("static Object two(BiFunction f) { Object a = hm; Object b = ")
                    .append(holder()).append("; f.apply(b, a); return f.apply(a, a); }\n");
            s.append("static Object get(Supplier f) { return f.get(); }\n");
            s.append("static Function wrap(Function f) { return f::apply; }\n");
            s.append("public static void main(String[] args) {\n");
            s.append("h0 = ").append(newObject()).append("; h1 = h0; hm = h1;\n");
            s.append("grow").append(random.nextInt(3)).append("();\n");
            int calls = 14 + random.nextInt(10);
            for (int i = 0; i < calls; ++i) {
                String site = "s" + random.nextInt(3);
                s.append(switch (random.nextInt(9)) {
                    case 0, 1, 2, 3 -> site + "(" + reference() + ");";
                    case 4 -> site + "(wrap(" + reference() + "));";
                    case 5 -> site + "(wrap(wrap(" + reference() + ")));";
                    case 6 -> "hm = " + reference() + ";";
                    case 7 -> "two(" + two() + ");";
                    default -> "get(h0::m" + random.nextInt(METHODS) + ");";
                }).append('\n');
            }
            s.append("two((BiFunction) (BiFunction<Function, Object, Object>) Function::apply);\n");
            s.append("} }\n");
            s.append("abstract class B implements I0, I1 {\n");
            appendMethods(s, name, true);
            s.append("}\n");
            for (int c = 0; c < classes; ++c) {
                s.append("class C").append(c).append(" extends ")
                        .append(c == 0 ? "B" : random.nextBoolean() ? "B"
                                : "C" + random.nextInt(c)).append(" {\n");
                appendMethods(s, name, false);
                s.append("}\n");
            }
            return s.toString();
        }

        private void appendMethods(StringBuilder s, String main, boolean every) {
            for (int m = 0; m < METHODS; ++m) {
                if (every || random.nextInt(3) == 0) {
                    s.append("public Object m").append(m).append("() { ").append(body(main))
                            .append(" return this; }\n");
                }
                if (every || random.nextInt(4) == 0) {
                    s.append("public Object n").append(m).append("(B x) { ").append(body(main))
                            .append(" return x; }\n");
                }
            }
        }
    }

    /**
     * Makes the program of {@link #thousandsOfReferencesOnOneVariable}.
     */
    private static final class ManyReferences {

        /** The classes with receivers and methods of their own. */
        private static final int CALLEES = 10;

        /**
         * @param depth   the classes, each the superclass of the next, so
         *                that the references to one name reach one callee
         * @param methods the methods of each class
         * @param objects the receivers of one step
         */
        static String make(int depth, int methods, int objects) {
            StringBuilder s = new StringBuilder("import java.util.function.*;\n"
                    + "public class Many {\nstatic Object h; static Object kept;\n"
                    + "static Function wrap(Function f) { return f::apply; }\n"
                    + "static void use(Function f) { one(f); two(f); }\n"
                    + "static Object one(Function f) { Object a = h; return f.apply(a); }\n"
                    + "static Object two(Function f) { Object b = h; return f.apply(b); }\n"
                    + "static void put(Object o) { h = o; }\n"
                    + "static void later() {\n");
            for (int i = 0; i < objects; ++i) {
                s.append("put(new D").append(depth - 1 - i % CALLEES).append("());\n");
            }
            s.append("}\npublic static void main(String[] args) {\n"
                    + "Function f = null; Function g = wrap(f);\n");
            for (int c = 0; c < depth; ++c) {
                s.append("refs").append(c).append("();\n");
            }
            // the receivers come last: one event with every reference known
            s.append("put(new Last()); one(Last::start0); }\n");
            for (int c = 0; c < depth; ++c) {
                s.append("static void refs").append(c).append("() {\n");
                for (int m = 0; m < methods; ++m) {
                    s.append("use((Function) (Function<D").append(c).append(", Object>) D")
                            .append(c).append("::m").append(m).append(");\n");
                    if (c % 4 == 0) {
                        s.append("use(wrap((Function) (Function<D").append(c)
                                .append(", Object>) D").append(c).append("::m").append(m)
                                .append("));\n");
                    }
                }
                s.append("}\n");
            }
            s.append("}\nclass Last { static Object start0(Object o)"
                    + " { Many.later(); return o; } }\n");
            for (int c = 0; c < depth; ++c) {
                s.append("class D").append(c).append(c == 0 ? "" : " extends D" + (c - 1))
                        .append(" {\n");
                for (int m = 0; (c == 0 || c >= depth - CALLEES) && m < methods; ++m) {
                    s.append("public Object m").append(m).append("() { return this; }\n");
                }
                s.append("}\n");
            }
            return s.toString();
        }
    }

    /**
     * Sets the thresholds of the run's {@link LambdaAnalysis} and records
     * the facts in the order the solver reports them, with the indexes of
     * the pointers and objects.
     */
    public static class Probe implements Plugin {

        private static int @Nullable [] thresholds;

        private static @Nullable Run run;

        /** In a child JVM, the file for the facts and hash codes; else null. */
        private static @Nullable Path child;

        /** Whether the kept groupings have the objects in reverse order. */
        private static boolean wrongGroups;

        private final List<String> events = new ArrayList<>();

        /** The indexes of the objects whose names are in the events. */
        private final Set<Integer> seenObjects = new HashSet<>();

        /** The number of draws before the solve in a child JVM. */
        private static final int FIRST_DRAWS = 1 << 22;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
            if (child != null) {
                Child.drawUpTo(FIRST_DRAWS);
            }
        }

        @Override
        public void onStart() {
            if (wrongGroups) {
                try {
                    field(LambdaAnalysis.class, "deltaGroups").set(lambdaAnalysis(),
                            new LambdaDeltaGroups(new PointsToSetFactory(
                                    solver.getCSManager().getObjectIndexer()),
                                    Probe::reversed, null));
                } catch (ReflectiveOperationException e) {
                    throw new AssertionError(e);
                }
            }
            int[] values = thresholds;
            if (values != null) {
                for (int i = 0; i < values.length; ++i) {
                    try {
                        field(LambdaAnalysis.class, THRESHOLDS.get(i))
                                .setInt(lambdaAnalysis(), values[i]);
                    } catch (ReflectiveOperationException e) {
                        throw new AssertionError(e);
                    }
                }
            }
        }

        private static ReceiverGroups<pascal.taie.language.type.Type, CSObj> reversed(
                PointsToSet pts) {
            List<CSObj> objects = new ArrayList<>(pts.getObjects());
            Collections.reverse(objects);
            return ReceiverGroups.group(objects, obj -> obj.getObject().getType());
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            events.add("method " + csMethod);
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            events.add("edge " + text(edge));
        }

        private static String text(Edge<CSCallSite, CSMethod> edge) {
            return edge + (edge instanceof LambdaCallEdge lambda
                    ? " " + lambda.getSource().capturedCount() + " "
                    + lambda.getSource().getSamArgs() : "");
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            StringBuilder line = new StringBuilder("pts ").append(csVar.getIndex()).append(' ')
                    .append(csVar);
            for (CSObj obj : pts) {
                line.append(' ').append(obj.getIndex());
                if (seenObjects.add(obj.getIndex())) {
                    events.add("obj " + obj.getIndex() + ' ' + obj);
                }
            }
            events.add(line.toString());
        }

        /** The identity hash code, if it was drawn. */
        private static String hash(Object o) {
            return IdentityHashes.isDrawn(o) ? "#" + System.identityHashCode(o) : "#-";
        }

        private void writeHashes(Path file) {
            List<String> lines = new ArrayList<>();
            // the next code tells how many were drawn before
            lines.add("draws " + System.identityHashCode(new Object()));
            solver.getCSManager().pointers().forEach(p -> lines.add(
                    "pointer " + p.getIndex() + ' ' + hash(p) + ' ' + p));
            Set<String> views = new LinkedHashSet<>();
            solver.getCallGraph().reachableMethods().forEach(m -> {
                lines.add("method " + hash(m) + ' ' + m);
                m.getEdges().forEach(edge -> views.add("view " + hash(edge.getCallSite()) + ' '
                        + edge.getCallSite() + " -> " + edge.getCallSite().getEdges().stream()
                        .map(Probe::text).toList()));
            });
            lines.addAll(views);
            lines.addAll(events);
            try {
                Files.write(file, lines);
            } catch (IOException e) {
                throw new UncheckedIOException(e);
            }
        }

        @Override
        public void onFinish() {
            if (child != null) {
                writeHashes(child);
                return;
            }
            try {
                LambdaAnalysis lambda = lambdaAnalysis();
                Object spare = field(LambdaAnalysis.class, "spareEventEdges").get(lambda);
                assertTrue(spare == null || ((LambdaEventEdges) spare).isClear(),
                        "an event left its edges");
                assertEquals(null, field(LambdaAnalysis.class, "eventEdges").get(lambda));
                Object groups = field(LambdaAnalysis.class, "deltaGroups").get(lambda);
                assertFalse(((LambdaDeltaGroups) groups).isKeeping(),
                        "a grouping is kept after the phase");
                Method line = DefaultSolver.class.getDeclaredMethod("workListCountersLine");
                line.setAccessible(true);
                String workList = ((String) line.invoke(solver))
                        .replaceAll(" index_computations=\\d+", "");
                List<String> outEdges = new ArrayList<>();
                solver.getCSManager().pointers().forEach(p -> {
                    // whether its identity hash code was drawn, read first
                    StringBuilder out = new StringBuilder().append(p.getIndex()).append(' ')
                            .append(IdentityHashes.isDrawn(p)).append(' ').append(p)
                            .append(" ->");
                    for (PointerFlowEdge edge : p.getOutEdges()) {
                        out.append(' ').append(edge.kind()).append(' ')
                                .append(edge.target().getIndex());
                    }
                    outEdges.add(out.toString());
                });
                // the order of a call site's own edge view is that of hash
                // codes: identityHashCodesAndEdgeViewsStay compares it
                solver.getCallGraph().reachableMethods().forEach(m -> outEdges.add(
                        IdentityHashes.isDrawn(m) + " " + m + " <- "
                                + m.getEdges().stream().map(Objects::toString).toList()));
                // the managers list pointers and methods in hash order; the
                // order within a line is that of the additions
                Collections.sort(outEdges);
                run = new Run(List.copyOf(events), workList, outEdges,
                        ((DefaultSolver) solver).getIterations(), (LambdaCounters) field(
                        LambdaAnalysis.class, "counters").get(lambda));
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }

        private LambdaAnalysis lambdaAnalysis() throws ReflectiveOperationException {
            Object composite = field(DefaultSolver.class, "plugin").get(solver);
            for (Object plugin : (List<?>) field(CompositePlugin.class, "allPlugins")
                    .get(composite)) {
                if (plugin instanceof LambdaAnalysis lambda) {
                    return lambda;
                }
            }
            throw new AssertionError("no LambdaAnalysis");
        }

        private static Field field(Class<?> owner, String name) throws NoSuchFieldException {
            Field f = owner.getDeclaredField(name);
            f.setAccessible(true);
            return f;
        }
    }
}
