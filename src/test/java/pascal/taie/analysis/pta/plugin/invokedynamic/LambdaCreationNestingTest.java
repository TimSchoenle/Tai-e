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
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Sets;

import java.nio.file.Path;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static pascal.taie.analysis.pta.plugin.invokedynamic.LambdaCreationContextsTest.CLIENT;
import static pascal.taie.analysis.pta.plugin.invokedynamic.LambdaCreationContextsTest.minus;

/**
 * The option {@code lambda-creation-nesting} (s118 fx8): a lambda created
 * by code that runs under a creation context (a lambda body, or a static
 * method that inherits the body's context) gets its own creation context,
 * nested in the outer one, up to the given number of nesting levels. Without
 * it such a creation is refused ({@code nested=} in the log) and its body is
 * entered under every caller's context. Each program runs on the JVM and
 * records, at its methods named {@code at...}, the class of the argument.
 */
class LambdaCreationNestingTest {

    private static final String VERIFY = "spd.lambda.creation.verify";

    private static final String ALL_STATIC = LambdaCreationContexts.ALL_STATIC_VALUE;

    private static final String NESTING = "lambda-creation-nesting:";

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

    private static String options(String cs, String extra) {
        return "cs:" + cs + ";" + switch (extra) {
            case "" -> "";
            case "client" -> CLIENT;
            case "cast" -> "cast-operand-filter:true;";
            default -> throw new IllegalArgumentException(extra);
        };
    }

    private LambdaCreationContextsTest.Run solve(String main, String options, Object value) {
        return LambdaCreationContextsTest.solve(dir.toString(), main, options, value);
    }

    private static void assertSound(LambdaCreationContextsTest.Run base,
                                    LambdaCreationContextsTest.Run on,
                                    Set<String> real, String label) {
        Set<String> found = Sets.newSet(real);
        found.retainAll(base.seen());
        assertEquals(Set.of(), minus(found, on.seen()), "lost real effects, " + label);
        assertEquals(Set.of(), minus(real, on.seen()), "real effects, " + label);
    }

    /**
     * @return the number of creations that {@code context} holds, one inside
     * the other: 0 for a context that is no creation context
     */
    private static int depth(Context context) {
        int depth = 0;
        Context c = context;
        while (LambdaCreation.isContext(c)) {
            ++depth;
            c = ((LambdaCreation) c.getElementAt(0)).context();
        }
        return depth;
    }

    /**
     * @return the depths of the creation contexts of the reached methods
     * that {@code method} accepts
     */
    private static Set<Integer> depths(LambdaCreationContextsTest.Run run,
                                       Predicate<CSMethod> method) {
        return run.created().stream().filter(method)
                .map(m -> depth(m.getContext()))
                .collect(Collectors.toSet());
    }

    // ---------- the shape of the weathering lambdas of a block table ----------

    /**
     * A static lambda body (outer) that creates a lambda capturing its free
     * parameter (inner) and stores it into a record-like holder; the inner
     * lambda is called through the functional interface from an instance
     * method of each holder's owner, as the map color function of a block's
     * properties is.
     */
    static final String WEATHER = """
                interface P { Object apply(Object o); }
                static final class Props {
                    P color;
                    Props mapColor(P p) { color = p; return this; }
                }
                static final class Block {
                    final Props props;
                    Block(Props props) { this.props = props; }
                    Object defaultMapColor(Object state) { return props.color.apply(state); }
                }
                static Props make(P outer, Object w) { return (Props) outer.apply(w); }
                static void atW(Object o) { see("atW", o); }
                static void atS(Object o) { see("atS", o); }
                static void atR1(Object o) { see("atR1", o); }
                static void atR2(Object o) { see("atR2", o); }
                public static void main(String[] args) {
                    P outer = w -> new Props().mapColor(s -> { atW(w); atS(s); return w; });
                    Block b1 = new Block(make(outer, new A()));
                    Block b2 = new Block(make(outer, new B()));
                    atR1(b1.defaultMapColor(new C()));
                    atR2(b2.defaultMapColor(new D()));
                }
            """;

    /** The inner lambda body: the lambda with a captured and a free parameter. */
    private static boolean inner(CSMethod m) {
        return m.getMethod().getName().startsWith("lambda$")
                && m.getMethod().getParamCount() == 2;
    }

    /**
     * Without the option the inner lambda, created under the outer body's
     * creation context, has no creation context; with nesting 1 every call
     * of it enters it under one creation context nested in the outer one,
     * and nothing real is lost.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-obj, cast", "1-call, ''", "1-call, client",
            "1-type, ''", "1-type, client"})
    void theInnerLambdaOfAStaticBodyGetsANestedCreation(String cs, String extra)
            throws Exception {
        LambdaCreationContextsTest.compile(dir, "Weather", "", WEATHER);
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Weather");
        String options = options(cs, extra);
        LambdaCreationContextsTest.Run off = solve("Weather", options, false);
        LambdaCreationContextsTest.Run base = solve("Weather", options, ALL_STATIC);
        LambdaCreationContextsTest.Run on = solve("Weather", options + NESTING + "1;",
                ALL_STATIC);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        assertSound(off, base, real, "base " + options);
        assertSound(base, on, real, options);
        assertEquals(Set.of(), depths(base, LambdaCreationNestingTest::inner), options);
        assertEquals(Set.of(2), depths(on, LambdaCreationNestingTest::inner), options);
        assertEquals(1, on.created().stream().filter(LambdaCreationNestingTest::inner).count(),
                options);
        // every call of the inner body enters it under its nested creation
        assertEquals(Set.of(2), pta.getCSCallGraph().edges()
                .filter(e -> inner(e.getCallee()))
                .map(e -> depth(e.getCallee().getContext()))
                .collect(Collectors.toSet()), options);
        assertEquals(0, on.demotions(), options);
        assertEquals(Set.of("A", "B"), on.at("atW"), options);
        assertEquals(Set.of("C", "D"), on.at("atS"), options);
    }

    // ---------- the shape of a registry bootstrap ----------

    /**
     * A static method reference body (bootstrap) calls a static method
     * (register) that creates a lambda capturing its parameters and hands it
     * to a helper that calls it through the functional interface.
     */
    static final String REG = """
                interface P { Object apply(Object o); }
                interface Boot { void run(Object[] out); }
                static Object call(P f, Object x) { return f.apply(x); }
                static Object register(Object key, P f) {
                    return call(y -> { atK(key); return f.apply(key); }, null);
                }
                static void bootstrap(Object[] out) {
                    out[0] = register(new A(), k -> k);
                    out[1] = register(new B(), k -> new C());
                }
                static void atK(Object o) { see("atK", o); }
                static void atO(Object o) { see("atO", o); }
                public static void main(String[] args) {
                    Boot b = Reg::bootstrap;
                    Object[] out = new Object[2];
                    b.run(out);
                    atO(out[0]);
                    atO(out[1]);
                }
            """;

    private static boolean registerBody(CSMethod m) {
        return m.getMethod().getName().startsWith("lambda$register$");
    }

    /**
     * Where a static call inherits the caller's context (1-obj, 1-type), the
     * lambda of register runs under the bootstrap body's creation context:
     * refused without the option, nested with it.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-type, ''", "1-call, ''", "1-call, client"})
    void aLambdaOfAStaticCalleeOfABodyGetsANestedCreation(String cs, String extra)
            throws Exception {
        LambdaCreationContextsTest.compile(dir, "Reg", "", REG);
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Reg");
        String options = options(cs, extra);
        LambdaCreationContextsTest.Run base = solve("Reg", options, ALL_STATIC);
        LambdaCreationContextsTest.Run on = solve("Reg", options + NESTING + "1;", ALL_STATIC);
        assertSound(base, on, real, options);
        assertEquals(Set.of("A", "B"), on.at("atK"), options);
        if (cs.equals("1-call")) {
            // register has its call sites' contexts: no creation is nested
            assertEquals(Set.of(1), depths(on, LambdaCreationNestingTest::registerBody), options);
            assertEquals(base.facts(), on.facts(), options);
            return;
        }
        assertEquals(Set.of(), depths(base, LambdaCreationNestingTest::registerBody), options);
        assertEquals(Set.of(2), depths(on, LambdaCreationNestingTest::registerBody), options);
    }

    // ---------- termination ----------

    /**
     * Lambdas created by their own bodies: the creations nest up to the
     * limit and no deeper, under both rules, and the analysis ends.
     */
    @ParameterizedTest
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    @CsvSource({"1-obj, '', 1", "1-obj, client, 2", "1-obj, '', 3", "1-call, client, 2",
            "1-type, client, 1"})
    void nestingEndsAtTheLimit(String cs, String extra, int limit) throws Exception {
        LambdaCreationContextsTest.compile(dir, "Nest", "", LambdaCreationContextsTest.NEST);
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Nest");
        String options = options(cs, extra);
        for (Object rule : new Object[]{true, ALL_STATIC}) {
            String label = options + " " + rule + " " + limit;
            LambdaCreationContextsTest.Run base = solve("Nest", options, rule);
            LambdaCreationContextsTest.Run on = solve("Nest", options + NESTING + limit + ";",
                    rule);
            assertSound(base, on, real, label);
            assertEquals(Set.of("A", "B", "C"), on.at("at"), label);
            int deepest = depths(on, m -> true).stream().mapToInt(Integer::intValue)
                    .max().orElse(0);
            assertTrue(deepest <= limit + 1, label + " depth " + deepest);
            if (cs.equals("1-obj")) {
                // mk runs under the creation of the lambda of mk: one more
                // level per allowed nesting
                assertEquals(limit + 1, deepest, label);
            }
        }
    }

    // ---------- the option value ----------

    @Test
    void zeroIsTheBaseAndOtherValuesAreChecked() throws Exception {
        LambdaCreationContextsTest.compile(dir, "Weather", "", WEATHER);
        LambdaCreationContextsTest.Run base = solve("Weather", "cs:1-obj;", ALL_STATIC);
        LambdaCreationContextsTest.Run zero = solve("Weather", "cs:1-obj;" + NESTING + "0;",
                ALL_STATIC);
        assertEquals(base.facts(), zero.facts());
        assertEquals(base.creations(), zero.creations());
        assertFalse(base.creations().isEmpty());
        assertNamed(() -> solve("Weather", "cs:1-obj;" + NESTING + "1;", false),
                "lambda-creation-nesting needs lambda-creation-contexts");
        assertNamed(() -> solve("Weather", "cs:1-obj;" + NESTING + "-1;", ALL_STATIC),
                "lambda-creation-nesting is at least 0");
    }

    private static void assertNamed(org.junit.jupiter.api.function.Executable run,
                                    String text) {
        Throwable failed = assertThrows(Throwable.class, run);
        boolean named = false;
        for (Throwable t = failed; t != null; t = t.getCause()) {
            named |= t instanceof AnalysisException && t.getMessage() != null
                    && t.getMessage().contains(text);
        }
        assertTrue(named, failed.toString());
    }
}
