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
 * <p>
 * The shape of a registry bootstrap (a static method reference body calling
 * a static method that creates a capturing lambda) is not covered here: its
 * fixture did not reproduce the Sulfur shape (s118 fx8 ruling, test removed);
 * the Weather fixture covers the nesting mechanism.
 */
class LambdaCreationNestingTest {

    private static final String VERIFY = "spd.lambda.creation.verify";

    private static final String ALL_STATIC = LambdaCreationContexts.ALL_STATIC_VALUE;

    private static final String NESTING = "lambda-creation-nesting:";

    private static final String DIRECT = "lambda-creation-nesting-direct:true;";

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

    // ---------- direct nesting only (s118 fx14) ----------

    /**
     * With {@code lambda-creation-nesting-direct} the inner lambda of the
     * Weather shape, whose invokedynamic lies in the outer body itself, keeps
     * its nested creation: the run equals the one with nesting 1 alone.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-call, client",
            "1-type, client"})
    void directKeepsTheInnerLambdaOfAStaticBody(String cs, String extra) throws Exception {
        LambdaCreationContextsTest.compile(dir, "Weather", "", WEATHER);
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Weather");
        String options = options(cs, extra);
        LambdaCreationContextsTest.Run one = solve("Weather", options + NESTING + "1;",
                ALL_STATIC);
        LambdaCreationContextsTest.Run direct = solve("Weather",
                options + NESTING + "1;" + DIRECT, ALL_STATIC);
        assertSound(one, direct, real, options);
        assertEquals(Set.of(2), depths(direct, LambdaCreationNestingTest::inner), options);
        assertEquals(one.facts(), direct.facts(), options);
        assertEquals(one.creations(), direct.creations(), options);
    }

    /**
     * The shape of the recursive entity loading: a static method {@code m}
     * maps a holder with a capturing lambda (outer) whose body creates a
     * capturing lambda itself (inner, direct) and calls a static helper,
     * which creates a capturing lambda (helper lambda) and calls {@code m}
     * again. Under a selector whose static calls inherit the caller's context
     * the helper and {@code m} run under the outer body's creation context.
     */
    static final String ENTITY = """
                interface Fn { Object apply(Object o); }
                static final class Opt {
                    final Object v;
                    Opt(Object v) { this.v = v; }
                    Opt map(Fn f) { return new Opt(f.apply(v)); }
                }
                static int n;
                static void atE(Object o) { see("atE", o); }
                static void atK(Object o) { see("atK", o); }
                static void atY(Object o) { see("atY", o); }
                static void atR(Object o) { see("atR", o); }
                static Object m(Object x) {
                    return new Opt(x).map(e -> step(new Opt(e).map(y -> { atY(y); return x; }).v, x)).v;
                }
                static Object step(Object e, Object x) {
                    atE(e);
                    Fn k = z -> { atK(z); return e; };
                    Object r = k.apply(x);
                    return n++ < 3 ? m(new B()) : r;
                }
                public static void main(String[] args) {
                    atR(m(new A()));
                }
            """;

    /** The outer lambda body of {@link #ENTITY}: it calls the helper. */
    private static boolean outer(CSMethod m) {
        return m.getMethod().getName().startsWith("lambda$m$")
                && m.getMethod().getIR().invokes(false)
                .anyMatch(i -> i.getMethodRef().getName().equals("step"));
    }

    /** The lambda body created in the helper of {@link #ENTITY}. */
    private static boolean helperLambda(CSMethod m) {
        return m.getMethod().getName().startsWith("lambda$step$");
    }

    /** The inner lambda body of {@link #ENTITY}: created in the outer body. */
    private static boolean innerOfOuter(CSMethod m) {
        return m.getMethod().getName().startsWith("lambda$m$")
                && m.getMethod().getIR().invokes(false)
                .anyMatch(i -> i.getMethodRef().getName().equals("atY"));
    }

    /**
     * @return whether {@code context} holds two creations of one site
     */
    private static boolean repeatsSite(Context context) {
        Set<Object> sites = Sets.newSet();
        for (Context c = context; LambdaCreation.isContext(c);
             c = ((LambdaCreation) c.getElementAt(0)).context()) {
            if (!sites.add(((LambdaCreation) c.getElementAt(0)).site())) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return the call edges and reached methods of the facts of {@code run}
     */
    private static Set<String> callGraph(LambdaCreationContextsTest.Run run) {
        return run.facts().stream()
                .filter(f -> f.startsWith("reached ") || f.matches("^[A-Z]+ .*\\] -> .*"))
                .collect(Collectors.toSet());
    }

    /**
     * With the direct mode the creations made in a static callee of a body
     * under its creation context (of {@code m} and of the helper) are refused
     * as with nesting 0: one level of creation contexts for them, no context
     * with a creation of a site inside a creation of the same site, while the
     * inner lambda made in the body itself keeps its nested creation; the
     * context-insensitive call graph is that of nesting 1 and nothing real is
     * lost. Nesting 1 alone does nest the creation of {@code m}'s lambda in
     * itself under the selectors whose static calls inherit the context.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-call, client",
            "1-type, ''", "1-type, client"})
    void directRefusesTheCreationsOfStaticCallees(String cs, String extra) throws Exception {
        LambdaCreationContextsTest.compile(dir, "Entity", "", ENTITY);
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Entity");
        String options = options(cs, extra);
        LambdaCreationContextsTest.Run base = solve("Entity", options, ALL_STATIC);
        LambdaCreationContextsTest.Run one = solve("Entity", options + NESTING + "1;",
                ALL_STATIC);
        LambdaCreationContextsTest.Run direct = solve("Entity",
                options + NESTING + "1;" + DIRECT, ALL_STATIC);
        assertSound(base, direct, real, "base " + options);
        assertSound(one, direct, real, options);
        assertEquals(callGraph(one), callGraph(direct), options);
        assertEquals(Set.of(1), depths(direct, LambdaCreationNestingTest::outer), options);
        assertTrue(Set.of(1).containsAll(depths(direct, LambdaCreationNestingTest::helperLambda)),
                options);
        assertTrue(depths(direct, LambdaCreationNestingTest::innerOfOuter).contains(2), options);
        assertFalse(direct.created().stream().anyMatch(m -> repeatsSite(m.getContext())),
                options);
        if (!cs.equals("1-call")) {
            assertTrue(one.created().stream().anyMatch(m -> repeatsSite(m.getContext())),
                    "nesting 1 nests m's creation in itself, " + options);
        }
        assertEquals(Set.of("A", "B"), direct.at("atE"), options);
        assertEquals(Set.of("A", "B"), direct.at("atY"), options);
    }

    /**
     * The NEST lambdas are all made in static callees of their bodies: with
     * the direct mode none of them nests, whatever the limit, and the
     * analysis ends.
     */
    @ParameterizedTest
    @Timeout(value = 600, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
    @CsvSource({"1-obj, '', 1", "1-obj, client, 2", "1-obj, '', 3", "1-call, client, 2",
            "1-type, client, 1"})
    void directNestingEnds(String cs, String extra, int limit) throws Exception {
        LambdaCreationContextsTest.compile(dir, "Nest", "", LambdaCreationContextsTest.NEST);
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Nest");
        String options = options(cs, extra);
        for (Object rule : new Object[]{true, ALL_STATIC}) {
            String label = options + " " + rule + " " + limit;
            LambdaCreationContextsTest.Run base = solve("Nest", options, rule);
            LambdaCreationContextsTest.Run on = solve("Nest",
                    options + NESTING + limit + ";" + DIRECT, rule);
            assertSound(base, on, real, label);
            assertEquals(Set.of("A", "B", "C"), on.at("at"), label);
            int deepest = depths(on, m -> true).stream().mapToInt(Integer::intValue)
                    .max().orElse(0);
            assertTrue(deepest <= limit + 1, label + " depth " + deepest);
            if (cs.equals("1-obj")) {
                assertEquals(1, deepest, label);
            }
        }
    }

    @Test
    void directFalseIsNestingAloneAndDirectNeedsNesting() throws Exception {
        LambdaCreationContextsTest.compile(dir, "Weather", "", WEATHER);
        LambdaCreationContextsTest.Run one = solve("Weather", "cs:1-obj;" + NESTING + "1;",
                ALL_STATIC);
        LambdaCreationContextsTest.Run off = solve("Weather",
                "cs:1-obj;" + NESTING + "1;lambda-creation-nesting-direct:false;", ALL_STATIC);
        assertEquals(one.facts(), off.facts());
        assertEquals(one.creations(), off.creations());
        assertNamed(() -> solve("Weather", "cs:1-obj;" + DIRECT, ALL_STATIC),
                "lambda-creation-nesting-direct needs lambda-creation-nesting");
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
