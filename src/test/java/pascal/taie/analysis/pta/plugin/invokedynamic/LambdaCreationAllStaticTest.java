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
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.nio.file.Path;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static pascal.taie.analysis.pta.plugin.invokedynamic.LambdaCreationContextsTest.CLIENT;
import static pascal.taie.analysis.pta.plugin.invokedynamic.LambdaCreationContextsTest.minus;

/**
 * The value {@code all-static} of the option {@code lambda-creation-contexts}
 * ({@link LambdaCreationContexts.Rule#ALL_STATIC}): every static lambda body
 * gets its creation context, also one with free (not captured) parameters.
 * Each call of a creation passes its arguments to the free parameters under
 * the creation context and gets the body's return value, so they hold the
 * union over the calls of that creation (the precision cost, bounded to the
 * creation), and nothing that an execution has is lost. Each program runs on
 * the JVM and records, at its methods named {@code at...}, the class of the
 * argument.
 */
class LambdaCreationAllStaticTest {

    private static final String VERIFY = "spd.lambda.creation.verify";

    private static final String ALL_STATIC = LambdaCreationContexts.ALL_STATIC_VALUE;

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
            case "client+cast" -> CLIENT + "cast-operand-filter:true;";
            default -> throw new IllegalArgumentException(extra);
        };
    }

    private LambdaCreationContextsTest.Run solve(String main, String options, Object value) {
        return LambdaCreationContextsTest.solve(dir.toString(), main, options, value);
    }

    /**
     * Asserts that {@code on} finds every class that the execution recorded
     * and {@code off} finds.
     */
    private static void assertSound(LambdaCreationContextsTest.Run off,
                                    LambdaCreationContextsTest.Run on,
                                    Set<String> real, String label) {
        Set<String> found = Sets.newSet(real);
        found.retainAll(off.seen());
        assertEquals(Set.of(), minus(found, on.seen()), "lost real effects, " + label);
    }

    // ---------- free parameters under the creation context ----------

    /**
     * Two creations of one lambda with a captured and a free parameter (two
     * holders), each called by two callers with their own argument, and a
     * lambda without captured variables (one creation) called by two callers.
     */
    static final String FREE = """
                public static class E {}
                public static class G {}
                interface One { Object apply(Object o); }
                static class Holder {
                    final Object tag;
                    Holder(Object tag) { this.tag = tag; }
                    One make() { Object t = tag; return x -> { atT(t); atX(x); return x; }; }
                }
                static class User {
                    final Object v;
                    User(Object v) { this.v = v; }
                    Object go(One g) { return g.apply(v); }
                }
                static void atT(Object o) { see("atT", o); }
                static void atX(Object o) { see("atX", o); }
                static void atA1(Object o) { see("atA1", o); }
                static void atB1(Object o) { see("atB1", o); }
                static void atE2(Object o) { see("atE2", o); }
                static void atG2(Object o) { see("atG2", o); }
                static void atPA(Object o) { see("atPA", o); }
                static void atPB(Object o) { see("atPB", o); }
                public static void main(String[] args) {
                    One g1 = new Holder(new C()).make();
                    One g2 = new Holder(new D()).make();
                    atA1(new User(new A()).go(g1));
                    atB1(new User(new B()).go(g1));
                    atE2(new User(new E()).go(g2));
                    atG2(new User(new G()).go(g2));
                    One plain = x -> x;
                    atPA(new User(new A()).go(plain));
                    atPB(new User(new B()).go(plain));
                }
            """;

    /**
     * Every argument of every call reaches the free parameter under the
     * creation context, every return value reaches each caller of the
     * creation, and the union stays within the creation.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-obj, cast", "1-obj, client+cast",
            "1-call, ''", "1-call, client", "1-call, cast", "1-type, ''", "1-type, client+cast"})
    void freeParametersTakeEveryCallOfTheCreation(String cs, String extra) throws Exception {
        LambdaCreationContextsTest.compile(dir, "Free", "", FREE);
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Free");
        String options = options(cs, extra);
        LambdaCreationContextsTest.Run off = solve("Free", options, false);
        LambdaCreationContextsTest.Run captured = solve("Free", options, true);
        LambdaCreationContextsTest.Run on = solve("Free", options, ALL_STATIC);
        // true: no body here has only captured parameters
        assertEquals(off.facts(), captured.facts(), options);
        assertEquals(Set.of(), captured.creations(), options);
        assertSound(off, on, real, options);
        assertEquals(Set.of(), minus(real, on.seen()), "real effects, " + options);
        if (cs.equals("1-obj")) {
            // coordinator ruling (s118): the off facts are a subset of the on
            // facts only at 1-obj; at 1-call the off run merges every caller
            // under the single call-site context, and all-static separates
            // them by creation (a precision gain, not a loss)
            assertEquals(Set.of(), minus(off.facts(), on.facts()), "lost facts, " + options);
        }
        assertEquals(0, on.demotions(), options);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        // every call of lambda$make$ enters it under a creation context
        assertEquals(Set.of(true), pta.getCSCallGraph().edges()
                .filter(e -> e.getCallee().getMethod().getName().startsWith("lambda$make$"))
                .map(e -> LambdaCreation.isContext(e.getCallee().getContext()))
                .collect(Collectors.toSet()), options);
        assertEquals(1, contextsOf(on, "lambda$main$"), options);
        if (!cs.equals("1-type")) {
            // coordinator ruling (s118): skipped at 1-type, where User.go has
            // one context for all users, so the off run already merges the
            // returns of every user (the same reason holds for atPB)
            assertEquals(Set.of("A", "B"), on.at("atPA"), options);
            assertEquals(Set.of("A", "B"), on.at("atPB"), options);
        }
        if (cs.equals("1-type")) {
            // both holders are made in the same class: one creation
            assertEquals(1, contextsOf(on, "lambda$make$"), options);
            return;
        }
        assertEquals(2, contextsOf(on, "lambda$make$"), options);
        // the free parameter x and the captured t of each creation
        assertEquals(Set.of(Set.of("A", "B"), Set.of("E", "G")),
                parameterUnderCreations(pta, "lambda$make$", 1), options);
        assertEquals(Set.of(Set.of("C"), Set.of("D")),
                parameterUnderCreations(pta, "lambda$make$", 0), options);
        // each caller gets the return values of every call of its creation,
        // and none of the other creation
        assertEquals(Set.of("A", "B"), on.at("atA1"), options);
        assertEquals(Set.of("A", "B"), on.at("atB1"), options);
        assertEquals(Set.of("E", "G"), on.at("atE2"), options);
        assertEquals(Set.of("E", "G"), on.at("atG2"), options);
        if (cs.equals("1-obj")) {
            // the precision cost: without the option each caller is apart
            assertEquals(Set.of("A"), off.at("atA1"), options);
            assertEquals(Set.of("G"), off.at("atG2"), options);
        }
    }

    private static long contextsOf(LambdaCreationContextsTest.Run run, String name) {
        return run.created().stream()
                .filter(m -> m.getMethod().getName().startsWith(name)).count();
    }

    /**
     * @return per creation context, the classes of the objects of the
     * parameter {@code index} of the method {@code name}
     */
    private static Set<Set<String>> parameterUnderCreations(
            PointerAnalysisResult pta, String name, int index) {
        Set<Set<String>> result = Sets.newSet();
        for (CSVar csVar : pta.getCSVars()) {
            Var var = csVar.getVar();
            JMethod method = var.getMethod();
            PointsToSet pts = csVar.getPointsToSet();
            if (method.getName().startsWith(name)
                    && LambdaCreation.isContext(csVar.getContext())
                    && method.getIR().getParam(index).equals(var) && pts != null) {
                result.add(pts.objects()
                        .map(o -> o.getObject().getType().getName())
                        .map(t -> t.substring(t.indexOf('$') + 1))
                        .collect(Collectors.toSet()));
            }
        }
        return result;
    }

    // ---------- demoted bodies with free parameters ----------

    /**
     * A body with a free parameter that a constructor reference demotes,
     * called by a call site's own call and through a method reference that
     * passes the argument.
     */
    static final String DEM = """
                public static class E {}
                public static class G {}
                interface One { Object apply(Object o); }
                interface H2 { Object of(One g, Object x); }
                static class Holder {
                    final Object tag;
                    Holder(Object tag) { this.tag = tag; }
                    One make() {
                        Object t = tag;
                        return x -> { F k = Box::new; Box b = (Box) k.get(); b.f = x; atT(t);
                            return b.f; };
                    }
                }
                static class Caller {
                    Object chained(H2 h, One g, Object x) { return h.of(g, x); }
                    Object direct(One g, Object x) { return g.apply(x); }
                }
                static void atT(Object o) { see("atT", o); }
                static void atA(Object o) { see("atA", o); }
                static void atB(Object o) { see("atB", o); }
                static void atE(Object o) { see("atE", o); }
                static void atG(Object o) { see("atG", o); }
                public static void main(String[] args) {
                    One g1 = new Holder(new C()).make();
                    One g2 = new Holder(new D()).make();
                    atA(new Caller().chained(One::apply, g1, new A()));
                    atB(new Caller().direct(g1, new B()));
                    atE(new Caller().chained(One::apply, g2, new E()));
                    atG(new Caller().direct(g2, new G()));
                }
            """;

    /**
     * The edges that replace the calls of a demoted body pass the arguments
     * of both forms of call to its free parameter: the box of each caller
     * holds that caller's argument.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-obj, cast", "1-obj, client+cast",
            "1-call, ''", "1-call, client", "1-type, ''", "1-type, client"})
    void demotedBodiesPassTheFreeArguments(String cs, String extra) throws Exception {
        LambdaCreationContextsTest.compile(dir, "Dem", "", DEM);
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Dem");
        String options = options(cs, extra);
        LambdaCreationContextsTest.Run off = solve("Dem", options, false);
        LambdaCreationContextsTest.Run on = solve("Dem", options, ALL_STATIC);
        assertSound(off, on, real, options);
        assertEquals(Set.of(), minus(real, on.seen()), "real effects, " + options);
        assertEquals(Set.of(), minus(off.facts(), on.facts()), "lost facts, " + options);
        for (String at : new String[]{"atA", "atB", "atE", "atG"}) {
            assertTrue(on.at(at).contains(at.substring(2)), at + " " + options);
        }
        assertEquals(Set.of("C", "D"), on.at("atT"), options);
        assertEquals(cs.equals("1-type") ? 1 : 2, on.demotions(), options);
        assertTrue(on.demoted().stream().allMatch(
                m -> m.getName().startsWith("lambda$make$")), options);
    }

    // ---------- the fixtures of the option value true ----------

    /**
     * The programs of {@link LambdaCreationContextsTest} lose nothing real
     * under {@code all-static}, with the verify mode on.
     */
    @ParameterizedTest
    @CsvSource({"Two, 1-obj, ''", "Two, 1-call, client", "Gain, 1-obj, client",
            "Gain, 1-type, ''", "Ctor, 1-obj, ''", "Ctor, 1-call, client", "Chain, 1-obj, client",
            "Chain, 1-call, ''", "Forms, 1-obj, client", "Forms, 1-type, ''",
            "Late, 1-obj, client", "Nest, 1-obj, client", "Priv, 1-obj, ''",
            "Priv, 1-call, client"})
    void fixturesOfTrueStaySound(String main, String cs, String extra) throws Exception {
        String source = switch (main) {
            case "Two" -> LambdaCreationContextsTest.TWO;
            case "Gain" -> LambdaCreationContextsTest.GAIN
                    + "    public static void main(String[] args) { Cr.run(); }\n";
            case "Ctor" -> LambdaCreationContextsTest.ctor();
            case "Chain" -> LambdaCreationContextsTest.CHAIN;
            case "Forms" -> LambdaCreationContextsTest.FORMS.formatted(
                    LambdaCreationContextsTest.hops("demote", 30)
                            + LambdaCreationContextsTest.hops("late", 1)
                            + LambdaCreationContextsTest.hops("direct", 1)
                            + LambdaCreationContextsTest.hops("chain", 30));
            case "Late" -> LambdaCreationContextsTest.LATE;
            case "Nest" -> LambdaCreationContextsTest.NEST;
            case "Priv" -> LambdaCreationContextsTest.PRIV.formatted(
                    LambdaCreationContextsTest.hops("demote", 1)
                            + LambdaCreationContextsTest.hops("late", 30));
            default -> throw new IllegalArgumentException(main);
        };
        LambdaCreationContextsTest.compile(dir, main,
                main.equals("Priv") ? "import java.security.*;\n" : "", source);
        Set<String> real = LambdaCreationContextsTest.execute(dir, main);
        String options = options(cs, extra);
        LambdaCreationContextsTest.Run off = solve(main, options, false);
        LambdaCreationContextsTest.Run on = solve(main, options, ALL_STATIC);
        assertSound(off, on, real, main + " " + options);
    }

    // ---------- the option value ----------

    @Test
    void valuesOfTheOption() throws IOException {
        assertNull(LambdaCreationContexts.ruleOf("x", false));
        assertEquals(LambdaCreationContexts.Rule.ALL_CAPTURED,
                LambdaCreationContexts.ruleOf("x", true));
        assertEquals(LambdaCreationContexts.Rule.ALL_STATIC,
                LambdaCreationContexts.ruleOf("x", "all-static"));
        for (Object wrong : new Object[]{"true", "all", 1, null}) {
            AnalysisException thrown = assertThrows(AnalysisException.class,
                    () -> LambdaCreationContexts.ruleOf("x", wrong));
            assertTrue(thrown.getMessage().contains("is false, true or all-static"),
                    thrown.getMessage());
        }
        LambdaCreationContextsTest.compile(dir, "Free", "", FREE);
        Throwable failed = assertThrows(Throwable.class,
                () -> solve("Free", "cs:1-obj;", "static"));
        boolean named = false;
        for (Throwable t = failed; t != null; t = t.getCause()) {
            named |= t.getMessage() != null && t.getMessage().contains("all-static, not static");
        }
        assertTrue(named, failed.toString());
    }
}
