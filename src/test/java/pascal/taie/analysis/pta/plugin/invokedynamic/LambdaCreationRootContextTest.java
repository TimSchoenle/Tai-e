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
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.AnalysisException;

import java.nio.file.Path;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static pascal.taie.analysis.pta.plugin.invokedynamic.LambdaCreationContextsTest.CLIENT;
import static pascal.taie.analysis.pta.plugin.invokedynamic.LambdaCreationContextsTest.minus;

/**
 * The option {@code lambda-creation-root-context} (s120 fx66): a lambda
 * whose creation is refused as nested enters its static body under the
 * context that the outermost creation of its creation context was made
 * under, instead of under the context of each caller.
 */
class LambdaCreationRootContextTest {

    private static final String VERIFY = "spd.lambda.creation.verify";

    private static final String ALL_STATIC = LambdaCreationContexts.ALL_STATIC_VALUE;

    private static final String ROOT = "lambda-creation-root-context:";

    /** The verifier of LambdaAnalysis, which checks each call's edges again. */
    private static final String LAMBDA_VERIFY = "spd.lambda.verify";

    private static String previousVerify;

    private static String previousLambdaVerify;

    @TempDir
    private Path dir;

    @BeforeAll
    static void verify() {
        previousVerify = System.setProperty(VERIFY, "true");
        previousLambdaVerify = System.setProperty(LAMBDA_VERIFY, "true");
    }

    @AfterAll
    static void restore() {
        restore(VERIFY, previousVerify);
        restore(LAMBDA_VERIFY, previousLambdaVerify);
    }

    private static void restore(String property, String previous) {
        if (previous == null) {
            System.clearProperty(property);
        } else {
            System.setProperty(property, previous);
        }
    }

    /**
     * A chain of two creations: a capturing lambda (outer) made in an
     * instance method of each of two receivers, whose body makes a lambda
     * (middle, kept by nesting 1), whose body makes the inner lambda (refused:
     * nesting 2). The inner lambda is called from three dispatching methods,
     * and once more through a method reference of it.
     */
    private static final String CHAIN = """
                interface Fn { Object apply(Object o); }
                interface Boot { void run(Object c); }
                static Fn F;
                static final class D1 { Object call(Fn f, Object x) { return f.apply(x); } }
                static final class D2 { Object call(Fn f, Object x) { return f.apply(x); } }
                static final class D3 { Object call(Fn f, Object x) { return f.apply(x); } }
                static void atK(Object o) { see("atK", o); }
                static void atC(Object o) { see("atC", o); }
                static void atR(Object o) { see("atR", o); }
                static final class Maker {
                    void make(Object a) {
                        Boot outer = c -> {
                            Boot mid = d -> { F = k -> { atK(k); atC(a); return d; }; };
                            mid.run(c);
                        };
                        outer.run(a);
                    }
                }
                public static void main(String[] args) {
                    new Maker().make(new A());
                    new Maker().make(new B());
                    atR(new D1().call(F, new C()));
                    atR(new D2().call(F, new D()));
                    atR(new D3().call(F, new C()));
                    Fn viaRef = F::apply;
                    atR(viaRef.apply(new D()));
                }
            """;

    /**
     * The root context is the context of the captured variables of the
     * outermost creation, through two creations: one per receiver of
     * {@code make} under 1-obj, so the inner body has exactly the two
     * contexts of its two lambda objects (four callers without the option),
     * and the verifiers of both classes hold, also for the call through the
     * method reference.
     */
    @ParameterizedTest
    @CsvSource({"''", "client"})
    void theRootContextIsThatOfTheOutermostCreation(String extra) throws Exception {
        LambdaCreationContextsTest.compile(dir, "Chain", "", CHAIN);
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Chain");
        String options = options("1-obj", extra, "0") + "lambda-creation-nesting:1;";
        Solved off = solve("Chain", options);
        Solved on = solve("Chain", options + ROOT + "true;");
        assertSound(off.run(), on.run(), real, options);
        assertEquals(4, off.contexts().size(), "off: " + off.contexts() + ", " + options);
        assertEquals(2, on.lambdaObjects(), options);
        assertEquals(2, on.contexts().size(), "on: " + on.contexts() + ", " + options);
        assertTrue(on.names().stream().allMatch(c -> c.contains("new Chain$Maker")),
                "on: " + on.contexts() + ", " + options);
        assertFalse(on.contexts().stream().anyMatch(LambdaCreation::isContext), options);
        assertEquals(Set.of("C", "D"), on.run().at("atK"), options);
        assertEquals(Set.of("A", "B"), on.run().at("atC"), options);
    }

    /**
     * The shape of the archetype tables: a static method reference (the
     * outer creation, whose body gets a creation context) calls a static
     * helper that inherits that context and creates a capturing lambda
     * (inner) there; the inner lambda is stored and then called through the
     * functional interface from three dispatching methods, each under its
     * own caller context. {@code twice} makes two outer creations, so the
     * inner lambda has two lambda objects.
     */
    private static String sulfur(String name) {
        return """
                    interface Fn { Object apply(Object o); }
                    interface Boot { void run(Object c); }
                    static Fn F;
                    static Fn G;
                    static final class D1 { Object call(Fn f, Object x) { return f.apply(x); } }
                    static final class D2 { Object call(Fn f, Object x) { return f.apply(x); } }
                    static final class D3 { Object call(Fn f, Object x) { return f.apply(x); } }
                    static void atK(Object o) { see("atK", o); }
                    static void atC(Object o) { see("atC", o); }
                    static void atR(Object o) { see("atR", o); }
                    static void bootstrap(Object c) { register(c); }
                    static void register(Object c) { F = k -> { atK(k); atC(c); return k; }; }
                    public static void main(String[] args) {
                        Boot boot = %1$s::bootstrap;
                        boot.run(new A());
                        G = F;
                        Boot again = %1$s::bootstrap;
                        again.run(new A());
                        atR(new D1().call(G, new B()));
                        atR(new D2().call(F, new C()));
                        atR(new D3().call(F, new D()));
                    }
                """.formatted(name);
    }

    /**
     * The same calls, with the inner lambda created in the outer body itself
     * (refused as nested when the nesting limit is 0).
     */
    private static final String BODY = """
                interface Fn { Object apply(Object o); }
                interface Boot { void run(Object c); }
                static Fn F;
                static final class D1 { Object call(Fn f, Object x) { return f.apply(x); } }
                static final class D2 { Object call(Fn f, Object x) { return f.apply(x); } }
                static final class D3 { Object call(Fn f, Object x) { return f.apply(x); } }
                static void atK(Object o) { see("atK", o); }
                static void atC(Object o) { see("atC", o); }
                static void atR(Object o) { see("atR", o); }
                public static void main(String[] args) {
                    Boot boot = c -> { F = k -> { atK(k); atC(c); return k; }; };
                    boot.run(new A());
                    atR(new D1().call(F, new B()));
                    atR(new D2().call(F, new C()));
                    atR(new D3().call(F, new D()));
                }
            """;

    /** The inner lambda body: the lambda that calls {@code atK}. */
    private static boolean inner(JMethod m) {
        return m.getName().startsWith("lambda$")
                && m.getIR().invokes(false)
                .anyMatch(i -> i.getMethodRef().getName().equals("atK"));
    }

    /** The contexts of the inner body in the analysis that ran last. */
    private static Set<Context> innerContexts() {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        return pta.getCSCallGraph().reachableMethods()
                .filter(m -> inner(m.getMethod()))
                .map(CSMethod::getContext)
                .collect(Collectors.toSet());
    }

    /**
     * The lambda objects of the inner lambda in the analysis that ran last:
     * the objects that the static field {@code F} holds, one per heap context.
     */
    private static long innerLambdaObjects() {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        return pta.getStaticFields().stream()
                .filter(f -> f.getField().getName().equals("F"))
                .flatMap(f -> f.getPointsToSet().objects())
                .distinct()
                .count();
    }

    private record Solved(LambdaCreationContextsTest.Run run, Set<Context> contexts,
                          long lambdaObjects) {

        /** The contexts as texts, which compare across analyses. */
        Set<String> names() {
            return contexts.stream().map(Object::toString).collect(Collectors.toSet());
        }
    }

    private Solved solve(String main, String options) {
        LambdaCreationContextsTest.Run run = LambdaCreationContextsTest.solve(
                dir.toString(), main, options, ALL_STATIC);
        return new Solved(run, innerContexts(), innerLambdaObjects());
    }

    private static String options(String cs, String extra, String nesting) {
        return "cs:" + cs + ";" + switch (extra) {
            case "" -> "";
            case "client" -> CLIENT;
            case "cast" -> "cast-operand-filter:true;";
            default -> throw new IllegalArgumentException(extra);
        } + switch (nesting) {
            case "0" -> "";
            case "direct" -> "lambda-creation-nesting:1;lambda-creation-nesting-direct:true;";
            default -> throw new IllegalArgumentException(nesting);
        };
    }

    /**
     * @return the call edges and reached methods of the facts of {@code run}
     */
    private static Set<String> callGraph(LambdaCreationContextsTest.Run run) {
        return run.facts().stream()
                .filter(f -> f.startsWith("reached ") || f.matches("^[A-Z]+ .*\\] -> .*"))
                .collect(Collectors.toSet());
    }

    private static void assertSound(LambdaCreationContextsTest.Run off,
                                    LambdaCreationContextsTest.Run on,
                                    Set<String> real, String label) {
        assertEquals(Set.of(), minus(real, off.seen()), "real effects off, " + label);
        assertEquals(Set.of(), minus(real, on.seen()), "real effects on, " + label);
        assertEquals(callGraph(off), callGraph(on), "call graph, " + label);
    }

    /**
     * The archetype shape under a selector whose static calls inherit the
     * caller's context: without the option the inner body runs under each
     * of the three dispatching callers' contexts; with it under one context
     * per lambda object at most (one here: both outer creations were made
     * under the empty context of main), never a creation context; the
     * context-insensitive call graph is the same and nothing real is lost.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, '', 0", "1-obj, client, 0", "1-obj, cast, 0",
            "1-obj, '', direct", "1-obj, client, direct"})
    void theInnerBodyOfAStaticHelperRunsUnderTheRootContext(String cs, String extra,
                                                           String nesting) throws Exception {
        LambdaCreationContextsTest.compile(dir, "Sulfur", "", sulfur("Sulfur"));
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Sulfur");
        String options = options(cs, extra, nesting);
        Solved off = solve("Sulfur", options);
        Solved on = solve("Sulfur", options + ROOT + "true;");
        assertSound(off.run(), on.run(), real, options);
        assertEquals(3, off.contexts().size(), "off: one context per caller, " + options);
        assertEquals(2, on.lambdaObjects(), options);
        assertTrue(on.contexts().size() <= on.lambdaObjects(), options);
        assertEquals(1, on.contexts().size(), "on: " + on.contexts() + ", " + options);
        assertFalse(on.contexts().stream().anyMatch(LambdaCreation::isContext), options);
        assertEquals(Set.of("B", "C", "D"), on.run().at("atK"), options);
        assertEquals(Set.of("A"), on.run().at("atC"), options);
        assertEquals(Set.of("B", "C", "D"), on.run().at("atR"), options);
    }

    /**
     * The inner lambda created in the outer body itself, refused as nested
     * with nesting 0, under selectors of every kind of static context.
     */
    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-call, client"})
    void theInnerBodyOfAnOuterBodyRunsUnderTheRootContext(String cs, String extra)
            throws Exception {
        LambdaCreationContextsTest.compile(dir, "Body", "", BODY);
        Set<String> real = LambdaCreationContextsTest.execute(dir, "Body");
        String options = options(cs, extra, "0");
        Solved off = solve("Body", options);
        Solved on = solve("Body", options + ROOT + "true;");
        assertSound(off.run(), on.run(), real, options);
        assertEquals(3, off.contexts().size(), "off, " + options);
        assertEquals(1, on.lambdaObjects(), options);
        assertEquals(1, on.contexts().size(), "on: " + on.contexts() + ", " + options);
        assertFalse(on.contexts().stream().anyMatch(LambdaCreation::isContext), options);
        assertEquals(Set.of("B", "C", "D"), on.run().at("atK"), options);
        assertEquals(Set.of("A"), on.run().at("atC"), options);
    }

    /**
     * A creation that keeps its nested creation context (direct nesting, the
     * invokedynamic in the outer body) is not refused: the option changes
     * nothing there.
     */
    @Test
    void aKeptNestedCreationIsUnchanged() throws Exception {
        LambdaCreationContextsTest.compile(dir, "Body", "", BODY);
        String options = options("1-obj", "", "direct");
        Solved off = solve("Body", options);
        Solved on = solve("Body", options + ROOT + "true;");
        assertEquals(off.run().facts(), on.run().facts());
        assertEquals(off.run().creations(), on.run().creations());
        assertEquals(off.names(), on.names());
    }

    /**
     * {@code false} is the run without the option, and the option needs
     * {@code lambda-creation-contexts}.
     */
    @Test
    void falseIsTheDefaultAndTheOptionNeedsCreationContexts() throws Exception {
        LambdaCreationContextsTest.compile(dir, "Sulfur", "", sulfur("Sulfur"));
        Solved without = solve("Sulfur", "cs:1-obj;");
        Solved off = solve("Sulfur", "cs:1-obj;" + ROOT + "false;");
        assertEquals(without.run().facts(), off.run().facts());
        assertEquals(without.names(), off.names());
        Throwable failed = assertThrows(Throwable.class,
                () -> LambdaCreationContextsTest.solve(dir.toString(), "Sulfur",
                        "cs:1-obj;" + ROOT + "true;", false));
        boolean named = false;
        for (Throwable t = failed; t != null; t = t.getCause()) {
            named |= t instanceof AnalysisException && t.getMessage() != null
                    && t.getMessage().contains(
                    "lambda-creation-root-context needs lambda-creation-contexts");
        }
        assertTrue(named, failed.toString());
    }
}
