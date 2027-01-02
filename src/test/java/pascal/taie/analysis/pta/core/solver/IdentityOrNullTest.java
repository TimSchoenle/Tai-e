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
package pascal.taie.analysis.pta.core.solver;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import javax.tools.ToolProvider;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code identity-call-or-null}: a call of a method that returns its
 * parameter or null gives back the argument of that call. The results are
 * compared with what the calls of the program {@code IdentityOrNull} give
 * back on the JVM of the test.
 */
class IdentityOrNullTest {

    private static final String DIR = "identity";

    private static final String MAIN = "IdentityOrNull";

    private static final String BASE = "identity-call-passthrough:";

    private static final String OPTION = "identity-call-or-null:true";

    private static final Set<String> A = Set.of("ObA");

    private static final Set<String> B = Set.of("ObB");

    /** The calls that the option leaves as they are. */
    private static final String[] OTHERS = {"mask#0", "mask#1", "changed#0", "open#0",
            "otherWhenRefused#0", "either#0", "cast#0"};

    @TempDir
    private Path classes;

    @Test
    void shapes() {
        run("none");
        Map.ofEntries(Map.entry("java.lang.Object unmask(java.lang.Object)", 0),
                Map.entry("java.lang.Object early(java.lang.Object,boolean)", 0),
                Map.entry("java.lang.Object fixed(java.lang.Object)", 0),
                Map.entry("java.lang.Object nullWhenRefused(java.lang.Object,boolean)", 0),
                Map.entry("java.lang.Object mask(java.lang.Object)", IdentityReturns.NONE),
                Map.entry("java.lang.Object changed(java.lang.Object,boolean)", IdentityReturns.NONE),
                Map.entry("java.lang.Object open(java.lang.Object)", IdentityReturns.NONE),
                Map.entry("java.lang.Object otherWhenRefused(java.lang.Object,boolean)",
                        IdentityReturns.NONE),
                Map.entry("java.lang.Object either(java.lang.Object,java.lang.Object,boolean)",
                        IdentityReturns.NONE),
                Map.entry("Ob cast(java.lang.Object)", IdentityReturns.NONE),
                Map.entry("java.lang.Object nothing(java.lang.Object)", IdentityReturns.NONE))
                .forEach((name, expected) -> {
                    JMethod method = method("<Masks: " + name + ">");
                    assertEquals(expected, IdentityReturns.paramOrNullOf(method), name);
                    assertEquals(IdentityReturns.NONE, IdentityReturns.paramOf(method), name);
                });
    }

    @Test
    void offMergesTheArgumentsOfAllCallers() {
        Snapshot off = run("lambda");
        Set<String> all = Set.of("ObA", "ObB", "Key");
        assertEquals(all, off.result("unmask#0"));
        assertEquals(all, off.result("unmask#1"));
        assertEquals(Set.of("ObA", "ObB"), off.result("early#0"));
        assertEquals(Set.of("ObA", "ObB"), off.result("fixed#1"));
        assertEquals(all, off.result("apply#0"));
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void onGivesBackTheArgumentOfTheCall(boolean hubs) {
        List<String> options = new ArrayList<>(hubs
                ? List.of("call-batching:batched", "call-hubs:true") : List.of());
        Snapshot off = run("lambda", options.toArray(String[]::new));
        options.add(OPTION);
        Snapshot on = run("lambda", options.toArray(String[]::new));
        for (String call : List.of("unmask", "early", "fixed", "nullWhenRefused", "apply")) {
            assertEquals(A, on.result(call + "#0"), call);
            assertEquals(B, on.result(call + "#1"), call);
        }
        for (String same : OTHERS) {
            assertEquals(off.result(same), on.result(same), same);
        }
    }

    @Test
    void exactLeavesVirtualAndLambdaCalls() {
        Snapshot off = run("exact");
        Snapshot on = run("exact", OPTION);
        assertEquals(A, on.result("unmask#0"));
        assertEquals(off.result("fixed#0"), on.result("fixed#0"));
        assertTrue(on.result("apply#0").containsAll(Set.of("ObA", "ObB")));
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci", "cs:1-obj"})
    void neverAddsAFactAndKeepsEveryRealOne(String cs) throws Exception {
        Snapshot off = run("lambda", cs);
        Snapshot on = run("lambda", cs, OPTION);
        assertTrue(off.edges().containsAll(on.edges()));
        on.pointsTo().forEach((var, objs) ->
                assertTrue(off.pointsTo().get(var).containsAll(objs), var));
        Map<String, Set<String>> real = realResults();
        // the ways that no longer give back the argument do run
        assertEquals(Set.of("Key"), real.get("mask#1"));
        assertEquals(Set.of("ObC"), real.get("changed#0"));
        assertEquals(Set.of("ObA", "ObC"), real.get("open#0"));
        assertEquals(Set.of("ObA", "ObC"), real.get("otherWhenRefused#0"));
        real.forEach((call, given) ->
                assertTrue(on.result(call).containsAll(given), () -> call + " gives " + given
                        + ", the analysis " + on.result(call)));
    }

    @Test
    void needsThePassingOfArguments() {
        Throwable thrown = assertThrows(Throwable.class, () -> run("none", OPTION));
        assertTrue(Stream.iterate(thrown, Objects::nonNull, Throwable::getCause)
                .anyMatch(t -> t instanceof ConfigException
                        && t.getMessage().startsWith("identity-call-or-null")), thrown::toString);
    }

    /**
     * @return per call of {@code main} the classes that it gave back in runs
     * of the program with and without an argument
     */
    @SuppressWarnings("unchecked")
    private Map<String, Set<String>> realResults() throws Exception {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-d", classes.toString(), "src/test/resources/pta/" + DIR + "/" + MAIN + ".java"));
        try (URLClassLoader loader = new URLClassLoader(new URL[] {classes.toUri().toURL()},
                ClassLoader.getPlatformClassLoader())) {
            Class<?> program = loader.loadClass(MAIN);
            Method main = program.getMethod("main", String[].class);
            main.invoke(null, (Object) new String[0]);
            main.invoke(null, (Object) new String[] {"x"});
            Field notes = program.getDeclaredField("NOTES");
            notes.setAccessible(true);
            return (Map<String, Set<String>>) notes.get(null);
        }
    }

    private static JMethod method(String signature) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getMethod(signature),
                signature);
    }

    private record Snapshot(Set<String> edges, Map<String, Set<String>> pointsTo,
                            Map<String, Set<String>> results) {

        Set<String> result(String call) {
            return Objects.requireNonNull(results.get(call), call);
        }
    }

    private static Snapshot run(String mode, String... more) {
        String[] options = new String[1 + more.length];
        options[0] = BASE + mode + ";pfg-transfer-union:true";
        System.arraycopy(more, 0, options, 1, more.length);
        Tests.testPTA(false, DIR, MAIN, options);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        CallGraph<Invoke, JMethod> callGraph = pta.getCallGraph();
        Set<String> edges = callGraph.edges()
                .map(e -> e.getCallSite().getContainer() + "[" + e.getCallSite().getIndex()
                        + "] -> " + e.getCallee())
                .collect(Collectors.toSet());
        Map<String, Set<String>> pointsTo = Maps.newMap();
        for (Var var : pta.getVars()) {
            pointsTo.put(var.getMethod() + "/" + var.getName(),
                    pta.getPointsToSet(var).stream().map(Obj::toString).collect(Collectors.toSet()));
        }
        Map<String, Set<String>> results = Maps.newMap();
        Map<String, Integer> seen = Maps.newMap();
        for (Stmt stmt : method("<" + MAIN + ": void main(java.lang.String[])>").getIR()) {
            if (stmt instanceof Invoke invoke && !invoke.isDynamic() && invoke.getResult() != null) {
                String name = invoke.getMethodRef().getName();
                results.put(name + "#" + (seen.merge(name, 1, Integer::sum) - 1),
                        names(pta.getPointsToSet(invoke.getResult())));
            }
        }
        return new Snapshot(edges, pointsTo, results);
    }

    private static Set<String> names(Set<Obj> objs) {
        return objs.stream()
                .map(o -> o.getType().getName())
                .collect(Collectors.toCollection(Sets::newSet));
    }
}
