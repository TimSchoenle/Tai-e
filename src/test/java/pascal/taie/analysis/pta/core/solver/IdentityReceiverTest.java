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
import pascal.taie.ir.exp.ClassLiteral;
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
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code identity-call-receiver}: a call of a method that returns its
 * receiver gives back the receivers of that call. The results are compared
 * with what the calls of the program {@code IdentityReceivers} give back on
 * the JVM of the test.
 */
class IdentityReceiverTest {

    private static final String DIR = "identity";

    private static final String MAIN = "IdentityReceivers";

    private static final String BASE = "identity-call-passthrough:";

    private static final String OPTION = "identity-call-receiver:true";

    private static final Set<String> A = Set.of("RecA");

    private static final Set<String> B = Set.of("RecB");

    private static final Set<String> AB = Set.of("RecA", "RecB");

    private static final Set<String> CLASSES = Set.of("class RecA", "class RecB");

    @TempDir
    private Path classes;

    @Test
    void shapes() {
        run("none");
        Map.of("<Rec: Rec me()>", true,
                "<Rec: Rec checked(java.lang.Class)>", true,
                "<Rec: Rec hidden()>", true,
                "<java.lang.Class: java.lang.Class asSubclass(java.lang.Class)>", true,
                "<Rec: Rec open()>", false,
                "<Rec: Rec either(Rec,boolean)>", false,
                "<Rec: void run()>", false,
                "<IdentityReceivers: void main(java.lang.String[])>", false)
                .forEach((signature, expected) -> assertEquals(expected,
                        IdentityReturns.isReceiver(method(signature)), signature));
    }

    @Test
    void offMergesTheReceiversOfAllCallers() {
        Snapshot off = run("lambda");
        assertEquals(AB, off.result("me#0"));
        assertEquals(AB, off.result("checked#1"));
        assertTrue(off.result("asSubclass#0").containsAll(CLASSES), off.results()::toString);
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void onGivesBackTheReceiversOfTheCall(boolean hubs) {
        Snapshot on = hubs ? run("lambda", OPTION, "call-batching:batched", "call-hubs:true")
                : run("lambda", OPTION);
        assertEquals(A, on.result("me#0"));
        assertEquals(B, on.result("me#1"));
        assertEquals(AB, on.result("me#2"));
        assertEquals(B, on.result("me#4"));
        assertEquals(A, on.result("checked#0"));
        assertEquals(B, on.result("checked#1"));
        assertEquals(Set.of("class RecA"), on.result("asSubclass#0"));
        assertEquals(Set.of("class RecB"), on.result("asSubclass#1"));
        // a class overrides it: the return of each target, as before
        Snapshot off = run("lambda");
        for (String same : new String[] {"open#0", "open#1", "either#0"}) {
            assertEquals(off.result(same), on.result(same), same);
        }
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
        assertFalse(real.isEmpty());
        real.forEach((call, given) ->
                assertTrue(on.result(call).containsAll(given), () -> call + " gives " + given
                        + ", the analysis " + on.result(call)));
    }

    @Test
    void needsThePassingOfVirtualCalls() {
        Throwable thrown = assertThrows(Throwable.class, () -> run("exact", OPTION));
        assertTrue(Stream.iterate(thrown, Objects::nonNull, Throwable::getCause)
                .anyMatch(t -> t instanceof ConfigException
                        && t.getMessage().startsWith("identity-call-receiver")), thrown::toString);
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
        String[] options = new String[3 + more.length];
        options[0] = BASE + mode + ";pfg-transfer-union:true";
        options[1] = "reflection-inference:string-constant"; // class literals
        options[2] = "only-app:false"; // the body of asSubclass
        System.arraycopy(more, 0, options, 3, more.length);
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
            if (stmt instanceof Invoke invoke && invoke.getResult() != null) {
                String name = invoke.getMethodRef().getName();
                results.put(name + "#" + (seen.merge(name, 1, Integer::sum) - 1),
                        names(pta.getPointsToSet(invoke.getResult())));
            }
        }
        return new Snapshot(edges, pointsTo, results);
    }

    private static Set<String> names(Set<Obj> objs) {
        return objs.stream()
                .map(o -> o.getAllocation() instanceof ClassLiteral literal
                        ? "class " + literal.getTypeValue().getName() : o.getType().getName())
                .collect(Collectors.toCollection(Sets::newSet));
    }
}
