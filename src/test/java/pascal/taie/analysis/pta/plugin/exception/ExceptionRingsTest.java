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

package pascal.taie.analysis.pta.plugin.exception;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.util.collection.Maps;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Collection;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.regex.Pattern;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code exception-rings} on random programs whose methods call each
 * other in circles, inside and outside of handlers, call through functions
 * that a handler makes, call by reflection and start classes that fail: every
 * variable, every method and every statement holds what it holds without the
 * option.
 */
class ExceptionRingsTest {

    private static final int PROGRAMS = 3;

    private static final int METHODS = 12;

    private static final int LATE_CALLS = 7000;

    private static final int WIDE = 60;

    private static final int SITES = 6;

    @ParameterizedTest
    @ValueSource(strings = {
            "only-app:false;cs:ci;",
            "only-app:true;cs:1-call;",
            "only-app:false;cs:ci;collect-throw-results:false;",
            "only-app:true;cs:1-call;collect-throw-results:false;call-batching:batched;call-hubs:true;",
            "only-app:true;cs:1-obj;merge-exception-objects:false;",
            "only-app:true;cs:ci;class-start-exceptions:true;collect-throw-results:false;",
            "only-app:true;cs:1-call;class-start-exceptions:true;call-batching:batched;call-hubs:true;",
    })
    void ringsGiveTheSameResult(String options, @TempDir Path dir) throws IOException {
        int most = 0;
        int builds = 0;
        for (int seed = 0; seed < PROGRAMS; ++seed) {
            String name = "Rings" + seed;
            Path file = dir.resolve(name + ".java");
            Files.writeString(file, program(name, new Random(seed)));
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                    "-nowarn", "-Xlint:none", "--release", "8", "-d", dir.toString(), file.toString()));
            Recorder off = solve(dir, name, options);
            Recorder on = solve(dir, name, options + "exception-rings:true;");
            String label = name + " " + options;
            assertEquals(0, off.largestRing);
            assertTrue(on.result.values().stream().anyMatch(text -> text.contains("$A")), label);
            most = Math.max(most, on.largestRing);
            builds = Math.max(builds, on.ringBuilds);
            off.result.forEach((key, value) -> assertEquals(value, on.result.get(key), label + " " + key));
            assertEquals(off.result.keySet(), on.result.keySet(), label);
            assertEquals(off.libraryPlaces, on.libraryPlaces, label);
            assertEquals(off.librarySum, on.librarySum, label);
        }
        assertTrue(most > 1, "no ring of several methods");
        assertTrue(builds > 1, "new edges never joined methods to a ring");
    }

    /**
     * Many methods that let out the same many exceptions, all behind a few
     * reflective calls with handlers: the exceptions must not go to the
     * wrapper of each call once for each method.
     */
    @ParameterizedTest
    @ValueSource(strings = {
            "only-app:true;cs:ci;collect-throw-results:false;merge-exception-objects:true;",
            "only-app:true;cs:ci;collect-throw-results:false;merge-exception-objects:false;",
    })
    void wideReflectiveCallsTakeExceptionsOverTogether(String options, @TempDir Path dir)
            throws IOException {
        Path file = dir.resolve("RingsWide.java");
        Files.writeString(file, wideProgram());
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "8", "-d", dir.toString(), file.toString()));
        Recorder off = solve(dir, "RingsWide", options);
        Recorder on = solve(dir, "RingsWide", options + "exception-rings:true;");
        off.result.forEach((key, value) -> assertEquals(value, on.result.get(key), key));
        assertEquals(off.result.keySet(), on.result.keySet());
        assertEquals(off.librarySum, on.librarySum);
        // the cause of the wrapper of each call
        List<String> causes = on.result.entrySet().stream()
                .filter(e -> e.getKey().contains("WrappedExceptionObj") && !e.getKey().contains("/"))
                .map(Map.Entry::getValue).toList();
        assertEquals(SITES, causes.size(), () -> String.join("\n", on.result.keySet()));
        for (String cause : causes) {
            for (int i = 0; i < WIDE; ++i) {
                assertTrue(Pattern.compile("RingsWide\\$E" + i + "\\D").matcher(cause).find(),
                        "E" + i + " is not in " + cause);
                // only one of the methods throws it
                assertTrue(Pattern.compile("RingsWide\\$Own" + i + "\\D").matcher(cause).find(),
                        "Own" + i + " is not in " + cause);
            }
        }
        long each = (long) SITES * WIDE * WIDE;
        System.out.println("wide: " + on.moved + " one by one, " + on.copied
                + " with a copy, " + on.flushes + " flushes; one by one for each method: " + each);
        assertTrue(on.moved < each / 10, on.moved + " of " + each);
    }

    private static String wideProgram() {
        StringBuilder s = new StringBuilder("import java.lang.reflect.*;\npublic class RingsWide {\n");
        for (int i = 0; i < WIDE; ++i) {
            s.append("static class E").append(i).append(" extends RuntimeException {}\n")
                    .append("static class Own").append(i).append(" extends RuntimeException {}\n")
                    .append("public static class T").append(i).append(" { public void call() { if (n == ")
                    .append(i).append(") { throw new Own").append(i).append("(); } all(); } }\n");
        }
        s.append("static int n;\nstatic void sink(Object x) {}\nstatic void all() { switch (n) {\n");
        for (int i = 0; i < WIDE; ++i) {
            s.append("case ").append(i).append(": throw new E").append(i).append("();\n");
        }
        s.append("} }\n");
        for (int i = 0; i < SITES; ++i) {
            s.append("static void site").append(i).append("(Method m, Object o) throws Exception {\n"
                    + "try { m.invoke(o); } catch (InvocationTargetException e) { sink(e); } }\n");
        }
        s.append("static Object[] objects = new Object[1];\nstatic Method[] methods = new Method[1];\n");
        for (int i = 0; i < WIDE; ++i) {
            s.append("static void add").append(i).append("() throws Exception { objects[0] = new T")
                    .append(i).append("(); methods[0] = T").append(i).append(".class.getMethod(\"call\"); }\n");
        }
        s.append("public static void main(String[] a) throws Exception {\n");
        for (int i = 0; i < WIDE; ++i) {
            s.append("add").append(i).append("();\n");
        }
        for (int i = 0; i < SITES; ++i) {
            s.append("site").append(i).append("(methods[0], objects[0]);\n");
        }
        return s.append("}\n}\n").toString();
    }

    /**
     * Many calls of {@code Object.clone()} that throw by themselves, by call
     * statements and by reflection: the exceptions go on when the work-list
     * is empty, all together, not call by call.
     */
    @Test
    void exceptionsOfCloneCallsGoOnTogether(@TempDir Path dir) throws IOException {
        Path file = dir.resolve("RingsClones.java");
        Files.writeString(file, cloneProgram());
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "8", "-d", dir.toString(), file.toString()));
        String options = "only-app:false;cs:ci;collect-throw-results:false;"
                + "copies-per-call-site:true;clone-checks-cloneable:true;";
        Recorder off = solve(dir, "RingsClones", options);
        Recorder on = solve(dir, "RingsClones", options + "exception-rings:true;");
        off.result.forEach((key, value) -> assertEquals(value, on.result.get(key), key));
        assertEquals(off.result.keySet(), on.result.keySet());
        assertEquals(off.librarySum, on.librarySum);
        for (int i = 0; i < WIDE; ++i) {
            String sink = "<RingsClones: void sink" + i + "(java.lang.Object)>/";
            assertTrue(on.result.entrySet().stream().anyMatch(e -> e.getKey().startsWith(sink)
                    && e.getValue().contains("CloneNotSupportedException")), sink);
        }
        assertEquals(WIDE, on.result.entrySet().stream()
                .filter(e -> e.getKey().contains("WrappedExceptionObj") && !e.getKey().contains("/")
                        && e.getValue().contains("CloneNotSupportedException")).count());
        System.out.println("clones: " + on.flushes + " flushes for " + 2 * WIDE + " calls");
        assertTrue(on.flushes < WIDE / 2, on.flushes + " flushes");
    }

    private static String cloneProgram() {
        StringBuilder s = new StringBuilder("import java.lang.reflect.*;\npublic class RingsClones {\n");
        for (int i = 0; i < WIDE; ++i) {
            s.append("static void sink").append(i).append("(Object x) {}\n")
                    .append("void call").append(i).append("() { try { super.clone(); }"
                            + " catch (CloneNotSupportedException e) { sink").append(i).append("(e); } }\n")
                    .append("static void reflect").append(i).append("(Object o) throws Exception {"
                            + " Object.class.getDeclaredMethod(\"clone\").invoke(o); }\n");
        }
        s.append("public static void main(String[] a) throws Exception {\n"
                + "RingsClones one = new RingsClones();\n");
        for (int i = 0; i < WIDE; ++i) {
            s.append("one.call").append(i).append("();\nreflect").append(i).append("(one);\n");
        }
        return s.append("}\n}\n").toString();
    }

    private static Recorder solve(Path dir, String main, String options) {
        Recorder.last = null;
        // the errors of failed class starts are modelled for newer libraries only
        String java = options.contains("class-start") ? "17" : "8";
        Main.main("-java", java, "-cp", dir.toString(), "-m", main, "-a",
                "pta=implicit-entries:false;handle-invokedynamic:true;"
                        + "distinguish-string-constants:all;reflection-inference:string-constant;"
                        + options + "plugins:[" + Recorder.class.getName() + "];");
        assertNotNull(Recorder.last, "no run recorded for " + main);
        return Recorder.last;
    }

    /**
     * Each method calls others at random, so that most are in circles, some of
     * which come to be only by a call that a handler makes.
     */
    private static String program(String name, Random random) {
        StringBuilder s = new StringBuilder("public class " + name + " {\n"
                + "static class A extends RuntimeException { A() {} A(Throwable t) { super(t); } void late(Object x) {} }\n"
                + "static class B extends A { void late(Object x) {\n"
                // only a caught B brings these edges, so they come after the rings
                // were found, and enough of them that they are found again
                + ("m" + random.nextInt(METHODS) + "(x);\n").repeat(LATE_CALLS)
                + "} }\n"
                + "static class C extends RuntimeException {}\n"
                + "interface F { void f(Object x); }\n"
                + "static F field = x -> {};\n"
                + "static Object[] seen = new Object[1];\n");
        for (int i = 0; i < 3; ++i) {
            s.append("static class Start").append(i).append(" { static Object o; static { if (seen != null) throw new ")
                    .append("ABC".charAt(i)).append("(); } static void run() {} }\n");
        }
        for (int m = 0; m < METHODS; ++m) {
            s.append("public static void m").append(m).append("(Object x) {\n");
            if (random.nextInt(3) == 0) {
                s.append("if (x == null) throw new ").append("ABC".charAt(random.nextInt(3))).append("();\n");
            }
            for (int i = 1 + random.nextInt(4); i > 0; --i) {
                String call = switch (random.nextInt(9)) {
                    case 0 -> "field.f(x);";
                    case 1 -> "Start" + random.nextInt(3) + ".run();";
                    case 2 -> "x = Start" + random.nextInt(3) + ".o;";
                    case 3 -> "try { Class.forName(\"" + name + "\").getMethod(\"m" + random.nextInt(METHODS)
                            + "\", Object.class).invoke(null, x); } catch (NoSuchMethodException | ClassNotFoundException"
                            + " | IllegalAccessException e) { x = e; }"
                            + " catch (java.lang.reflect.InvocationTargetException e) { x = e.getCause(); }";
                    default -> "m" + random.nextInt(METHODS) + "(x);";
                };
                s.append(switch (random.nextInt(6)) {
                    case 0 -> "try { " + call + " } catch (A e) { seen[0] = e; e.late(x); }\n";
                    case 1 -> "try { " + call + " } catch (C e) { field = y -> m" + random.nextInt(METHODS) + "(e); }\n";
                    case 2 -> "try { " + call + " } catch (B e) { throw new A(e); }\n";
                    case 3 -> "try { " + call + " } catch (Error e) { seen[0] = e; m" + random.nextInt(METHODS) + "(e); }\n";
                    default -> call + "\n";
                });
            }
            s.append("}\n");
        }
        s.append("public static void main(String[] a) {\n");
        for (int m = 0; m < METHODS; m += 3) {
            s.append("try { m").append(m).append("(a); } catch (Throwable e) { seen[0] = e; }\n");
        }
        return s.append("}\n}\n").toString();
    }

    /**
     * Keeps every set that is not empty, by the text of its place.
     */
    public static class Recorder implements Plugin {

        private static Recorder last;

        /**
         * The places outside of the program that hold anything, and a sum of
         * hashes over them and what they hold.
         */
        private int libraryPlaces;

        private long librarySum;

        private final Map<String, String> result = Maps.newOrderedMap();

        private final Map<Object, Long> hashes = new IdentityHashMap<>();

        private int largestRing;

        private int ringBuilds;

        private long moved;

        private long copied;

        private int flushes;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            solver.getCSManager().getCSVars().forEach(csVar ->
                    put(csVar.getVar().getMethod() + "/" + csVar, solver.getPointsToSetOf(csVar).getObjects()));
            solver.getCSManager().getInstanceFields().forEach(field ->
                    put(field.toString(), solver.getPointsToSetOf(field).getObjects()));
            int ring = ExceptionAnalysisAccess.of(solver).largestRing;
            int builds = ExceptionAnalysisAccess.of(solver).ringBuilds;
            moved = ExceptionAnalysisAccess.of(solver).movedExceptions;
            copied = ExceptionAnalysisAccess.of(solver).copiedExceptions;
            flushes = ExceptionAnalysisAccess.of(solver).flushes;
            boolean ofStatements = solver.getOptions().getBoolean("collect-throw-results");
            for (CSMethod csMethod : solver.getCallGraph()) {
                put("called " + csMethod, csMethod.getEdges());
                CSMethodThrowResult thrown = csMethod.getThrowResult();
                if (thrown != null) {
                    put("uncaught " + csMethod, thrown.mayThrowUncaught());
                    if (ofStatements) {
                        for (Stmt stmt : csMethod.getMethod().getIR()) {
                            put("thrown " + csMethod + " " + stmt, thrown.mayThrowExplicitly(stmt));
                        }
                    }
                }
            }
            hashes.clear();
            solver = null; // the run before must not stay in memory
            largestRing = ring;
            ringBuilds = builds;
            last = this;
        }

        private void put(String place, Collection<?> held) {
            if (held.isEmpty()) {
                return;
            }
            if (place.contains("Rings")) {
                result.merge(place, held.stream().map(String::valueOf).sorted().toList().toString(),
                        String::concat);
                return;
            }
            long sum = 0;
            for (Object one : held) {
                sum += hashes.computeIfAbsent(one, o -> hash(o.toString()));
            }
            ++libraryPlaces;
            librarySum += hash(place + " " + held.size() + " " + sum);
        }

        private static long hash(String text) {
            long hash = 1;
            for (int i = 0; i < text.length(); ++i) {
                hash = (hash + text.charAt(i)) * 0x9E3779B97F4A7C15L;
                hash ^= hash >>> 29;
            }
            return hash;
        }
    }
}
