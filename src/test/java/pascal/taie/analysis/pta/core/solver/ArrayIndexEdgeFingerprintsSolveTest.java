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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.MapBasedCSManager;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.lang.reflect.Field;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertIterableEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Solves of random programs, in which arrays are read by many loads (some
 * into one variable, so that an edge is offered twice), with the option
 * {@code array-index-edge-fingerprints} against solves without it: the same
 * call edges and points-to sets in the same order and the same out edges of
 * every pointer, under the selectors ci, 1-obj, 1-call and 1-mixed, with and
 * without {@code pfg-transfer-union}.
 */
class ArrayIndexEdgeFingerprintsSolveTest {

    private static final int LOADS = 300;

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        MapBasedCSManager.setArrayIndexEdgeFingerprints(false);
        Probe.EVENTS.clear();
        World.reset();
    }

    private static String program(String name, Random random) {
        StringBuilder code = new StringBuilder("class " + name + " {\n");
        code.append("  static class T0 {}\n  static class T1 {}\n  static class T2 {}\n")
                .append("  static Object[] late;\n");
        for (int i = 0; i < LOADS; ++i) {
            code.append("  static Object s").append(i).append(";\n");
        }
        code.append("  Object[] own = new Object[1];\n")
                .append("  void read(Object[] a, Object[] b) {\n    Object x;\n");
        for (int e = 0; e < LOADS; ++e) {
            int op = random.nextInt(5);
            String array = random.nextBoolean() ? "a" : "b";
            int at = random.nextInt(3);
            switch (op) {
                case 0 -> code.append("    s").append(e).append(" = ").append(array)
                        .append('[').append(at).append("];\n");
                case 1 -> code.append("    x = ").append(array).append('[').append(at)
                        .append("];\n    s").append(e).append(" = x;\n");
                case 2 -> code.append("    s").append(e).append(" = (T1) ").append(array)
                        .append('[').append(at).append("];\n");
                case 3 -> code.append("    ").append(array).append('[').append(at)
                        .append("] = s").append(random.nextInt(LOADS)).append(";\n");
                default -> code.append("    s").append(e).append(" = own[0];\n");
            }
        }
        code.append("  }\n  public static void main(String[] args) {\n")
                .append("    Object[] p = new Object[3];\n    p[0] = new T0();\n")
                .append("    T1[] q = new T1[3];\n    q[1] = new T1();\n")
                .append("    Object[] r = new T2[3];\n    r[2] = new T2();\n")
                .append("    Object[][] holder = new Object[2][];\n    holder[0] = p;\n")
                .append("    holder[1] = r;\n")
                .append("    " + name + " m = new " + name + "();\n")
                .append("    " + name + " n = new " + name + "();\n")
                .append("    m.own[0] = new T1();\n")
                .append("    m.read(p, q);\n    n.read(q, r);\n    m.read(holder[0], holder[1]);\n")
                .append("    late = (Object[]) s").append(random.nextInt(LOADS)).append(";\n")
                .append("    n.read(late, p);\n")
                .append("  }\n}\n");
        return code.toString();
    }

    private static List<String> solve(String classPath, String main, String options, boolean on) {
        Probe.EVENTS.clear();
        Probe.tagged = 0;
        Main.main("-cp", classPath, "-m", main, "-a",
                "pta=implicit-entries:false;only-app:true;" + options
                        + "array-index-edge-fingerprints:" + on
                        + ";plugins:[" + Probe.class.getName() + "];");
        return List.copyOf(Probe.EVENTS);
    }

    private void compile(String main, int seed) throws IOException {
        Path file = dir.resolve(main + ".java");
        Files.writeString(file, program(main, new Random(seed)));
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "8",
                "-d", dir.toString(), file.toString()));
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;", "cs:1-obj;", "cs:1-call;", "cs:1-mixed;",
            "cs:ci;pfg-transfer-union:true;", "cs:1-obj;pfg-transfer-union:true;",
            "cs:1-call;pfg-transfer-union:true;", "cs:1-mixed;pfg-transfer-union:true;"})
    void solvesKeepFactsAndOrder(String options) throws IOException {
        int tagged = 0;
        for (int seed = 0; seed < 4; ++seed) {
            String main = "A" + seed;
            compile(main, seed);
            List<String> off = solve(dir.toString(), main, options, false);
            assertEquals(0, Probe.tagged, "no tagged table without the option");
            List<String> on = solve(dir.toString(), main, options, true);
            assertTrue(off.size() > LOADS, main);
            assertIterableEquals(off, on, main + " " + options);
            tagged += Probe.tagged;
            // a solve without the option after one with it
            assertIterableEquals(off, solve(dir.toString(), main, options, false));
            assertEquals(0, Probe.tagged);
        }
        assertTrue(tagged > 0, "no tagged table");
    }

    /**
     * Without a word about the option the tables are untagged, also after a
     * solve with it.
     */
    @Test
    void theOptionIsOffByDefault() throws IOException {
        compile("D", 1);
        solve(dir.toString(), "D", "cs:ci;", true);
        assertTrue(Probe.tagged > 0, "tagged with the option");
        Probe.EVENTS.clear();
        Probe.tagged = 0;
        Main.main("-cp", dir.toString(), "-m", "D", "-a",
                "pta=implicit-entries:false;only-app:true;plugins:["
                        + Probe.class.getName() + "];");
        assertEquals(0, Probe.tagged);
        assertTrue(Probe.indexed > 0, "no indexed array index pointer");
    }

    /**
     * Records the events in order, and at the end the out edges of every
     * pointer in order; counts at the end of each phase (before the dedup
     * state is released) the array index pointers with a tagged table.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        static int tagged;

        static int indexed;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EVENTS.add("edge " + edge);
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            StringBuilder line = new StringBuilder("pts " + csVar);
            for (CSObj obj : pts) {
                line.append(' ').append(obj.getIndex());
            }
            EVENTS.add(line.toString());
        }

        @Override
        public void onPhaseFinish() {
            tagged = 0;
            indexed = 0;
            solver.getCSManager().pointers().forEach(pointer -> {
                if (pointer instanceof ArrayIndex) {
                    Object table = dedup(pointer);
                    if (table instanceof int[] ints && ints.length % 2 == 1) {
                        ++tagged;
                    }
                    if (table instanceof byte[] || table instanceof char[]
                            || table instanceof int[]) {
                        ++indexed;
                    }
                }
            });
        }

        @Override
        public void onFinish() {
            // edge by edge: the pointers come in the order of hash tables
            List<String> lines = new ArrayList<>();
            solver.getCSManager().pointers().forEach(pointer -> {
                StringBuilder line = new StringBuilder("out " + pointer.getIndex() + ' ' + pointer);
                pointer.forEachOutTransfer((edge, target, transfer) -> line.append(' ')
                        .append(target.getIndex()).append(edge == null ? "" : "o")
                        .append(transfer.getClass().getSimpleName()));
                pointer.getOutEdges().forEach(edge -> line.append(' ')
                        .append(edge.target().getIndex()).append(edge.kind()));
                lines.add(line.toString());
            });
            lines.sort(null);
            EVENTS.addAll(lines);
        }

        private static Object dedup(Pointer pointer) {
            Class<?> type = pointer.getClass();
            while (!type.getSimpleName().equals("AbstractPointer")) {
                type = type.getSuperclass();
            }
            try {
                Field field = type.getDeclaredField("dedup");
                field.setAccessible(true);
                return field.get(pointer);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }
    }
}
