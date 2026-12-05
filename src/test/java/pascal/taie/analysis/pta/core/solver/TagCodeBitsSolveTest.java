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
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.MapBasedCSManager;
import pascal.taie.analysis.pta.core.cs.element.OutEdgeArrays;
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
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertIterableEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Solves of random programs, in which variables and arrays have many out
 * edges of few tags, with the option {@code tag-code-bits} (plain and
 * verified) against solves without it.
 */
class TagCodeBitsSolveTest {

    private static final int EDGES = 420;

    @TempDir
    private Path dir;

    @AfterEach
    void reset() throws ReflectiveOperationException {
        verify(false);
        MapBasedCSManager.setTagCodeBits(false);
        Probe.EVENTS.clear();
        World.reset();
    }

    private static void verify(boolean on) throws ReflectiveOperationException {
        Field field = MapBasedCSManager.class.getDeclaredField("verifyTagCodes");
        field.setAccessible(true);
        field.setBoolean(null, on);
    }

    /**
     * The parameter of each method flows to many variables, in random order
     * by assignments, casts to some types, static stores and calls: the
     * number of types gives the number of tags.
     */
    private static String program(String name, int casts, Random random) {
        StringBuilder code = new StringBuilder("class " + name + " {\n");
        code.append("  static class T0 {}\n  static class T1 {}\n  static class T2 {}\n")
                .append("  static class T3 {}\n  static Object late;\n");
        for (int i = 0; i < EDGES; ++i) {
            code.append("  static Object f").append(i).append(";\n  static void p").append(i)
                    .append("(Object o) { f").append(i).append(" = o; }\n");
        }
        for (int i = 0; i < 3; ++i) {
            code.append("  static void m").append(i).append("(Object x) {\n");
            for (int e = 0; e < EDGES; ++e) {
                int op = random.nextInt(2 + casts);
                if (op == 0) {
                    code.append("    f").append(e).append(" = x;\n");
                } else if (op == 1) {
                    code.append("    p").append(e).append("(x);\n");
                } else {
                    code.append("    f").append(e).append(" = (T").append(op - 2)
                            .append(") x;\n");
                }
            }
            code.append("  }\n");
        }
        code.append("  public static void main(String[] args) {\n");
        for (int i = 0; i < 3; ++i) {
            for (int t = 0; t < 4; ++t) {
                code.append("    m").append(i).append("(new T").append(t).append("());\n");
            }
            code.append("    late = f").append(random.nextInt(EDGES)).append(";\n    m")
                    .append(i).append("(late);\n");
        }
        return code.append("  }\n}\n").toString();
    }

    private static List<String> solve(String classPath, String main, String options, boolean on) {
        Probe.EVENTS.clear();
        Probe.packed = 0;
        Probe.bytes = 0;
        Main.main("-cp", classPath, "-m", main, "-a",
                "pta=implicit-entries:false;only-app:true;" + options + "tag-code-bits:" + on
                        + ";plugins:[" + Probe.class.getName() + "];");
        return List.copyOf(Probe.EVENTS);
    }

    @ParameterizedTest
    @CsvSource({"cs:ci;,false", "cs:ci;,true", "cs:1-call;,false", "cs:1-call;,true",
            "cs:ci;pfg-transfer-union:true;,false", "cs:ci;pfg-transfer-union:true;,true"})
    void solvesKeepFactsAndOrder(String options, boolean verify)
            throws IOException, ReflectiveOperationException {
        int packed = 0;
        int widened = 0;
        for (int seed = 0; seed < 6; ++seed) {
            String main = "B" + seed;
            Path file = dir.resolve(main + ".java");
            Files.writeString(file, program(main, seed % 5, new Random(seed)));
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                    "-nowarn", "-Xlint:none", "--release", "8",
                    "-d", dir.toString(), file.toString()));
            verify(false);
            List<String> off = solve(dir.toString(), main, options, false);
            assertEquals(0, Probe.packed);
            int columns = Probe.bytes;
            verify(verify);
            List<String> on = solve(dir.toString(), main, options, true);
            assertTrue(off.size() > 100, main);
            assertIterableEquals(off, on, main + " " + options);
            assertEquals(columns, Probe.packed + Probe.bytes, "the same columns");
            packed += Probe.packed;
            widened += Probe.bytes;
            // a solve without the option after one with it
            assertIterableEquals(off, solve(dir.toString(), main, options, false));
            assertEquals(0, Probe.packed);
            assertEquals(columns, Probe.bytes);
            // a solve without the option after one with it
            assertIterableEquals(off, solve(dir.toString(), main, options, false));
            assertEquals(0, Probe.packed);
            assertEquals(columns, Probe.bytes);
        }
        assertTrue(packed > 0, "no column of two bits");
        assertTrue(widened > 0, "no column of bytes");
    }

    /**
     * Without a word about the option the codes are bytes, also after a
     * solve with it.
     */
    @Test
    void theOptionIsOffByDefault() throws IOException {
        MapBasedCSManager.setTagCodeBits(true);
        Path file = dir.resolve("D.java");
        Files.writeString(file, program("D", 1, new Random(1)));
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "8", "-d", dir.toString(),
                file.toString()));
        Probe.packed = 0;
        Probe.bytes = 0;
        Main.main("-cp", dir.toString(), "-m", "D", "-a",
                "pta=implicit-entries:false;only-app:true;plugins:["
                        + Probe.class.getName() + "];");
        assertEquals(0, Probe.packed);
        assertFalse(Probe.bytes == 0, "no column");
    }

    /**
     * Records the events in order, and at the end the out edges of every
     * pointer in order and the columns by form.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        static int packed;

        static int bytes;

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
                Object[] slots = edges(pointer);
                if (slots != null && OutEdgeArrays.rawCodes(slots) != null) {
                    if (OutEdgeArrays.isPacked(slots)) {
                        ++packed;
                    } else {
                        ++bytes;
                    }
                }
            });
            lines.sort(null);
            EVENTS.addAll(lines);
        }

        private static Object[] edges(Pointer pointer) {
            Class<?> type = pointer.getClass();
            while (!type.getSimpleName().equals("AbstractPointer")) {
                type = type.getSuperclass();
            }
            try {
                Field field = type.getDeclaredField("edges");
                field.setAccessible(true);
                return (Object[]) field.get(pointer);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }
    }
}
