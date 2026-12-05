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
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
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
 * Solves of random programs with the option {@code pending-merge-memo} against
 * solves without it: the same facts in the same order, with the result of
 * each merge verified.
 */
class MergeMemoSolveTest {

    @TempDir
    private Path dir;

    private static void verifyMerges(boolean verify) throws ReflectiveOperationException {
        Field field = WorkList.class.getDeclaredField("verifyMerges");
        field.setAccessible(true);
        field.setBoolean(null, verify);
    }

    @BeforeEach
    void verify() throws ReflectiveOperationException {
        verifyMerges(true);
    }

    @AfterEach
    void reset() throws ReflectiveOperationException {
        verifyMerges(false);
        Probe.EVENTS.clear();
        World.reset();
    }

    /**
     * Random copies between fields, loads, stores, arrays and calls.
     */
    private static String program(String name, Random random) {
        StringBuilder code = new StringBuilder("class " + name + " {\n");
        int fields = 12;
        for (int i = 0; i < fields; ++i) {
            code.append("  static Object f").append(i).append(";\n");
        }
        for (int i = 0; i < 8; ++i) {
            code.append("  static ").append(name).append(" late").append(i).append(";\n");
        }
        code.append("  Object field;\n  Object id(Object o) { return o; }\n");
        code.append("  void swap(").append(name).append(" o) { Object t = field;")
                .append(" field = o.field; o.field = t; }\n");
        int methods = 8;
        for (int m = 0; m < methods; ++m) {
            code.append("  static Object small").append(m).append(", large").append(m)
                    .append(";\n  static void m").append(m).append("() {\n    ").append(name)
                    .append(" a = new ").append(name).append("(), b = new ").append(name)
                    .append("();\n    Object l = new Object();\n");
            // a late receiver adds the edges of a small and a large argument
            // at once: the large set meets the parameter's pending small one
            // (a propagation would put an overlay on it instead)
            String target = "f" + random.nextInt(fields);
            for (int s = 1 + random.nextInt(4); s > 0; --s) {
                code.append("    small").append(m).append(" = new Object();\n");
            }
            for (int s = 20 + random.nextInt(60); s > 0; --s) {
                code.append("    large").append(m).append(" = new Object();\n");
            }
            code.append("    late0 = new ").append(name).append("();\n");
            for (int s = 1; s < 8; ++s) {
                code.append("    late").append(s).append(" = late").append(s - 1).append(";\n");
            }
            code.append("    Object s = small").append(m).append(", g = large").append(m)
                    .append(";\n    ").append(name).append(" late = late7;\n    ")
                    .append(target).append(" = late.id(s);\n    ")
                    .append(target).append(" = late.id(g);\n");
            for (int s = 0; s < 30; ++s) {
                String f = "f" + random.nextInt(fields);
                String g = "f" + random.nextInt(fields);
                code.append("    ").append(switch (random.nextInt(7)) {
                    case 0, 1 -> f + " = new Object();";
                    case 2 -> f + " = " + g + ";";
                    case 3 -> "l = " + f + "; " + g + " = l;";
                    case 4 -> "a.field = " + f + "; b.swap(a); " + g + " = b.field;";
                    case 5 -> f + " = a.id(" + g + ");";
                    default -> "l = new Object[]{l, " + f + "}[0];";
                }).append('\n');
            }
            code.append("    ").append(m + 1 < methods ? "m" + (m + 1) + "();" : "").append("\n  }\n");
        }
        return code.append("  public static void main(String[] args) { m0(); }\n}\n").toString();
    }

    private static List<String> solve(String classPath, String main, String options, boolean on) {
        Probe.EVENTS.clear();
        Probe.mergeMemo = !on;
        Main.main("-cp", classPath, "-m", main, "-a",
                "pta=implicit-entries:false;only-app:true;share-points-to-sets:true;"
                        + options + "pending-merge-memo:" + on + ";"
                        + "plugins:[" + Probe.class.getName() + "];");
        assertEquals(on, Probe.mergeMemo);
        return List.copyOf(Probe.EVENTS);
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;", "cs:1-obj;", "cs:1-call;", "cs:ci;pack-cold-deltas:1;",
            "cs:1-call;pack-pending-deltas:false;"})
    void solvesKeepFactsAndOrder(String options) throws IOException {
        for (int seed = 0; seed < 8; ++seed) {
            String main = "W" + seed;
            Path file = dir.resolve(main + ".java");
            Files.writeString(file, program(main, new Random(seed)));
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                    "-nowarn", "-Xlint:none", "--release", "8",
                    "-d", dir.toString(), file.toString()));
            List<String> off = solve(dir.toString(), main, options, false);
            List<String> on = solve(dir.toString(), main, options, true);
            assertTrue(off.size() > 100, main);
            assertIterableEquals(off, on, main + " " + options);
        }
    }

    /**
     * Records the events in order, and whether the work list has the option.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        private static boolean mergeMemo;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            mergeMemo = get(get(solver, "workList"), "pairPacked") != null;
        }

        @Override
        public void onFinish() {
            // without the counters of the merges that the memo answers
            EVENTS.add(((WorkList) get(solver, "workList")).countersLine()
                    .replaceAll(" (packed_union_merges|equal_shares|equal_share_bytes)=\\d+", ""));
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

        private static Object get(Object o, String name) {
            try {
                Field f = o.getClass().getDeclaredField(name);
                f.setAccessible(true);
                return f.get(o);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(name, e);
            }
        }
    }
}
