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
import pascal.taie.analysis.pta.core.cs.CSCallGraph;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.CallSitePages;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.util.collection.Maps;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertIterableEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Solves of random programs with the option {@code call-site-pages}, in
 * verify mode, against solves without it: the same events in the same order,
 * and the same edges out of each call site, sorted, as an export sorts them.
 */
class CallSitePagesSolveTest {

    @TempDir
    private Path dir;

    private static Field field(Class<?> type, String name) throws ReflectiveOperationException {
        Field field = type.getDeclaredField(name);
        field.setAccessible(true);
        return field;
    }

    @AfterEach
    void reset() throws ReflectiveOperationException {
        field(CallSitePages.class, "verify").setBoolean(null, false);
        Probe.EVENTS.clear();
        Probe.OUT.clear();
        World.reset();
    }

    /**
     * Functions with 0 to 2 captured variables, called at many sites: with
     * shared edges, the edges of a site have few shapes and many callees.
     */
    private static String program(String name, Random random) {
        StringBuilder s = new StringBuilder("class " + name + " {\n"
                + "interface F { Object f(Object x); }\nstatic F f0, f1;\n"
                + "static Object id(Object x) { return x; }\n");
        int fills = 4;
        for (int m = 0; m < fills; ++m) {
            s.append("static void fill").append(m).append("(Object y, Object z) {\n");
            for (int l = 0; l < 40; ++l) {
                s.append("f").append(random.nextInt(2)).append(" = ");
                s.append(switch (random.nextInt(4)) {
                    case 0 -> "x -> x;\n";
                    case 1 -> "x -> { if (x == null) throw new RuntimeException(); return y; };\n";
                    case 2 -> "x -> id(y) == x ? z : y;\n";
                    default -> name + "::id;\n";
                });
            }
            s.append("}\n");
        }
        for (int m = 0; m < 5; ++m) {
            s.append("static Object m").append(m).append("(Object x) {\n");
            for (int i = 0; i < 6; ++i) {
                s.append("x = f").append(random.nextInt(2)).append(".f(x);\n");
            }
            if (m > 0) {
                s.append("x = m").append(m - 1).append("(x);\n");
            }
            s.append("return x;\n}\n");
        }
        s.append("public static void main(String[] a) {\nObject o = m4(new Object());\n");
        for (int m = 0; m < fills; ++m) {
            s.append("fill").append(m).append("(new Object(), o);\no = m4(o);\n");
        }
        return s.append("}\n}\n").toString();
    }

    private static void solve(String classPath, String main, String options, boolean on) {
        Probe.EVENTS.clear();
        Probe.OUT.clear();
        Probe.sites = -1;
        Probe.shared = 0;
        Probe.small = on;
        Main.main("-cp", classPath, "-m", main, "-a",
                "pta=implicit-entries:false;only-app:false;handle-invokedynamic:true;"
                        + "lambda-deterministic-order:true;" + options
                        + "call-site-pages:" + on + ";"
                        + "plugins:[" + Probe.class.getName() + "];");
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;lambda-shared-edges:true;", "cs:1-call;lambda-shared-edges:true;",
            "cs:1-obj;lambda-shared-edges:true;call-edge-chunks:true;",
            "cs:1-call;lambda-shared-edges:true;call-batching:batched;call-hubs:true;",
            "cs:1-call;lambda-shared-edges:true;exception-wave-parallel-threshold:1;"
                    + "word-merges:true;pending-merge-memo:true;"})
    void solvesKeepEventsOrderAndEdges(String options)
            throws IOException, ReflectiveOperationException {
        assertTrue(options.contains("shared-edges"));
        for (int seed = 0; seed < 4; ++seed) {
            compare(options, seed);
            assertTrue(Probe.sites > 0, "no site with pages, seed " + seed);
            assertTrue(Probe.shared > 0, "no page was sealed, seed " + seed);
        }
    }

    /**
     * The sets above do not all make the same pages.
     */
    @Test
    void theSetsMakeDifferentPages() throws IOException, ReflectiveOperationException {
        compare("cs:ci;lambda-shared-edges:true;", 0);
        int insensitive = Probe.shared;
        compare("cs:1-call;lambda-shared-edges:true;", 0);
        assertTrue(insensitive > 0);
        assertTrue(Probe.shared > 0);
        assertNotEquals(insensitive, Probe.shared);
    }

    /**
     * A control that does not count as a test of the pages: without shared
     * edges each source of a site has few callees, and no site has pages.
     */
    @Test
    void controlWithoutSharedEdgesHasNoPages() throws IOException, ReflectiveOperationException {
        for (int seed = 0; seed < 4; ++seed) {
            compare("cs:1-call;", seed);
            assertEquals(0, Probe.sites);
        }
    }

    private void compare(String options, int seed) throws IOException, ReflectiveOperationException {
        field(CallSitePages.class, "verify").setBoolean(null, true);
        String main = "P" + seed;
        Path file = dir.resolve(main + ".java");
        Files.writeString(file, program(main, new Random(seed)));
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "8",
                "-d", dir.toString(), file.toString()));
        String label = main + " " + options;
        solve(dir.toString(), main, options, false);
        assertEquals(-1, Probe.sites, "pages without the option");
        List<String> events = List.copyOf(Probe.EVENTS);
        Map<String, List<String>> out = Maps.newOrderedMap();
        out.putAll(Probe.OUT);
        solve(dir.toString(), main, options, true);
        assertTrue(events.size() > 100, label);
        System.out.println("call site pages " + label + ": " + Probe.sites
                + " sites, " + Probe.shared + " shared pages");
        assertIterableEquals(events, Probe.EVENTS, label);
        assertEquals(out, Probe.OUT, label);
    }

    /** Records the events in order and, at the end, the edges out of each call site. */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        static final Map<String, List<String>> OUT = Maps.newOrderedMap();

        /** The sites with pages, -1 without the option. */
        static int sites;

        /** The shared pages; none if no page was sealed. */
        static int shared;

        /** Whether the solver's pages are replaced by ones with low limits. */
        static boolean small;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        private static Field pages() throws ReflectiveOperationException {
            return field(CSCallGraph.class, "sitePages");
        }

        @Override
        public void onStart() {
            if (small) {
                try {
                    Constructor<CallSitePages> limits =
                            CallSitePages.class.getDeclaredConstructor(int.class, int.class);
                    limits.setAccessible(true);
                    assertTrue(pages().get(solver.getCallGraph()) != null, "no pages with the option");
                    pages().set(solver.getCallGraph(), limits.newInstance(6, 64));
                } catch (ReflectiveOperationException e) {
                    throw new AssertionError(e);
                }
            }
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EVENTS.add("edge " + edge);
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            StringBuilder event = new StringBuilder("pts " + csVar);
            for (CSObj obj : pts) {
                event.append(' ').append(obj.getIndex());
            }
            EVENTS.add(event.toString());
        }

        @Override
        public void onFinish() {
            try {
                Object held = pages().get(solver.getCallGraph());
                if (held != null) {
                    sites = ((List<?>) field(CallSitePages.class, "sites").get(held)).size();
                    for (long[] page : (long[][]) field(CallSitePages.class, "table").get(held)) {
                        shared += page == null ? 0 : 1;
                    }
                }
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
            solver.getCallGraph().edges().map(Edge::getCallSite).distinct().forEach(site -> {
                List<String> edges = new ArrayList<>();
                site.getEdges().forEach(edge -> edges.add(edge.getInfo() + " " + edge.getCallee()));
                edges.sort(null);
                OUT.merge(site.getContainer() + " " + site, edges, (a, b) -> {
                    List<String> all = new ArrayList<>(a);
                    all.addAll(b);
                    all.sort(null);
                    return all;
                });
            });
        }
    }
}
