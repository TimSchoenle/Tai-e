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
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.StaticField;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.IntType;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Sets;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Random;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code pfg-cycle-collapse}: the same result as without it (the
 * set of every pointer, every PFG edge with its transfers, the CS call
 * edges and reached CS methods, as one sorted text), groups formed on the
 * fixtures, and its refusals.
 */
public class CycleCollapseTest {

    private static final String NEEDS = "share-points-to-sets:true;pfg-transfer-union:true;";

    private static final String ON = "pfg-cycle-collapse:true;";

    /**
     * The fork options of the client run 12 (full12.properties) but its
     * selector, the consumer's options and plugins, and the two releases
     * (the probe reads the PFG at the finish).
     */
    private static final String RUN12 = "cast-operand-filter:true;call-edge-chunks:true;"
            + "lambda-shared-slot-ranges:true;word-merges:true;pending-merge-memo:true;"
            + "tag-code-bits:true;call-site-pages:true;reflection-logging-access:true;"
            + "reflection-relay-targets:true;reflection-trampoline-bounce:true;"
            + "lambda-new-heap-context:selector;lambda-site-sources:true;"
            + "initialize-default-superinterfaces:true;lambda-shared-captured-passes:true;"
            + "lambda-own-args-direct:true;reflection-inference:string-constant;"
            + "reflection-box-arguments:true;reflection-exact-params:true;"
            + "reflection-tested-constructors:true;reflection-empty-arrays:true;"
            + "reflection-members:true;reflection-members-unify:true;"
            + "collect-throw-results:false;log-statistics:false;call-hubs:true;"
            + "lambda-shared-edges:true;lambda-skip-repeated-call:true;"
            + "lambda-shared-receiver-groups:true;lambda-deterministic-order:true;"
            + "pack-cold-deltas:4;";

    /**
     * The fork options the s118 client trials add to {@link #RUN12} (trial
     * 34 on jar cb10), but those that read client jars (gson, client jar
     * lists) and the consumer's; {@code 1-mixed} (a test selector) stands in
     * for the consumer's selector 1-scopeHybrid.
     */
    private static final String TRIAL = RUN12
            + "identity-call-passthrough:lambda;reflection-args-arity:true;"
            + "reflection-record-constructors:true;reflection-hidden-constructors:true;"
            + "getter-inlining:all-lambda;lambda-creation-contexts:all-static;"
            + "reflection-annotation-index:true;reflection-dmh-no-reflective:true;";

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        Probe.clear();
        LateObject.reset();
        World.reset();
    }

    private void compile(String name, String code) throws IOException {
        Path file = dir.resolve(name + ".java");
        Files.writeString(file, code);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "8",
                "-d", dir.toString(), file.toString()));
    }

    private void solve(String main, String options, List<Class<? extends Plugin>> plugins) {
        Probe.clear();
        String names = Stream.concat(Stream.of(Probe.class), plugins.stream())
                .map(Class::getName).collect(Collectors.joining(","));
        Main.main("-cp", dir.toString(), "-m", main, "-a",
                "pta=implicit-entries:false;only-app:true;" + options
                        + "plugins:[" + names + "];");
    }

    private void solve(String main, String options) {
        solve(main, options, List.of());
    }

    /**
     * Copy cycles through static fields, instance fields, array elements,
     * Object-typed parameters and returns (filter of Object), a cycle that
     * closes only through a call found late (virtual call on an object that
     * arrives through the cycle), two cycles that join later, a cycle with
     * one cast edge, a cast operand on a cycle, and an array object.
     */
    private static final String CYCLES = """
            class Cycles {
              interface I { Object get(Object o); }
              static class Id implements I { public Object get(Object o) { return o; } }
              static class T { Object f, g; }
              static class U extends T { }
              static Object s0, s1, s2, s3, s4, s5, s6, s7, sink;
              static Object[] a = new Object[2], b = new Object[2];
              static Object id(Object o) { return o; }
              static Object twice(Object o) { return id(id(o)); }
              public static void main(String[] args) {
                T t = new T();
                for (int i = 0; i < 3; ++i) {
                  s0 = s1; s1 = s2; s2 = s0;
                  s1 = new T(); s0 = new U(); s2 = new int[1];
                  t.f = t.g; t.g = s0; s0 = t.f;
                  a[0] = b[1]; b[0] = a[1]; a[1] = s1; s1 = b[0];
                  s3 = id(s4); s4 = twice(s3); s3 = new Id();
                  I late = (I) s3; s5 = late.get(s6); s6 = late.get(s5); s6 = new T();
                  s4 = s5;
                  s7 = (T) sink; sink = s7; sink = new U(); sink = "text";
                  Object operand = s2; s2 = operand; sink = (U) operand;
                }
              }
            }
            """;

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;", "cs:1-call;", "cs:1-obj;", "cs:2-obj;",
            "cs:ci;pfg-transfer-union-verify:true;",
            "cs:1-call;cast-operand-filter:true;",
            "cs:ci;" + RUN12, "cs:1-call;" + RUN12, "cs:1-obj;" + RUN12,
            "cs:1-mixed;", "cs:ci;" + TRIAL, "cs:1-call;" + TRIAL, "cs:1-obj;" + TRIAL,
            "cs:1-mixed;" + TRIAL})
    void theFixtureGivesTheSameResultWithGroups(String options) throws IOException {
        compile("Cycles", CYCLES);
        solve("Cycles", NEEDS + options);
        assertNull(Probe.groups);
        String off = Probe.exportView();
        String offFull = Probe.dump();
        solve("Cycles", NEEDS + options + ON);
        assertNotNull(Probe.groups);
        assertSameDump(off, Probe.exportView(), options);
        if (!hubs(options)) {
            assertSameDump(offFull, Probe.dump(), options);
        }
        assertTrue(Probe.groupCount > 0, "no group on the fixture: " + options);
        // the cast edge s7 = (T) sink: sink and s7 never share a group
        for (List<String> group : Probe.groups) {
            assertFalse(group.stream().anyMatch(p -> p.endsWith("Object s7>"))
                            && group.stream().anyMatch(p -> p.endsWith("Object sink>")),
                    "a group across the cast: " + group);
        }
        System.out.println("cycle collapse Cycles " + options + ": groups="
                + Probe.groupCount + " members=" + Probe.memberCount);
    }

    private static boolean hubs(String options) {
        return options.contains("call-hubs:true");
    }

    private static void assertSameDump(String off, String on) {
        assertSameDump(off, on, "");
    }

    /**
     * Fails with the first lines that only one of the two texts has, as a
     * message of the whole texts takes too much of the test heap.
     */
    private static void assertSameDump(String off, String on, String what) {
        if (off.equals(on)) {
            return;
        }
        List<String> offLines = List.of(off.split("\n"));
        List<String> onLines = List.of(on.split("\n"));
        Set<String> offSet = Sets.newSet(offLines);
        Set<String> onSet = Sets.newSet(onLines);
        List<String> onlyOff = offLines.stream().filter(l -> !onSet.contains(l)).limit(12)
                .map(l -> l.length() > 1500 ? l.substring(0, 1500) + "..." : l).toList();
        List<String> onlyOn = onLines.stream().filter(l -> !offSet.contains(l)).limit(12)
                .map(l -> l.length() > 1500 ? l.substring(0, 1500) + "..." : l).toList();
        throw new AssertionError(what + ": lines " + offLines.size() + " off, "
                + onLines.size() + " on\nonly off:\n" + String.join("\n", onlyOff)
                + "\nonly on:\n" + String.join("\n", onlyOn));
    }

    /**
     * Random programs of copies through static and instance fields, arrays,
     * parameters and returns, casts, virtual calls and lambdas.
     */
    private static String program(String name, Random random) {
        StringBuilder code = new StringBuilder("class " + name + " {\n");
        code.append("  interface I { Object get(); }\n");
        int classes = 4;
        for (int i = 0; i < classes; ++i) {
            code.append("  static class T").append(i)
                    .append(i > 1 ? " extends T" + random.nextInt(i) : "")
                    .append(" implements I {\n    Object f;\n")
                    .append("    public Object get() { return f; }\n  }\n");
        }
        int fields = 6;
        code.append("  static Object s0");
        for (int i = 1; i < fields; ++i) {
            code.append(", s").append(i);
        }
        code.append(";\n  static Object[] arr = new Object[4];\n")
                .append("  static Object id(Object o) { return o; }\n");
        int methods = 5;
        for (int m = 0; m < methods; ++m) {
            code.append("  static Object m").append(m).append("(Object p) {\n");
            for (int s = 0; s < 16; ++s) {
                String x = "s" + random.nextInt(fields);
                String y = "s" + random.nextInt(fields);
                int t = random.nextInt(classes);
                code.append("    ").append(switch (random.nextInt(11)) {
                    case 0 -> x + " = new T" + t + "();";
                    case 1 -> x + " = id(" + y + ");";
                    case 2 -> x + " = " + y + ";";
                    case 3 -> "((T" + t + ") " + x + ").f = " + y + ";";
                    case 4 -> x + " = ((T" + t + ") " + y + ").f;";
                    case 5 -> "arr[" + random.nextInt(4) + "] = " + y + "; "
                            + x + " = arr[" + random.nextInt(4) + "];";
                    case 6 -> x + " = m" + random.nextInt(methods) + "(" + y + ");";
                    case 7 -> x + " = (T" + t + ") " + y + ";";
                    case 8 -> x + " = ((I) " + y + ").get();";
                    case 9 -> "{ I l = () -> " + y + "; " + x + " = l.get(); }";
                    default -> x + " = p; p = " + y + ";";
                }).append('\n');
            }
            code.append("    return ").append(random.nextBoolean()
                    ? "s" + random.nextInt(fields) : "p").append(";\n  }\n");
        }
        code.append("  public static void main(String[] args) {\n")
                .append("    s0 = new T0(); s1 = new T1(); arr[0] = new T2(); s2 = new int[1];\n")
                .append("    for (Object o = new T3(); ; ) {\n");
        for (int m = 0; m < methods; ++m) {
            code.append("      o = m").append(m).append("(o);\n");
        }
        return code.append("    }\n  }\n}\n").toString();
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;", "cs:1-call;", "cs:1-obj;", "cs:1-type;",
            "cs:ci;pfg-transfer-union-verify:true;", "cs:ci;" + RUN12, "cs:1-obj;" + RUN12,
            "cs:1-mixed;", "cs:ci;" + TRIAL, "cs:1-call;" + TRIAL, "cs:1-obj;" + TRIAL,
            "cs:1-mixed;" + TRIAL})
    void randomProgramsGiveTheSameResult(String options) throws IOException {
        long groups = 0;
        for (int seed = 0; seed < 10; ++seed) {
            String main = "P" + seed;
            compile(main, program(main, new Random(seed)));
            solve(main, NEEDS + options);
            String off = Probe.exportView();
            String offFull = hubs(options) ? "" : Probe.dump();
            solve(main, NEEDS + options + ON);
            assertSameDump(off, Probe.exportView(), main + " " + options);
            if (!hubs(options)) {
                assertSameDump(offFull, Probe.dump(), main + " " + options);
            }
            groups += Probe.groupCount;
        }
        assertTrue(groups > 0, "no group in any program: " + options);
        System.out.println("cycle collapse random " + options + ": groups=" + groups);
    }

    /**
     * Documents the internal difference under call-hubs, which links a call
     * through a hub or stores it by the order in which its node sets come
     * (HUB_REFS_MAX): the exported view is the same, and every other
     * difference of the full dump is a PFG edge or a mock pointer's set
     * (hub relays), never a set of another pointer nor a call. Seen on P8
     * under 1-obj: one more stored return edge with groups.
     */
    @Test
    void underCallHubsOnlyEdgesAndRelaysDiffer() throws IOException {
        String options = NEEDS + "cs:1-obj;" + RUN12;
        long differing = 0;
        for (int seed = 0; seed < 10; ++seed) {
            String main = "P" + seed;
            compile(main, program(main, new Random(seed)));
            solve(main, options);
            String off = Probe.exportView();
            Set<String> offFull = Sets.newSet(List.of(Probe.dump().split("\n")));
            solve(main, options + ON);
            assertSameDump(off, Probe.exportView(), main);
            Set<String> onFull = Sets.newSet(List.of(Probe.dump().split("\n")));
            for (Set<String> lines : List.of(offFull, onFull)) {
                Set<String> other = lines == offFull ? onFull : offFull;
                for (String line : lines) {
                    if (!other.contains(line)) {
                        ++differing;
                        assertTrue(line.startsWith("E ") || line.startsWith("M "),
                                main + ": a difference beyond edges and relays: " + line);
                    }
                }
            }
        }
        System.out.println("cycle collapse call-hubs: differing edge and relay lines="
                + differing);
    }

    // C4: the filter of Object counts by identity of the type object

    @Test
    void onlyTheTypeSystemsOwnObjectTypeIsUnfiltered() throws IOException {
        compile("Cycles", CYCLES);
        solve("Cycles", NEEDS + "cs:ci;" + ON);
        TypeSystem types = World.get().getTypeSystem();
        Solver solver = Objects.requireNonNull(Probe.solver);
        CycleCollapse collapse = new CycleCollapse(types.objectType());
        JClass object = Objects.requireNonNull(
                World.get().getClassHierarchy().getClass(ClassNames.OBJECT));
        ClassType sameName = new ClassType(object.getClassLoader(), ClassNames.OBJECT);
        assertTrue(collapse.isUnfiltered(Identity.INSTANCE));
        assertTrue(collapse.isUnfiltered(new TypeFilter(types.objectType(), solver)));
        assertFalse(collapse.isUnfiltered(new TypeFilter(sameName, solver)),
                "a ClassType of the same name is another type object");
        assertFalse(collapse.isUnfiltered(new TypeFilter(
                types.getClassType(ClassNames.STRING), solver)));
        assertFalse(collapse.isUnfiltered(new TypeFilter(types.objectType(), solver) { }),
                "a subclass of TypeFilter is another transfer class");
        assertFalse(collapse.isUnfiltered((edge, input) -> input),
                "a foreign transfer is filtered");
    }

    /**
     * An array object reaches a group through edges with the filter of
     * Object (parameters and returns of id), on the identity path.
     */
    @Test
    void anArrayPassesTheObjectFilterInsideAGroup() throws IOException {
        // both arrays enter s1 first, so every pointer of the cycle takes them
        // in one order (rewritten after the first run, see the test below)
        compile("Arrays", """
                class Arrays {
                  static Object s0, s1;
                  static Object id(Object o) { return o; }
                  public static void main(String[] args) {
                    for (int i = 0; i < 2; ++i) {
                      s1 = new int[1]; s1 = new String[2]; s0 = id(s1); s1 = id(s0);
                    }
                  }
                }
                """);
        solve("Arrays", NEEDS + "cs:ci;");
        String off = Probe.dump();
        solve("Arrays", NEEDS + "cs:ci;" + ON);
        assertSameDump(off, Probe.dump());
        List<String> group = Probe.groups.stream()
                .filter(g -> g.stream().anyMatch(p -> p.endsWith("Object s0>")))
                .findFirst().orElseThrow(() -> new AssertionError("s0 in no group: "
                        + Probe.groups));
        assertTrue(group.stream().anyMatch(p -> p.endsWith("Object s1>")), group.toString());
        assertTrue(group.stream().anyMatch(p -> p.contains("id(java.lang.Object)>/")),
                "a variable of id, reached through the filter of Object: " + group);
        List<String> s0 = Probe.setOf("<Arrays: java.lang.Object s0>");
        assertTrue(s0.stream().anyMatch(o -> o.contains("int[")), s0.toString());
        assertTrue(s0.stream().anyMatch(o -> o.contains("String[")), s0.toString());
    }

    /**
     * Equal sets whose objects came in other orders are two shared set
     * objects: no group joins them (a merge missed by design), and the
     * result is the same. The first form of the test above (s0 and s1 take
     * their arrays in opposite orders).
     */
    @Test
    void equalSetsInOtherOrdersDoNotMerge() throws IOException {
        compile("Orders", """
                class Orders {
                  static Object s0, s1;
                  static Object id(Object o) { return o; }
                  public static void main(String[] args) {
                    for (int i = 0; i < 2; ++i) {
                      s0 = id(s1); s1 = id(s0); s1 = new int[1]; s0 = new String[2];
                    }
                  }
                }
                """);
        solve("Orders", NEEDS + "cs:ci;");
        String off = Probe.dump();
        solve("Orders", NEEDS + "cs:ci;" + ON);
        assertSameDump(off, Probe.dump());
        assertEquals(Probe.setOf("<Orders: java.lang.Object s0>").stream().sorted().toList(),
                Probe.setOf("<Orders: java.lang.Object s1>").stream().sorted().toList());
        assertTrue(Probe.groups.stream().noneMatch(g -> g.contains("<Orders: java.lang.Object s0>")
                && g.contains("<Orders: java.lang.Object s1>")), Probe.groups.toString());
    }

    /**
     * As {@link #anArrayPassesTheObjectFilterInsideAGroup} with one array
     * object only (added after that test's first run: there s0 and s1 take
     * their two objects in opposite orders, so their equal sets are two
     * shared set objects, and no group forms; a missed merge by design).
     */
    @Test
    void oneArrayObjectPassesTheObjectFilterInsideAGroup() throws IOException {
        compile("ArrayOne", """
                class ArrayOne {
                  static Object s0, s1;
                  static Object id(Object o) { return o; }
                  public static void main(String[] args) {
                    for (int i = 0; i < 2; ++i) {
                      s0 = id(s1); s1 = id(s0); s1 = new int[1];
                    }
                  }
                }
                """);
        solve("ArrayOne", NEEDS + "cs:ci;");
        String off = Probe.dump();
        solve("ArrayOne", NEEDS + "cs:ci;" + ON);
        assertSameDump(off, Probe.dump());
        List<String> group = Probe.groups.stream()
                .filter(g -> g.contains("<ArrayOne: java.lang.Object s0>"))
                .findFirst().orElseThrow(() -> new AssertionError("s0 in no group: "
                        + Probe.groups));
        assertTrue(group.contains("<ArrayOne: java.lang.Object s1>"), group.toString());
        assertTrue(group.stream().anyMatch(p -> p.contains("id(java.lang.Object)>/")),
                "a variable of id, reached through the filter of Object: " + group);
        assertTrue(Probe.setOf("<ArrayOne: java.lang.Object s0>").stream()
                        .anyMatch(o -> o.contains("int[")),
                Probe.setOf("<ArrayOne: java.lang.Object s0>").toString());
    }

    // C6: a foreign transfer

    private static final String FOREIGN = """
            class Foreign {
              static Object a, b, c, d;
              public static void main(String[] args) {
                for (int i = 0; i < 2; ++i) {
                  a = b; b = a; a = new Object();
                  d = c; c = new Object();
                }
              }
            }
            """;

    /**
     * Adds an edge a to b whose transfer passes its input and adds an object
     * that a never holds otherwise (a group member must not skip it; its
     * input first, then the object, so that a and b take their objects in one
     * order: rewritten after the first run, where the transfer gave the
     * object alone and b took it before the others), and an edge d to c whose
     * transfer passes its input (an edge that is not unfiltered: c and d
     * never join).
     */
    public static class ForeignEdges implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            JMethod method = csMethod.getMethod();
            if (!method.getName().equals("main")) {
                return;
            }
            JClass foreign = method.getDeclaringClass();
            CSObj extra = solver.getCSManager().getCSObj(
                    solver.getContextSelector().getEmptyContext(),
                    new MockObj(() -> "ForeignObj", "extra",
                            solver.getTypeSystem().objectType(), method, true));
            solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, field(foreign, "a"),
                    field(foreign, "b")), (edge, input) -> {
                        PointsToSet out = solver.makePointsToSet();
                        out.addAll(input);
                        if (!input.isEmpty()) {
                            out.addObject(extra);
                        }
                        return out;
                    });
            solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, field(foreign, "d"),
                    field(foreign, "c")), (edge, input) -> input);
        }

        private StaticField field(JClass owner, String name) {
            return solver.getCSManager().getStaticField(
                    Objects.requireNonNull(owner.getDeclaredField(name)));
        }
    }

    @Test
    void aForeignTransferIsNeverSkippedNorCountedUnfiltered() throws IOException {
        compile("Foreign", FOREIGN);
        List<Class<? extends Plugin>> foreign = List.of(ForeignEdges.class);
        solve("Foreign", NEEDS + "cs:ci;", foreign);
        String off = Probe.dump();
        assertTrue(Probe.setOf("<Foreign: java.lang.Object a>").stream()
                        .anyMatch(o -> o.contains("ForeignObj")),
                Probe.setOf("<Foreign: java.lang.Object a>").toString());
        solve("Foreign", NEEDS + "cs:ci;" + ON, foreign);
        assertSameDump(off, Probe.dump());
        assertTrue(Probe.groups.stream().anyMatch(g -> g.contains("<Foreign: java.lang.Object a>")
                && g.contains("<Foreign: java.lang.Object b>")), Probe.groups.toString());
        assertTrue(Probe.groups.stream().noneMatch(g -> g.contains("<Foreign: java.lang.Object c>")
                || g.contains("<Foreign: java.lang.Object d>")), Probe.groups.toString());
    }

    /**
     * Adds, at the first phase end, an edge a to b whose transfer maps each
     * object o to an object F:o, and at the second phase end an object Y to
     * a, which then reaches b only through that edge's transfer in a fan-out;
     * beside it the edge d to c of {@link ForeignEdges}. Added after the
     * first run of {@link #aForeignTransferIsNeverSkippedNorCountedUnfiltered}:
     * there a and b took their objects in opposite orders (two set objects,
     * no group), so here the edge comes after the group formed.
     */
    public static class LateForeignEdge implements Plugin {

        private static final Descriptor DESC = () -> "ForeignObj";

        private Solver solver;

        private int phases;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            phases = 0;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            JMethod method = csMethod.getMethod();
            if (method.getName().equals("main")) {
                JClass foreign = method.getDeclaringClass();
                solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, field(foreign, "d"),
                        field(foreign, "c")), (edge, input) -> input);
            }
        }

        @Override
        public void onPhaseFinish() {
            ++phases;
            JClass foreign = Objects.requireNonNull(
                    World.get().getClassHierarchy().getClass("Foreign"));
            JMethod main = Objects.requireNonNull(foreign.getDeclaredMethod("main"));
            Context empty = solver.getContextSelector().getEmptyContext();
            if (phases == 1) {
                solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, field(foreign, "a"),
                        field(foreign, "b")), (edge, input) -> {
                            PointsToSet out = solver.makePointsToSet();
                            // not of its own objects, which come back through b to a
                            input.forEach(o -> {
                                if (!o.getObject().toString().startsWith("ForeignObj{alloc=F:")) {
                                    out.addObject(solver.getCSManager().getCSObj(empty,
                                            new MockObj(DESC, "F:" + o, solver.getTypeSystem()
                                                    .objectType(), main, true)));
                                }
                            });
                            return out;
                        });
            } else if (phases == 2) {
                solver.addPointsTo(field(foreign, "a"), empty, new MockObj(DESC, "Y",
                        solver.getTypeSystem().objectType(), main, true));
            }
        }

        private StaticField field(JClass owner, String name) {
            return solver.getCSManager().getStaticField(
                    Objects.requireNonNull(owner.getDeclaredField(name)));
        }
    }

    @Test
    void aForeignTransferInsideAGroupIsNeverSkipped() throws IOException {
        compile("Foreign", FOREIGN);
        List<Class<? extends Plugin>> foreign = List.of(LateForeignEdge.class);
        solve("Foreign", NEEDS + "cs:ci;", foreign);
        String off = Probe.dump();
        List<String> b = Probe.setOf("<Foreign: java.lang.Object b>");
        assertTrue(b.stream().anyMatch(o -> o.contains("alloc=F:[]:ForeignObj{alloc=Y")),
                b.toString());
        solve("Foreign", NEEDS + "cs:ci;" + ON, foreign);
        assertSameDump(off, Probe.dump());
        assertTrue(Probe.groups.stream().anyMatch(g -> g.contains("<Foreign: java.lang.Object a>")
                && g.contains("<Foreign: java.lang.Object b>")), Probe.groups.toString());
        assertTrue(Probe.groups.stream().noneMatch(g -> g.contains("<Foreign: java.lang.Object c>")
                || g.contains("<Foreign: java.lang.Object d>")), Probe.groups.toString());
    }

    // C1: pointer filters

    /**
     * Adds a filter that passes everything to the variable that loads
     * {@code b} in main, when main is reached (as NoServerPlugin does).
     */
    public static class FilterAtMethod implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            JMethod method = csMethod.getMethod();
            if (!method.getName().equals("main")) {
                return;
            }
            for (var stmt : method.getIR()) {
                if (stmt instanceof LoadField load && load.isStatic()
                        && load.getFieldRef().getName().equals("b")) {
                    Var loaded = load.getLValue();
                    solver.addPointerFilter(solver.getCSManager().getCSVar(
                            csMethod.getContext(), loaded), o -> true);
                }
            }
        }
    }

    @Test
    void aFilterBeforeGroupingKeepsThePointerOut() throws IOException {
        compile("Foreign", FOREIGN);
        List<Class<? extends Plugin>> filter = List.of(FilterAtMethod.class);
        solve("Foreign", NEEDS + "cs:ci;", filter);
        String off = Probe.dump();
        solve("Foreign", NEEDS + "cs:ci;" + ON, filter);
        assertSameDump(off, Probe.dump());
        // the cycle a, (load of b), b, (load of a) has a filtered pointer
        assertTrue(Probe.groups.stream().noneMatch(g -> g.contains("<Foreign: java.lang.Object b>")),
                Probe.groups.toString());
        solve("Foreign", NEEDS + "cs:ci;" + ON);
        assertTrue(Probe.groups.stream().anyMatch(g -> g.contains("<Foreign: java.lang.Object b>")),
                "without the filter the cycle is a group: " + Probe.groups);
    }

    /**
     * Adds a filter to a grouped pointer at the first phase end with a
     * group.
     */
    public static class FilterOnGroup implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onPhaseFinish() {
            CycleCollapse collapse = ((DefaultSolver) solver).cycleCollapseForTesting();
            if (collapse != null && collapse.groupCount() > 0) {
                Pointer member = collapse.groupsForTesting().get(0).get(0);
                solver.addPointerFilter(member, o -> true);
            }
        }
    }

    /**
     * At the first phase end with a group of three or more members, adds a
     * set to two members that are not the representative and records how
     * many pointers became pending (the work list is empty there).
     */
    public static class AddToTwoMembers implements Plugin {

        static int newEntries = -1;

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onPhaseFinish() {
            DefaultSolver solver = (DefaultSolver) this.solver;
            CycleCollapse collapse = Objects.requireNonNull(solver.cycleCollapseForTesting());
            if (newEntries >= 0) {
                return;
            }
            for (List<Pointer> group : collapse.groupsForTesting()) {
                if (group.size() >= 3) {
                    PointsToSet set = solver.makePointsToSet();
                    set.addAll(Objects.requireNonNull(group.get(0).getPointsToSet()));
                    int before = solver.pendingPointersForTesting();
                    solver.addPointsTo(group.get(1), set);
                    solver.addPointsTo(group.get(2), set);
                    newEntries = solver.pendingPointersForTesting() - before;
                    return;
                }
            }
        }
    }

    /**
     * Work added for two members of a group goes to one work list entry,
     * the representative's, and the result stays the same.
     */
    @Test
    void workForMembersMergesInTheRepresentativesEntry() throws IOException {
        compile("Cycles", CYCLES);
        solve("Cycles", NEEDS + "cs:ci;");
        String off = Probe.exportView();
        AddToTwoMembers.newEntries = -1;
        solve("Cycles", NEEDS + "cs:ci;" + ON, List.of(AddToTwoMembers.class));
        assertSameDump(off, Probe.exportView());
        assertEquals(1, AddToTwoMembers.newEntries);
    }

    @Test
    void aFilterOnAGroupedPointerIsRefused() throws IOException {
        compile("Foreign", FOREIGN);
        List<Class<? extends Plugin>> filter = List.of(FilterOnGroup.class);
        solve("Foreign", NEEDS + "cs:ci;", filter);
        IllegalStateException refused = assertThrows(IllegalStateException.class,
                () -> solve("Foreign", NEEDS + "cs:ci;" + ON, filter));
        assertTrue(refused.getMessage().startsWith(
                "pfg-cycle-collapse: a pointer filter on the grouped pointer "),
                refused.getMessage());
    }

    // refusals

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;pfg-transfer-union:true;",
            "cs:ci;share-points-to-sets:true;",
            "cs:ci;" + NEEDS + "taint-config:none.yml;",
            "cs:ci;" + NEEDS + "reflection-members:true;reflection-members-lazy:2;"})
    void isRefusedWithoutWhatItNeeds(String options) throws IOException {
        compile("Foreign", FOREIGN);
        ConfigException refused = assertThrows(ConfigException.class,
                () -> solve("Foreign", options + ON));
        assertTrue(refused.getMessage().startsWith("pfg-cycle-collapse "),
                refused.getMessage());
    }

    @Test
    void takesLazyMembersOfThresholdZero() throws IOException {
        compile("Foreign", FOREIGN);
        solve("Foreign", NEEDS + "cs:ci;reflection-members:true;reflection-members-lazy:0;" + ON);
        assertNotNull(Probe.groups);
    }

    @Test
    void isOffByDefault() throws IOException {
        compile("Foreign", FOREIGN);
        solve("Foreign", NEEDS + "cs:ci;");
        assertNull(Probe.groups);
    }

    /**
     * Unshares a set, or makes an object of a primitive type, when main is
     * reached.
     */
    public static class Unshares implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            if (csMethod.getMethod().getName().equals("main")) {
                solver.unsharePointsToSetOf(solver.getCSManager().getCSVar(
                        csMethod.getContext(), csMethod.getMethod().getIR().getParam(0)));
            }
        }
    }

    public static class PrimitiveObject implements Plugin {

        private static final Descriptor DESC = () -> "PrimitiveObj";

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            JMethod method = csMethod.getMethod();
            if (method.getName().equals("main")) {
                Context empty = solver.getContextSelector().getEmptyContext();
                CSVar param = solver.getCSManager().getCSVar(
                        csMethod.getContext(), method.getIR().getParam(0));
                solver.addPointsTo(param, empty,
                        new MockObj(DESC, "int", IntType.INT, method, false));
            }
        }
    }

    @Test
    void unsharingIsRefused() throws IOException {
        compile("Foreign", FOREIGN);
        List<Class<? extends Plugin>> unshares = List.of(Unshares.class);
        solve("Foreign", NEEDS + "cs:ci;", unshares);
        IllegalStateException refused = assertThrows(IllegalStateException.class,
                () -> solve("Foreign", NEEDS + "cs:ci;" + ON, unshares));
        assertTrue(refused.getMessage().startsWith(
                "unsharePointsToSetOf is refused with pfg-cycle-collapse"), refused.getMessage());
    }

    @Test
    void anObjectOfAPrimitiveTypeEndsTheRun() throws IOException {
        compile("Foreign", FOREIGN);
        List<Class<? extends Plugin>> primitive = List.of(PrimitiveObject.class);
        solve("Foreign", NEEDS + "cs:ci;", primitive);
        AnalysisException failed = assertThrows(AnalysisException.class,
                () -> solve("Foreign", NEEDS + "cs:ci;" + ON, primitive));
        assertTrue(failed.getMessage().startsWith("pfg-cycle-collapse: the object "),
                failed.getMessage());
    }

    // objects that reach a group after it formed

    /**
     * Adds, at the first phase end, an object "Late" of the class
     * {@link #type} to the static field {@link #field} of the main class
     * (set by the test, reset after it): it reaches a group that formed in
     * the first phase or at the start of the second.
     */
    public static class LateObject implements Plugin {

        private static final Descriptor DESC = () -> "LateObj";

        static String field = "";

        static String type = ClassNames.OBJECT;

        private Solver solver;

        private int phases;

        static void reset() {
            field = "";
            type = ClassNames.OBJECT;
        }

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            phases = 0;
        }

        @Override
        public void onPhaseFinish() {
            if (++phases == 1) {
                JMethod main = World.get().getMainMethod();
                solver.addPointsTo(staticField(solver, main.getDeclaringClass(), field),
                        solver.getContextSelector().getEmptyContext(),
                        new MockObj(DESC, "Late", solver.getTypeSystem().getClassType(type),
                                main, true));
            }
        }
    }

    private static StaticField staticField(Solver solver, JClass owner, String name) {
        return solver.getCSManager().getStaticField(
                Objects.requireNonNull(owner.getDeclaredField(name)));
    }

    /**
     * A cycle s0, x, s1, y, s2, z of static fields and locals, where each
     * local is the base of a call of its own; the late object of class U
     * reaches the cycle at s0, so the calls on the members that are not
     * the representative find U's methods only through their own rules.
     */
    static final String RULES = """
            class Rules {
              static class T {
                public int hashCode() { return 1; }
                public String toString() { return "t"; }
                public boolean equals(Object o) { return false; }
              }
              static class U extends T {
                public int hashCode() { return 2; }
                public String toString() { return "u"; }
                public boolean equals(Object o) { return true; }
              }
              static Object s0, s1, s2;
              public static void main(String[] args) {
                for (int i = 0; i < 2; ++i) {
                  Object x = s0; x.hashCode(); s1 = x;
                  Object y = s1; y.toString(); s2 = y;
                  Object z = s2; z.equals(z); s0 = z;
                  s0 = new T();
                }
              }
            }
            """;

    /**
     * Two cycles a1, a2 and b1, b2; {@link DirectEdge} adds an identity edge
     * a1 to b1, so a member of one group passes the late object (added to
     * a1) to a member of another group.
     */
    static final String TWO = """
            class Two {
              static Object a1, a2, b1, b2;
              public static void main(String[] args) {
                for (int i = 0; i < 2; ++i) {
                  a1 = a2; a2 = a1; a1 = new Object();
                  b1 = b2; b2 = b1; b1 = new Object();
                }
              }
            }
            """;

    /**
     * Adds an identity edge (kind OTHER) from the static field a1 to b1 of
     * the main class when main is reached.
     */
    public static class DirectEdge implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            JMethod method = csMethod.getMethod();
            if (method.getName().equals("main")) {
                JClass owner = method.getDeclaringClass();
                solver.addPFGEdge(staticField(solver, owner, "a1"),
                        staticField(solver, owner, "b1"), FlowKind.OTHER);
            }
        }
    }

    /**
     * Adds an edge d to c that holds a foreign transfer, which passes its
     * input, and then the identity: one edge object with both transfers,
     * which is not unfiltered (C6: every transfer of the edge must be).
     */
    public static class MixedEdge implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            JMethod method = csMethod.getMethod();
            if (method.getName().equals("main")) {
                JClass owner = method.getDeclaringClass();
                StaticField d = staticField(solver, owner, "d");
                StaticField c = staticField(solver, owner, "c");
                solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, d, c),
                        (edge, input) -> input);
                solver.addPFGEdge(new PointerFlowEdge(FlowKind.OTHER, d, c),
                        Identity.get());
            }
        }
    }

    /**
     * A cycle a, x, b (and the temporary of b's load) whose local x is the
     * only way from a to b.
     */
    static final String FILTERED = """
            class Filtered {
              static Object a, b;
              public static void main(String[] args) {
                for (int i = 0; i < 2; ++i) {
                  Object x = a; b = x; a = b; a = new Object();
                }
              }
            }
            """;

    /**
     * Adds to the variable that loads {@code a} in main, when main is
     * reached, a filter that drops the late object only: until the late
     * object comes the variable holds the set of the cycle.
     */
    public static class DropLateAtLoadOfA implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            JMethod method = csMethod.getMethod();
            if (!method.getName().equals("main")) {
                return;
            }
            for (var stmt : method.getIR()) {
                if (stmt instanceof LoadField load && load.isStatic()
                        && load.getFieldRef().getName().equals("a")) {
                    solver.addPointerFilter(solver.getCSManager().getCSVar(
                            csMethod.getContext(), load.getLValue()),
                            o -> !o.getObject().toString().contains("Late"));
                }
            }
        }
    }

    private static List<String> groupWith(String pointer) {
        return Probe.groups.stream().filter(g -> g.contains(pointer)).findFirst()
                .orElseThrow(() -> new AssertionError(pointer + " in no group: " + Probe.groups));
    }

    /**
     * The members that are not the representative (the locals x, y, z)
     * run their own rules: the late object reaches U's three methods only
     * through the calls on them.
     */
    @Test
    void everyMemberRunsItsOwnRules() throws IOException {
        compile("Rules", RULES);
        LateObject.field = "s0";
        LateObject.type = "Rules$U";
        List<Class<? extends Plugin>> late = List.of(LateObject.class);
        solve("Rules", NEEDS + "cs:ci;", late);
        String off = Probe.dump();
        for (String method : List.of("int hashCode()", "java.lang.String toString()",
                "boolean equals(java.lang.Object)")) {
            List<String> self = Probe.setOf("[]:<Rules$U: " + method + ">/this");
            assertTrue(self.stream().anyMatch(o -> o.contains("LateObj")), method + ": " + self);
        }
        solve("Rules", NEEDS + "cs:ci;" + ON, late);
        assertSameDump(off, Probe.dump());
        List<String> group = groupWith("<Rules: java.lang.Object s0>");
        assertEquals("<Rules: java.lang.Object s0>", group.get(0), "the representative: " + group);
        assertEquals(3, group.stream().filter(p -> p.contains("main(java.lang.String[])>/")).count(),
                "the three locals: " + group);
    }

    /**
     * A member passes an object through an unfiltered edge to a member of
     * another group (a1 to b1), which takes it.
     */
    @Test
    void aMemberPassesObjectsToAnotherGroup() throws IOException {
        compile("Two", TWO);
        LateObject.field = "a1";
        List<Class<? extends Plugin>> plugins = List.of(LateObject.class, DirectEdge.class);
        solve("Two", NEEDS + "cs:ci;", plugins);
        String off = Probe.dump();
        assertTrue(Probe.setOf("<Two: java.lang.Object b2>").stream()
                        .anyMatch(o -> o.contains("LateObj")),
                Probe.setOf("<Two: java.lang.Object b2>").toString());
        solve("Two", NEEDS + "cs:ci;" + ON, plugins);
        assertSameDump(off, Probe.dump());
        assertTrue(groupWith("<Two: java.lang.Object a1>").contains("<Two: java.lang.Object a2>"),
                Probe.groups.toString());
        List<String> b = groupWith("<Two: java.lang.Object b1>");
        assertTrue(b.contains("<Two: java.lang.Object b2>"), Probe.groups.toString());
        assertFalse(b.contains("<Two: java.lang.Object a1>"), Probe.groups.toString());
    }

    /**
     * C6: an edge object that holds the identity and a foreign transfer is
     * not unfiltered, so the cycle c, d through it is no group.
     */
    @Test
    void anEdgeWithAnIdentityAndAForeignTransferIsFiltered() throws IOException {
        compile("Foreign", FOREIGN);
        List<Class<? extends Plugin>> mixed = List.of(MixedEdge.class);
        solve("Foreign", NEEDS + "cs:ci;", mixed);
        String off = Probe.dump();
        solve("Foreign", NEEDS + "cs:ci;" + ON, mixed);
        assertSameDump(off, Probe.dump());
        assertTrue(groupWith("<Foreign: java.lang.Object a>").contains("<Foreign: java.lang.Object b>"),
                Probe.groups.toString());
        assertTrue(Probe.groups.stream().noneMatch(g -> g.contains("<Foreign: java.lang.Object c>")
                || g.contains("<Foreign: java.lang.Object d>")), Probe.groups.toString());
    }

    /**
     * C1: a pointer with a filter inside a cycle (x, the only way from a to
     * b) never joins, though it holds the set of the cycle until the late
     * object comes; its filter drops that object, so b never takes it.
     */
    @Test
    void aFilteredPointerInsideACycleNeverJoins() throws IOException {
        compile("Filtered", FILTERED);
        LateObject.field = "a";
        List<Class<? extends Plugin>> plugins = List.of(LateObject.class, DropLateAtLoadOfA.class);
        solve("Filtered", NEEDS + "cs:ci;", plugins);
        String off = Probe.dump();
        assertTrue(Probe.setOf("<Filtered: java.lang.Object a>").stream()
                .anyMatch(o -> o.contains("LateObj")), Probe.setOf("<Filtered: java.lang.Object a>")
                .toString());
        assertTrue(Probe.setOf("<Filtered: java.lang.Object b>").stream()
                .noneMatch(o -> o.contains("LateObj")), Probe.setOf("<Filtered: java.lang.Object b>")
                .toString());
        solve("Filtered", NEEDS + "cs:ci;" + ON, plugins);
        assertSameDump(off, Probe.dump());
        assertTrue(Probe.groups.stream().noneMatch(g -> g.contains("<Filtered: java.lang.Object b>")),
                Probe.groups.toString());
    }

    /**
     * The searches of one round share their numbering: the second search
     * (from r over r to a to x) meets x, which the first search walked, as a
     * dead end. Numbers that restarted per search would give x the number
     * of r and join r and a, which lie on no cycle. With an edge a to r the
     * pair is a group, so the searches do run.
     */
    @Test
    void aPointerOfAnEarlierSearchOfTheRoundJoinsNoGroup() {
        assertEquals(List.of(), roundOfTwoSearches(false));
        assertEquals(List.of(List.of(2, 3)), roundOfTwoSearches(true));
    }

    /**
     * Pointers s1, s2, r, a, x of indexes 0 to 4, all holding one set
     * object, edges s1 to x, s2 to r, r to a, a to x (and a to r if
     * {@code cycle}), all identity; one round of the candidates (s1, x),
     * (s2, r).
     *
     * @return the members of the groups by pointer index
     */
    private static List<List<Integer>> roundOfTwoSearches(boolean cycle) {
        CSObj[] objs = TestElements.objects(1);
        PointsToSet set = new PointsToSetFactory(TestElements.indexer(objs)).make();
        set.addObject(objs[0]);
        Pointer[] p = new Pointer[5];
        for (int i = 0; i < p.length; ++i) {
            p[i] = TestElements.pointer(i);
            p[i].setPointsToSet(set);
        }
        CycleCollapse collapse = new CycleCollapse(IntType.INT);
        int[][] edges = cycle
                ? new int[][]{{0, 4}, {1, 2}, {2, 3}, {3, 4}, {3, 2}}
                : new int[][]{{0, 4}, {1, 2}, {2, 3}, {3, 4}};
        for (int[] edge : edges) {
            Pointer source = p[edge[0]];
            Pointer target = p[edge[1]];
            assertNotNull(source.addEdge(new PointerFlowEdge(FlowKind.LOCAL_ASSIGN, source, target),
                    Identity.INSTANCE));
            collapse.transferOffered(target, Identity.INSTANCE);
        }
        // an unfiltered edge into each candidate source
        collapse.transferOffered(p[0], Identity.INSTANCE);
        collapse.transferOffered(p[1], Identity.INSTANCE);
        collapse.offer(p[0], p[4]);
        collapse.offer(p[1], p[2]);
        collapse.detect();
        return collapse.groupsForTesting().stream()
                .map(g -> g.stream().map(Pointer::getIndex).toList())
                .toList();
    }

    /**
     * Records the groups at every phase end (the last one is the fixed
     * point) and, at the finish, the result as sorted text.
     */
    public static class Probe implements Plugin {

        static Solver solver;

        /** The members of every group at the last phase end, or null without the option. */
        static List<List<String>> groups;

        static int groupCount;

        static long memberCount;

        private static List<String> pointerLines = List.of();

        private static List<String> edgeLines = List.of();

        private static List<String> callLines = List.of();

        private static List<String> varLines = List.of();

        private static List<String> receiverLines = List.of();

        /**
         * @return the number of groups at the last phase end since
         * {@link #clear()}, for tests of other packages
         */
        public static int lastGroupCount() {
            return groupCount;
        }

        public static void clear() {
            solver = null;
            groups = null;
            groupCount = 0;
            memberCount = 0;
            pointerLines = List.of();
            edgeLines = List.of();
            callLines = List.of();
            varLines = List.of();
            receiverLines = List.of();
        }

        @Override
        public void setSolver(Solver solver) {
            Probe.solver = solver;
        }

        @Override
        public void onPhaseFinish() {
            CycleCollapse collapse = ((DefaultSolver) solver).cycleCollapseForTesting();
            if (collapse != null) {
                groups = collapse.groupsForTesting().stream()
                        .map(g -> g.stream().map(Object::toString).toList())
                        .toList();
                groupCount = collapse.groupCount();
                memberCount = collapse.memberCount();
            }
        }

        @Override
        public void onFinish() {
            List<Pointer> pointers = Stream.concat(solver.getCSManager().pointers(),
                    solver.getCSManager().mockPointers()).toList();
            List<String> sets = new ArrayList<>();
            List<String> edges = new ArrayList<>();
            List<String> vars = new ArrayList<>();
            for (Pointer p : pointers) {
                String mock = p instanceof MockPointer ? "M " : "";
                PointsToSet pts = p.getPointsToSet();
                String line = mock + p + " = " + (pts == null ? "[]" : pts.objects()
                        .map(Object::toString).sorted().toList());
                sets.add(line);
                if (p instanceof CSVar) {
                    vars.add(line);
                }
                p.forEachOutTransfer((edge, target, transfer) -> edges.add(
                        "E " + p + " -> " + target + " " + describe(transfer)));
            }
            pointerLines = sets.stream().sorted().toList();
            varLines = vars.stream().sorted().toList();
            edgeLines = edges.stream().sorted().toList();
            List<String> calls = new ArrayList<>();
            Set<String> receivers = Sets.newSet();
            solver.getCallGraph().edges().forEach(e -> {
                calls.add(e.getKind() + " " + e.getCallSite() + " -> " + e.getCallee());
                if (e.getCallSite().getCallSite().getInvokeExp()
                        instanceof InvokeInstanceExp instance) {
                    PointsToSet base = solver.getCSManager().getCSVar(
                            e.getCallSite().getContext(), instance.getBase()).getPointsToSet();
                    receivers.add("receivers " + e.getCallSite() + " = " + (base == null
                            ? "[]" : base.objects().map(o -> o.getObject().toString())
                            .distinct().sorted().toList()));
                }
            });
            solver.getCallGraph().reachableMethods().forEach(m -> calls.add("reached " + m));
            callLines = calls.stream().sorted().toList();
            receiverLines = receivers.stream().sorted().toList();
        }

        private static String describe(Transfer transfer) {
            if (transfer == Identity.INSTANCE) {
                return "identity";
            }
            if (transfer.getClass() == TypeFilter.class) {
                return "filter " + ((TypeFilter) transfer).guardType();
            }
            // a lambda's class name ends in a number of the run
            String name = transfer.getClass().getSimpleName();
            int lambda = name.indexOf("$$Lambda");
            return "other " + (lambda < 0 ? name : name.substring(0, lambda) + "$$Lambda");
        }

        /**
         * @return the set of every pointer (mock pointers marked "M "), every
         * PFG edge with its transfer (marked "E ") and the calls
         */
        static String dump() {
            return text(List.of(pointerLines, edgeLines, callLines));
        }

        /**
         * @return what the client export reads of a solve (pc-sf
         * SolvedExport): the CS call edges with their kinds, the reached
         * CS methods, the receiver objects (without heap contexts) of the
         * instance call sites with an edge, and the set of every variable
         * (FalseInstanceOf and the invokedynamic results read them)
         */
        static String exportView() {
            return text(List.of(callLines, receiverLines, varLines));
        }

        private static String text(List<List<String>> parts) {
            StringBuilder text = new StringBuilder();
            for (List<String> lines : parts) {
                for (String line : lines) {
                    text.append(line).append('\n');
                }
            }
            return text.toString();
        }

        /**
         * @return the objects of the pointer of that text at the finish
         */
        static List<String> setOf(String pointer) {
            String prefix = pointer + " = [";
            return pointerLines.stream().filter(l -> l.startsWith(prefix))
                    .map(l -> l.substring(prefix.length(), l.length() - 1))
                    .flatMap(l -> Stream.of(l.split(", ")))
                    .toList();
        }
    }
}
