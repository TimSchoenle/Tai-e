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

package pascal.taie.analysis.pta.plugin.reflection;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-new-instance-access}, against the analysis without
 * it and against a run of the same program: each class is created by its own
 * {@code Class.newInstance}, and its constructor notes that it ran.
 */
class NewInstanceAccessTest {

    /** The analysed program: path of a class without its extension to its source. */
    private static final Map<String, String> SOURCES = Map.ofEntries(
            Map.entry("b/Log", """
                    package b;
                    public class Log {
                        public static final java.util.List<String> RUN = new java.util.ArrayList<String>();
                    }
                    """),
            Map.entry("b/Open", """
                    package b;
                    public class Open { public Open() { Log.RUN.add("b.Open"); } }
                    """),
            Map.entry("b/HiddenClass", """
                    package b;
                    class HiddenClass { public HiddenClass() { Log.RUN.add("b.HiddenClass"); } }
                    """),
            Map.entry("b/HiddenInit", """
                    package b;
                    public class HiddenInit { HiddenInit() { Log.RUN.add("b.HiddenInit"); } }
                    """),
            Map.entry("b/PrivateInit", """
                    package b;
                    public class PrivateInit { private PrivateInit() { Log.RUN.add("b.PrivateInit"); } }
                    """),
            Map.entry("b/ProtectedInit", """
                    package b;
                    public class ProtectedInit { protected ProtectedInit() { Log.RUN.add("b.ProtectedInit"); } }
                    """),
            Map.entry("b/Base", """
                    package b;
                    public class Base {
                        protected Base() { Log.RUN.add("b.Base"); }
                        protected Base(int other) { }
                    }
                    """),
            Map.entry("b/OpenedInit", """
                    package b;
                    public class OpenedInit { OpenedInit() { Log.RUN.add("b.OpenedInit"); } }
                    """),
            Map.entry("b/ByConstructor", """
                    package b;
                    public class ByConstructor { ByConstructor() { Log.RUN.add("b.ByConstructor"); } }
                    """),
            Map.entry("b/Privileged", """
                    package b;
                    public class Privileged { Privileged() { Log.RUN.add("b.Privileged"); } }
                    """),
            Map.entry("b/Outer", """
                    package b;
                    public class Outer {
                        protected static class Kept { public Kept() { Log.RUN.add("b.Outer$Kept"); } }
                        private static class Closed { public Closed() { Log.RUN.add("b.Outer$Closed"); } }
                    }
                    """),
            Map.entry("a/Near", """
                    package a;
                    class Near { Near() { b.Log.RUN.add("a.Near"); } }
                    """),
            Map.entry("a/Sub", """
                    package a;
                    public class Sub extends b.Base {
                        Sub() { super(0); }
                        static void create() throws Exception {
                            try {
                                Class.forName("b.Base").newInstance();
                            } catch (IllegalAccessException e) {
                                Start.refused(e);
                            }
                        }
                    }
                    """),
            Map.entry("a/Start", """
                    package a;
                    public class Start {
                        public static void main(String[] args) throws Exception {
                            open(); hiddenClass(); hiddenInit(); privateInit(); protectedInit();
                            kept(); closed(); near(); Sub.create();
                            opened(); byConstructor(); mate(); privileged();
                        }
                        private static class Mate { private Mate() { b.Log.RUN.add("a.Start$Mate"); } }
                        static void opened() throws Exception {
                            Class.forName("b.OpenedInit").getDeclaredConstructor().setAccessible(true);
                            try {
                                Class.forName("b.OpenedInit").newInstance();
                            } catch (IllegalAccessException e) {
                                refused(e);
                            }
                        }
                        static void byConstructor() throws Exception {
                            java.lang.reflect.Constructor<?> init =
                                    Class.forName("b.ByConstructor").getDeclaredConstructor();
                            init.setAccessible(true);
                            init.newInstance();
                        }
                        static void mate() throws Exception {
                            Class.forName("a.Start$Mate").newInstance();
                        }
                        static void privileged() {
                            java.security.AccessController.doPrivileged(new java.security.PrivilegedAction<Object>() {
                                public Object run() {
                                    try {
                                        return Class.forName("b.Privileged").newInstance();
                                    } catch (Exception e) {
                                        refused(e);
                                        return null;
                                    }
                                }
                            });
                        }
                        static void open() throws Exception {
                            Class.forName("b.Open").newInstance();
                        }
                        static void hiddenClass() throws Exception {
                            try {
                                Class.forName("b.HiddenClass").newInstance();
                            } catch (IllegalAccessException e) {
                                refused(e);
                            }
                        }
                        static void hiddenInit() throws Exception {
                            try {
                                Class.forName("b.HiddenInit").newInstance();
                            } catch (IllegalAccessException e) {
                                refused(e);
                            }
                        }
                        static void privateInit() throws Exception {
                            try {
                                Class.forName("b.PrivateInit").newInstance();
                            } catch (IllegalAccessException e) {
                                refused(e);
                            }
                        }
                        static void protectedInit() throws Exception {
                            try {
                                Class.forName("b.ProtectedInit").newInstance();
                            } catch (IllegalAccessException e) {
                                refused(e);
                            }
                        }
                        static void kept() throws Exception {
                            Class.forName("b.Outer$Kept").newInstance();
                        }
                        static void closed() throws Exception {
                            try {
                                Class.forName("b.Outer$Closed").newInstance();
                            } catch (IllegalAccessException e) {
                                refused(e);
                            }
                        }
                        static void near() throws Exception {
                            Class.forName("a.Near").newInstance();
                        }
                        static void refused(Object exception) { }
                    }
                    """));

    private static final Set<String> CREATED = Set.of(
            "b.Open", "b.HiddenClass", "b.HiddenInit", "b.PrivateInit", "b.ProtectedInit",
            "b.Base", "b.Outer$Kept", "b.Outer$Closed", "a.Near",
            "b.OpenedInit", "b.ByConstructor", "b.Privileged", "a.Start$Mate");

    private static final Set<String> REFUSED = Set.of(
            "b.HiddenClass", "b.HiddenInit", "b.PrivateInit", "b.ProtectedInit", "b.Outer$Closed",
            "b.OpenedInit", "b.Privileged");

    @TempDir
    private static Path dir;

    private static final Map<String, Seen> SEEN = new TreeMap<>();

    /**
     * What a solve gives.
     *
     * @param created    the classes whose constructor a call of package {@code a} reaches; calls
     *                   in the bodies of the JDK, which follow no object as exactly, do not count
     * @param exceptions the types that reach the handlers of {@code Start}
     * @param decisions  the answers of the rule by the calling method
     * @param leftOut    the constructors it refused by the calling method
     */
    private record Seen(Set<String> created, Set<String> exceptions, Map<String, String> decisions,
                        Map<String, List<String>> leftOut) {
    }

    @BeforeAll
    static void solve() throws IOException {
        List<String> arguments = new ArrayList<>(List.of("-nowarn", "-Xlint:none", "--release", "11",
                "-d", dir.toString()));
        for (Map.Entry<String, String> source : SOURCES.entrySet()) {
            Path file = dir.resolve(source.getKey() + ".java");
            Files.createDirectories(file.getParent());
            Files.writeString(file, source.getValue());
            arguments.add(file.toString());
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler()
                .run(null, null, null, arguments.toArray(String[]::new)));
        SEEN.put("off", solve(""));
        SEEN.put("on", solve(";" + NewInstanceAccess.OPTION + ":true"));
    }

    @AfterAll
    static void reset() {
        World.reset();
    }

    private static Seen solve(String extra) {
        Main.main("-cp", dir.toString(), "-m", "a.Start", "-a", PointerAnalysis.ID
                + "=implicit-entries:false;only-app:false;distinguish-string-constants:all;"
                + "reflection-inference:string-constant" + extra);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<String> created = pta.getCallGraph().reachableMethods()
                .filter(JMethod::isConstructor)
                .filter(init -> CREATED.contains(init.getDeclaringClass().getName()))
                .filter(init -> pta.getCallGraph().edgesInTo(init).anyMatch(edge -> edge.getCallSite()
                        .getContainer().getDeclaringClass().getName().startsWith("a.")))
                .map(init -> init.getDeclaringClass().getName())
                .collect(Collectors.toCollection(TreeSet::new));
        JClass start = World.get().getClassHierarchy().getClass("a.Start");
        JMethod refused = start.getDeclaredMethod("refused");
        Set<String> exceptions = pta.getPointsToSet(refused.getIR().getParam(0)).stream()
                .map(obj -> obj.getType().getName())
                .collect(Collectors.toCollection(TreeSet::new));
        Map<String, String> decisions = new TreeMap<>();
        if (pta.hasResult(Decisions.KEY)) {
            Set<Decisions.Decision> all = pta.getResult(Decisions.KEY);
            all.stream()
                    .filter(one -> one.kind().equals(NewInstanceAccess.KIND) && one.place() != null)
                    .filter(one -> one.place().getContainer().getDeclaringClass().getName().startsWith("a."))
                    .forEach(one -> decisions.put(one.place().getContainer().getName(), one.answer()));
        }
        Map<String, List<String>> leftOut = new TreeMap<>();
        pta.<LeftOut>getResult(LeftOut.KEY).rows().stream()
                .filter(row -> row.rule().equals(NewInstanceAccess.OPTION))
                .filter(row -> row.method().getDeclaringClass().getName().startsWith("a."))
                .forEach(row -> leftOut.put(row.method().getName(), row.names()));
        return new Seen(created, exceptions, decisions, leftOut);
    }

    /** The plant of the rule: without it, every constructor is reached. */
    @Test
    void withoutTheOptionEveryClassIsCreated() {
        assertEquals(new TreeSet<>(CREATED), SEEN.get("off").created());
        assertTrue(SEEN.get("off").decisions().isEmpty());
    }

    @Test
    void aClassItsCallerMayNotUseIsNotCreated() {
        Set<String> expected = new TreeSet<>(CREATED);
        expected.removeAll(REFUSED);
        assertEquals(expected, SEEN.get("on").created());
    }

    /** What a run creates is never lost, and the run refuses all that the rule refuses. */
    @Test
    void theRuleRefusesOnlyWhatARunRefuses() throws Exception {
        Set<String> run = new TreeSet<>();
        try (URLClassLoader loader = new URLClassLoader(new URL[]{dir.toUri().toURL()}, null)) {
            loader.loadClass("a.Start").getMethod("main", String[].class)
                    .invoke(null, (Object) new String[0]);
            for (Object name : (List<?>) loader.loadClass("b.Log").getField("RUN").get(null)) {
                run.add((String) name);
            }
        }
        // a constructor opened before, by its own newInstance; a private one of the caller's nest
        assertTrue(run.containsAll(Set.of("b.Open", "b.Outer$Kept", "a.Near", "b.ByConstructor",
                "a.Start$Mate")), run.toString());
        assertTrue(SEEN.get("on").created().containsAll(run), run.toString());
        assertTrue(REFUSED.stream().noneMatch(run::contains), run.toString());
    }

    /** The exception the call then throws still reaches the caller's handler. */
    @Test
    void theHandlerStillGetsTheException() {
        assertTrue(SEEN.get("on").exceptions().contains(IllegalAccessException.class.getName()),
                SEEN.get("on").exceptions().toString());
        assertEquals(SEEN.get("off").exceptions(), SEEN.get("on").exceptions());
    }

    @Test
    void theResultNamesEachRefusal() {
        Map<String, String> decisions = SEEN.get("on").decisions();
        assertEquals(Set.of("hiddenClass", "hiddenInit", "privateInit", "protectedInit", "closed",
                        "opened", "run"),
                decisions.keySet());
        assertEquals("1 constructors, first <b.HiddenClass: void <init>()>", decisions.get("hiddenClass"));
        assertFalse(decisions.containsKey("create"), "a subclass may use a protected constructor in JDK 8");
        Map<String, List<String>> leftOut = SEEN.get("on").leftOut();
        assertEquals(decisions.keySet(), leftOut.keySet());
        assertEquals(List.of("<b.HiddenClass: void <init>()>"), leftOut.get("hiddenClass"));
        assertEquals(Map.of(), SEEN.get("off").leftOut());
    }
}
