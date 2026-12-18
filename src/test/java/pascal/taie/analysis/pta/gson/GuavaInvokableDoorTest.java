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

package pascal.taie.analysis.pta.gson;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.util.collection.Maps;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code guava-invokable-no-reflective} on a fake
 * {@code com.google.common.reflect} of the shape of Guava 33.6.0 (the pins
 * are those of the compiled fixture, injected by the test hook). The
 * application enumerates the members of {@code Invokable} and
 * {@code MethodInvokable} (no name of them in its class file) and calls
 * them with the Method of {@code Target#secret}: without the option that
 * Method reaches {@code MethodInvokable#method} and the
 * {@code Method.invoke} of {@code invokeInternal} runs it.
 */
class GuavaInvokableDoorTest {

    private static final String ON = GuavaInvokableDoor.OPTION + ":true;";

    private static final String SECRET = "<Target: java.lang.Object secret()>";

    private static final String INVOKE_INTERNAL = "<com.google.common.reflect.Invokable$MethodInvokable: "
            + "java.lang.Object invokeInternal(java.lang.Object,java.lang.Object[])>";

    private static final String TYPE_TOKEN_1 = "com.google.common.reflect.TypeToken$1";

    /**
     * The six methods the option closes to reflective calls.
     */
    private static final List<String> TARGETS = List.of(
            "<com.google.common.reflect.Invokable: "
                    + "com.google.common.reflect.Invokable from(java.lang.reflect.Method)>",
            "<com.google.common.reflect.TypeToken: "
                    + "com.google.common.reflect.Invokable method(java.lang.reflect.Method)>",
            "<com.google.common.reflect.Invokable: java.lang.Object invoke(java.lang.Object,java.lang.Object[])>",
            INVOKE_INTERNAL,
            "<com.google.common.reflect.Invokable$MethodInvokable: void <init>(java.lang.reflect.Method)>",
            "<" + TYPE_TOKEN_1 + ": void <init>(com.google.common.reflect.TypeToken,java.lang.reflect.Method)>");

    @TempDir
    private Path dir;

    private int compiles;

    /**
     * The pins of the last compiled fixture.
     */
    private Map<String, String> compiledPins;

    @AfterEach
    void reset() {
        Probe.clear();
        GuavaInvokableDoor.setTestPins(null);
        World.reset();
    }

    private static Map<String, String> sources(String appExtra) {
        Map<String, String> s = Maps.newOrderedMap();
        s.put("com/google/common/reflect/Invokable", """
                package com.google.common.reflect;
                import java.lang.reflect.Method;
                public abstract class Invokable<T, R> {
                    Invokable() { }
                    public static Invokable<?, Object> from(Method method) {
                        return new MethodInvokable<Object>(method);
                    }
                    @SuppressWarnings("unchecked")
                    public final R invoke(T receiver, Object... args) throws Exception {
                        return (R) invokeInternal(receiver, args);
                    }
                    abstract Object invokeInternal(Object receiver, Object[] args) throws Exception;
                    static class MethodInvokable<T> extends Invokable<T, Object> {
                        final Method method;
                        MethodInvokable(Method method) { this.method = method; }
                        @Override final Object invokeInternal(Object receiver, Object[] args)
                                throws Exception {
                            return method.invoke(receiver, args);
                        }
                    }
                }
                """);
        s.put("com/google/common/reflect/TypeToken", """
                package com.google.common.reflect;
                import java.lang.reflect.Method;
                public abstract class TypeToken<T> {
                    public final Invokable<T, Object> method(Method method) {
                        return new Invokable.MethodInvokable<T>(method) {
                            @Override public String toString() { return TypeToken.this + "." + method; }
                        };
                    }
                }
                """);
        s.put("com/google/common/reflect/Doors", """
                package com.google.common.reflect;
                public final class Doors {
                    public static Class<?> invokable() { return Invokable.class; }
                    public static Class<?> methodInvokable() { return Invokable.MethodInvokable.class; }
                    public static Class<?> typeToken() { return TypeToken.class; }
                    public static Class<?> typeToken1() throws Exception {
                        return Class.forName("com.google.common.reflect.TypeToken$1");
                    }
                    public static Object make(java.lang.reflect.Method m) {
                        return new Invokable.MethodInvokable<Object>(m);
                    }
                    public static Object token() { return new TypeToken<Object>() { }; }
                    public static Object run(Object invokable, Object receiver) throws Exception {
                        @SuppressWarnings("unchecked")
                        Invokable<Object, Object> i = (Invokable<Object, Object>) invokable;
                        return i.invoke(receiver);
                    }
                }
                """);
        s.put("App", """
                import com.google.common.reflect.Doors;
                import java.lang.reflect.Constructor;
                import java.lang.reflect.Method;
                public class App {
                    public static void main(String[] args) throws Exception {
                        Method secret = Target.class.getDeclaredMethod("secret");
                        Object own = Doors.make(Target.class.getDeclaredMethod("legit"));
                        Object token = Doors.token();
                        for (Method m : Doors.invokable().getDeclaredMethods()) {
                            m.setAccessible(true);
                            Doors.run(m.invoke(null, secret), new Target());
                            m.invoke(own, new Target(), new Object[0]);
                        }
                        for (Method m : Doors.methodInvokable().getDeclaredMethods()) {
                            m.setAccessible(true);
                            m.invoke(own, new Target(), new Object[0]);
                        }
                        for (Method m : Doors.typeToken().getDeclaredMethods()) {
                            m.setAccessible(true);
                            Doors.run(m.invoke(token, secret), new Target());
                        }
                        for (Constructor<?> c : Doors.methodInvokable().getDeclaredConstructors()) {
                            c.setAccessible(true);
                            Doors.run(c.newInstance(secret), new Target());
                        }
                        for (Constructor<?> c : Doors.typeToken1().getDeclaredConstructors()) {
                            c.setAccessible(true);
                            Doors.run(c.newInstance(token, secret), new Target());
                        }
                        /*EXTRA*/
                    }
                }
                class Target {
                    public Object secret() { return new Payload(); }
                    public Object legit() { return null; }
                }
                class Payload { }
                """.replace("/*EXTRA*/", appExtra));
        return s;
    }

    /**
     * Compiles the fixture and pins every class of its
     * {@code com.google.common.reflect}.
     */
    private Path compile(Map<String, String> sources) throws IOException {
        Path root = dir.resolve("c" + compiles++);
        Path out = root.resolve("out");
        Path src = root.resolve("src");
        Files.createDirectories(out);
        List<String> args = new ArrayList<>(List.of("-d", out.toString()));
        for (Map.Entry<String, String> e : sources.entrySet()) {
            Path file = src.resolve(e.getKey() + ".java");
            Files.createDirectories(file.getParent());
            Files.writeString(file, e.getValue());
            args.add(file.toString());
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                args.toArray(String[]::new)));
        Map<String, String> pins = Maps.newOrderedMap();
        try (Stream<Path> files = Files.list(out.resolve("com/google/common/reflect"))) {
            for (Path f : files.toList()) {
                String name = out.relativize(f).toString().replace('\\', '/');
                pins.put(name.substring(0, name.length() - ".class".length()),
                        GsonPins.sha256(Files.readAllBytes(f)));
            }
        }
        compiledPins = pins;
        GuavaInvokableDoor.setTestPins(pins);
        return out;
    }

    private static void solve(Path out, String options) {
        Probe.clear();
        Main.main("-cp", out.toString(), "-m", "App", "-a",
                "pta=implicit-entries:false;only-app:true;cs:ci;reflection-members:true;"
                        + options + "plugins:[" + Probe.class.getName() + "];");
    }

    @Test
    void enumeratedDoorsRunNoForeignMethod() throws IOException {
        Path out = compile(sources(""));
        solve(out, "");
        assertNull(Probe.rule);
        assertTrue(Probe.edges.stream().anyMatch(e -> e.contains(INVOKE_INTERNAL) && e.contains(SECRET)),
                Probe.edges.toString());
        assertTrue(Probe.methodSlots.stream().anyMatch(o -> o.contains("secret")), Probe.methodSlots.toString());
        assertTrue(Probe.types.contains(TYPE_TOKEN_1), Probe.types.toString());
        for (String target : TARGETS) {
            assertTrue(reflectiveEdgeInto(target), target + " " + Probe.edges);
        }
        World.reset();
        solve(out, ON);
        assertNotNull(Probe.rule, "the rule holds on the fixture");
        assertEquals("none", Probe.code);
        for (String target : TARGETS) {
            assertFalse(reflectiveEdgeInto(target), target + " " + Probe.edges);
        }
        assertFalse(Probe.edges.stream().anyMatch(e -> e.contains(SECRET)), Probe.edges.toString());
        assertFalse(Probe.methodSlots.stream().anyMatch(o -> o.contains("secret")),
                Probe.methodSlots.toString());
        assertTrue(Probe.methodSlots.stream().anyMatch(o -> o.contains("legit")), Probe.methodSlots.toString());
        assertFalse(Probe.types.contains(TYPE_TOKEN_1), Probe.types.toString());
    }

    @Test
    void standsDownWithoutAMember() throws IOException {
        Map<String, String> s = sources("");
        s.put("com/google/common/reflect/TypeToken", s.get("com/google/common/reflect/TypeToken")
                .replace("method(Method method)", "methodX(Method method)"));
        assertStandsDown(compile(s), "SD-MEMBER");
    }

    @Test
    void standsDownOnAnUnpinnedClassOfThePackage() throws IOException {
        Path out = compile(sources(""));
        Map<String, String> pins = Maps.newOrderedMap();
        pins.putAll(compiledPins);
        pins.remove("com/google/common/reflect/Doors");
        GuavaInvokableDoor.setTestPins(pins);
        assertStandsDown(out, "SD-PIN");
    }

    /**
     * @return whether a reflective call edge from the application enters
     * {@code target}
     */
    private static boolean reflectiveEdgeInto(String target) {
        return Probe.edges.stream().anyMatch(e -> e.contains("ReflectiveCallEdge]<App: ")
                && e.endsWith("-> " + target));
    }

    @Test
    void optionOffIsTheSameAsWithoutIt() throws IOException {
        Path out = compile(sources(""));
        solve(out, "");
        List<String> without = List.copyOf(Probe.edges);
        List<String> types = List.copyOf(Probe.types);
        World.reset();
        solve(out, GuavaInvokableDoor.OPTION + ":false;");
        assertEquals(without, Probe.edges);
        assertEquals(types, Probe.types);
    }

    @Test
    void standsDownOnAPinMismatch() throws IOException {
        Path out = compile(sources(""));
        Map<String, String> pins = Maps.newOrderedMap();
        pins.put("com/google/common/reflect/Invokable", "0".repeat(64));
        GuavaInvokableDoor.setTestPins(pins);
        assertStandsDown(out, "SD-PIN");
    }

    /**
     * A program of the second pinned release holds; one whose classes match
     * no single release does not, though each class is pinned in one.
     */
    @Test
    void holdsForOneReleaseAndNotForAMixture() throws IOException {
        Path out = compile(sources(""));
        PinnedRelease compiled = new PinnedRelease("compiled", compiledPins,
                GsonPins.acceptingAll(List.of(GuavaInvokableDoor.OPTION)));
        PinnedRelease otherInvokable = with("com/google/common/reflect/Invokable");
        GuavaInvokableDoor.setTestReleases(List.of(otherInvokable, compiled));
        solve(out, ON);
        assertNotNull(Probe.rule, "the second release holds");
        World.reset();
        GuavaInvokableDoor.setTestReleases(List.of(otherInvokable, with("com/google/common/reflect/TypeToken")));
        assertStandsDown(out, "SD-PIN");
    }

    /**
     * Owner ruling S124-P13: matching pins without the line
     * {@code #! accepted guava-invokable-no-reflective <premise>} stand the
     * option down.
     */
    @Test
    void aReleaseNotAcceptedForTheOptionStandsItDown() throws IOException {
        Path out = compile(sources(""));
        GuavaInvokableDoor.setTestReleases(List.of(new PinnedRelease("guava-x.jar", compiledPins,
                GsonPins.acceptingAll(List.of(GsonReflectGuards.OPTION)))));
        assertStandsDown(out, "SD-ACCEPT");
    }

    /**
     * @return the pins of the fixture with another digest of {@code name}
     */
    private PinnedRelease with(String name) {
        Map<String, String> pins = Maps.newOrderedMap();
        pins.putAll(compiledPins);
        pins.put(name, "0".repeat(64));
        return new PinnedRelease("other " + name, pins,
                GsonPins.acceptingAll(List.of(GuavaInvokableDoor.OPTION)));
    }

    @Test
    void standsDownOnTheStringInvokeInternal() throws IOException {
        assertStandsDown(compile(sources("Class.forName(\"invokeInternal\");")), "SD-REF");
    }

    @Test
    void standsDownOnAMethodReferenceOfMethod() throws IOException {
        assertStandsDown(compile(sources(
                "new com.google.common.reflect.TypeToken<String>() { }.method(secret);")), "SD-REF");
    }

    @Test
    void standsDownOnAStringNamingMethodInvokable() throws IOException {
        assertStandsDown(compile(sources(
                "Class.forName(\"com.google.common.reflect.Invokable$MethodInvokable\");")), "SD-REF");
    }

    @Test
    void standsDownOnAClassConstantOfInvokable() throws IOException {
        assertStandsDown(compile(sources(
                "System.identityHashCode(com.google.common.reflect.Invokable.class);")), "SD-REF");
    }

    private void assertStandsDown(Path out, String code) {
        solve(out, ON);
        assertNull(Probe.rule, "the option stands down");
        assertEquals(code, Probe.code);
        assertTrue(Probe.edges.stream().anyMatch(e -> e.contains(INVOKE_INTERNAL) && e.contains(SECRET)),
                Probe.edges.toString());
    }

    /**
     * Takes the rule (and the code of a failed check, run again when the
     * solver is set, while the class files are still at hand) and, at the
     * end, the call edges, the types of all objects and the objects of
     * {@code MethodInvokable#method}.
     */
    public static class Probe implements Plugin {

        static GuavaInvokableDoor rule;

        static String code;

        static final List<String> edges = new ArrayList<>();

        static final List<String> types = new ArrayList<>();

        static final List<String> methodSlots = new ArrayList<>();

        private Solver solver;

        static void clear() {
            rule = null;
            code = null;
            edges.clear();
            types.clear();
            methodSlots.clear();
        }

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
            rule = solver.getGuavaInvokableDoor();
            try {
                GuavaInvokableDoor.check(World.get().getClassHierarchy(), LibraryData.NONE);
                code = "none";
            } catch (StandDown e) {
                code = e.code();
            }
        }

        @Override
        public void onFinish() {
            PointerAnalysisResult result = solver.getResult();
            JClass holder = World.get().getClassHierarchy()
                    .getClass("com.google.common.reflect.Invokable$MethodInvokable");
            assertNotNull(holder);
            JField method = holder.getDeclaredField("method");
            for (Obj obj : result.getObjects()) {
                String type = obj.getType().getName();
                if (!types.contains(type)) {
                    types.add(type);
                }
                if (obj.getType() instanceof pascal.taie.language.type.ClassType ct
                        && World.get().getClassHierarchy().isSubclass(holder, ct.getJClass())) {
                    result.getPointsToSet(obj, method).forEach(o -> methodSlots.add(o.toString()));
                }
            }
            result.getCallGraph().edges().forEach(e -> edges.add(e.toString()));
            edges.sort(null);
            types.sort(null);
            methodSlots.sort(null);
        }
    }
}
