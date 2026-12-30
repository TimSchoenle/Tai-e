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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.Var;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import javax.tools.ToolProvider;
import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;
import java.util.jar.JarEntry;
import java.util.jar.JarOutputStream;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-client-jars} (owner premise S118-P9): app.jar is
 * the client jar (package {@code cl}), lib.jar a library that reflects on
 * the client classes it is handed.
 */
class MixerPremiseTest {

    private static final String GSON2 = "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$2";

    private static final String MX = "<cl.MxClient: ";

    private static final Set<String> AUDITED = Set.of(
            "lib/Lib#make#(Ljava/lang/Class;)Ljava/lang/Object;",
            "lib/Lib#call#(Ljava/lang/Class;Ljava/lang/Object;)V",
            "lib/Lib#alloc#(Ljava/lang/Class;)Ljava/lang/Object;",
            "lib/Lib#find#(Ljava/lang/Class;)Ljava/lang/Object;",
            "lib/Lib#ctor#(Ljava/lang/Class;)Ljava/lang/Object;",
            "com/google/gson/internal/bind/ReflectiveTypeAdapterFactory$2#write#(Ljava/lang/Class;Ljava/lang/Object;)V");

    @TempDir
    Path dir;

    private int compiles;

    @AfterEach
    void reset() {
        MixerPremise.setTestAudited(null);
        MixerPremise.setTestPins(null);
        World.reset();
    }

    private static Map<String, String> sources() {
        Map<String, String> s = Maps.newMap();
        s.put("cl/App", """
                package cl;
                import java.lang.reflect.Method;
                public class App {
                    public static void main(String[] args) throws Throwable {
                        Object made = lib.Lib.make(MxClient.class);
                        lib.Lib.call(MxClient.class, new MxClient());
                        Object alloc = lib.Lib.alloc(MxClient.class);
                        lib.Lib.run(new MxTask());
                        lib.Lib.run(new lib.LibTask());
                        Object own = own();
                        com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$2.write(
                                MxClient.class, new MxClient());
                        Object found = lib.Lib.find(MxClient.class);
                    }
                    static Object own() throws Exception {
                        Object o = MxClient.class.newInstance();
                        for (Method m : MxClient.class.getDeclaredMethods()) { m.invoke(o); }
                        return o;
                    }
                }
                """);
        s.put("cl/MxClient", """
                package cl;
                public class MxClient {
                    public MxClient() { }
                    public static void hello() { }
                    public void inst() { }
                }
                """);
        s.put("cl/MxTask", "package cl; public class MxTask implements Runnable { public void run() { } }\n");
        s.put("lib/LibTask", "package lib; public class LibTask implements Runnable { public void run() { } }\n");
        s.put("lib/Lib", """
                package lib;
                import java.lang.invoke.MethodHandles;
                import java.lang.invoke.MethodType;
                import java.lang.reflect.Method;
                public class Lib {
                    /*LIB*/
                    public static Object make(Class<?> c) throws Exception { return c.newInstance(); }
                    public static void call(Class<?> c, Object recv) throws Exception {
                        for (Method m : c.getDeclaredMethods()) { m.invoke(recv); }
                    }
                    public static Object alloc(Class<?> c) throws Exception {
                        return ((sun.misc.Unsafe) null).allocateInstance(c);
                    }
                    public static void run(Runnable r) throws Exception {
                        Runnable.class.getMethod("run").invoke(r);
                    }
                    public static Object find(Class<?> c) throws Throwable {
                        Object mh = MethodHandles.lookup().findStatic(c, "hello", MethodType.methodType(void.class));
                        return mh;
                    }
                }
                """);
        s.put("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory$2", """
                package com.google.gson.internal.bind;
                public class ReflectiveTypeAdapterFactory$2 {
                    public static void write(Class<?> c, Object o) throws Exception {
                        for (java.lang.reflect.Method m : c.getDeclaredMethods()) { m.invoke(o); }
                    }
                    /*GSON*/
                }
                """);
        return s;
    }

    private record Fixture(Path app, Path lib) {
    }

    /**
     * Compiles the sources into app.jar (package cl) and lib.jar (the rest),
     * with META-INF/services/x in app.jar if {@code services}.
     */
    private Fixture compile(Map<String, String> sources, boolean services) throws IOException {
        Path root = dir.resolve("c" + compiles++);
        Path out = root.resolve("out");
        Files.createDirectories(out);
        List<String> args = new ArrayList<>(List.of("-d", out.toString(), "-nowarn"));
        for (Map.Entry<String, String> e : sources.entrySet()) {
            Path file = root.resolve("src/" + e.getKey() + ".java");
            Files.createDirectories(file.getParent());
            Files.writeString(file, e.getValue());
            args.add(file.toString());
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                args.toArray(String[]::new)));
        Path app = jar(out, root.resolve("app.jar"), true, services);
        Path lib = jar(out, root.resolve("lib.jar"), false, false);
        Map<String, Set<String>> pins = Maps.newMap();
        pins.put("lib.jar", Set.of(MixerPremise.sha256(lib)));
        pins.put(MixerPremise.JDK_PIN, Set.of(MixerPremise.sha256(
                Path.of(System.getProperty("java.home"), "lib", "modules"))));
        MixerPremise.setTestPins(pins);
        MixerPremise.setTestAudited(AUDITED);
        return new Fixture(app, lib);
    }

    private static Path jar(Path root, Path jar, boolean client, boolean services) throws IOException {
        try (JarOutputStream out = new JarOutputStream(Files.newOutputStream(jar));
             Stream<Path> files = Files.walk(root)) {
            for (Path f : files.filter(p -> p.toString().endsWith(".class")).sorted().toList()) {
                String name = root.relativize(f).toString().replace('\\', '/');
                if (name.startsWith("cl/") == client) {
                    out.putNextEntry(new JarEntry(name));
                    out.write(Files.readAllBytes(f));
                    out.closeEntry();
                }
            }
            if (services) {
                out.putNextEntry(new JarEntry("META-INF/services/x"));
                out.closeEntry();
            }
        }
        return jar;
    }

    private static void solve(Fixture f, String options) {
        Probe.clear();
        Main.main("-cp", f.app() + File.pathSeparator + f.lib(), "-m", "cl.App", "-a",
                "pta=implicit-entries:false;only-app:true;cs:ci;"
                        + "reflection-inference:string-constant;reflection-members:true;" + options
                        + "plugins:[" + Probe.class.getName() + "];");
    }

    private static String on(Fixture f) {
        return "reflection-client-jars:" + f.app() + ";";
    }

    private static Map<String, String> with(String file, String marker, String code) {
        Map<String, String> s = sources();
        s.put(file, s.get(file).replace(marker, code));
        return s;
    }

    private static boolean edge(String caller, String callee) {
        return Probe.EDGES.stream().anyMatch(e -> e.startsWith(caller) && e.contains("-> " + callee));
    }

    /**
     * @return whether a variable of a method of {@code method} (signature
     * prefix) points to an object of {@code type} (not a Class object
     * naming it).
     */
    private static boolean holds(String method, String type) {
        return holds(method, type, "");
    }

    /**
     * @return whether a variable of a method of {@code method} points to an
     * object of {@code type} whose string form contains {@code text}.
     */
    private static boolean holds(String method, String type, String text) {
        return Probe.VARS.entrySet().stream().anyMatch(e -> e.getKey().startsWith(method)
                && e.getValue().stream().anyMatch(o -> o.startsWith(type + " ") && o.contains(text)));
    }

    private static void assertLibraryResolves() {
        assertTrue(holds("<lib.Lib: java.lang.Object make", "cl.MxClient"));
        assertTrue(holds("<lib.Lib: java.lang.Object alloc", "cl.MxClient"));
        assertTrue(edge("<lib.Lib: void call", MX + "void hello()>"));
        assertTrue(edge("<lib.Lib: void call", MX + "void inst()>"));
        assertTrue(edge("<lib.Lib: void run", "<cl.MxTask: void run()>"));
    }

    private static void assertClientAndAllowedResolve() {
        assertTrue(edge("<lib.Lib: void run", "<lib.LibTask: void run()>"));
        assertTrue(edge("<cl.App: java.lang.Object own", MX + "void hello()>"));
        assertTrue(edge("<cl.App: java.lang.Object own", MX + "void inst()>"));
        assertTrue(edge("<cl.App: java.lang.Object own", MX + "void <init>()>"));
        assertTrue(holds("<cl.App: java.lang.Object own", "cl.MxClient"));
        assertTrue(edge("<" + GSON2 + ": void write", MX + "void hello()>"));
        assertTrue(edge("<" + GSON2 + ": void write", MX + "void inst()>"));
    }

    @Test
    void libraryReflectionOnClientIsDropped() throws IOException {
        Fixture f = compile(sources(), false);
        solve(f, on(f));
        assertNotNull(Probe.premise);
        assertTrue(Probe.premise.isActive(), () -> Probe.premise.standDownReasons().toString());
        assertFalse(holds("<lib.Lib: java.lang.Object make", "cl.MxClient"));
        assertFalse(holds("<lib.Lib: java.lang.Object alloc", "cl.MxClient"));
        assertFalse(edge("<lib.Lib: java.lang.Object make", MX + "void <init>()>"));
        assertFalse(edge("<lib.Lib: void call", MX + "void hello()>"));
        assertFalse(edge("<lib.Lib: void call", MX + "void inst()>"));
        assertFalse(edge("<lib.Lib: void run", "<cl.MxTask: void run()>"));
        assertClientAndAllowedResolve();
    }

    @Test
    void withoutTheOptionLibraryReflectionResolves() throws IOException {
        Fixture f = compile(sources(), false);
        solve(f, "");
        assertEquals(null, Probe.premise);
        assertLibraryResolves();
        assertTrue(edge("<lib.Lib: java.lang.Object make", MX + "void <init>()>"));
        assertClientAndAllowedResolve();
    }

    @Test
    void unauditedHandOffStandsDown() throws IOException {
        Fixture f = compile(sources(), false);
        MixerPremise.setTestAudited(Set.of());
        solve(f, on(f));
        assertFalse(Probe.premise.isActive());
        assertTrue(Probe.premise.standDownReasons().stream().anyMatch(r -> r.startsWith("SD2: cl.App")
                && r.contains("lib/Lib#make#")), () -> Probe.premise.standDownReasons().toString());
        assertLibraryResolves();
    }

    @Test
    void clientNameInLibraryStandsDown() throws IOException {
        Fixture f = compile(with("lib/Lib", "/*LIB*/", "static final String N = \"cl.MxClient\";"), false);
        solve(f, on(f));
        assertEquals(List.of("SD1: lib.Lib (from " + f.lib() + ") names client class cl/MxClient"),
                Probe.premise.standDownReasons());
        assertLibraryResolves();
    }

    @Test
    void servicesInClientJarStandDown() throws IOException {
        Fixture f = compile(sources(), true);
        solve(f, on(f));
        assertEquals(List.of("SD3: client jar " + f.app() + " has META-INF/services"),
                Probe.premise.standDownReasons());
    }

    @Test
    void pinMismatchStandsDown() throws IOException {
        Fixture f = compile(sources(), false);
        Map<String, Set<String>> pins = Maps.newMap();
        pins.putAll(MixerPremise.pins(LibraryData.NONE));
        pins.put("lib.jar", Set.of("00"));
        MixerPremise.setTestPins(pins);
        solve(f, on(f));
        assertEquals(List.of("SD4: " + f.lib() + " differs from its pin (lib.jar)"),
                Probe.premise.standDownReasons());
        World.reset();
        pins.remove("lib.jar");
        solve(f, on(f));
        assertEquals(List.of("SD4: " + f.lib() + " has no pin (lib.jar)"),
                Probe.premise.standDownReasons());
    }

    /**
     * The JDK's file holds a pin per audited image: any of them is accepted,
     * an image that has none of them stands down.
     */
    @Test
    void theJdkIsOneOfItsPinnedImages() throws IOException {
        Fixture f = compile(sources(), false);
        String image = MixerPremise.sha256(Path.of(System.getProperty("java.home"), "lib", "modules"));
        Path data = dir.resolve("images");
        Path file = data.resolve(LibraryData.JDK).resolve(MixerPremise.PINS);
        String accepted = LibraryData.ACCEPTED + MixerPremise.OPTION + " S118-P9\n";
        write(data.resolve("lib.jar").resolve(MixerPremise.PINS), accepted + MixerPremise.sha256(f.lib()) + "\n");
        MixerPremise.setTestPins(null);
        String options = on(f) + "library-data:" + data + ";";
        write(file, accepted + "a".repeat(64) + "\n" + image + "\n");
        solve(f, options);
        assertEquals(List.of(), Probe.premise.standDownReasons());
        assertTrue(Probe.premise.isActive());
        World.reset();
        write(file, accepted + "a".repeat(64) + "\n" + "b".repeat(64) + "\n");
        solve(f, options);
        assertFalse(Probe.premise.isActive());
        assertEquals(1, Probe.premise.standDownReasons().size());
        assertTrue(Probe.premise.standDownReasons().get(0).endsWith(" differs from its pin (jdk:modules)"));
        LibraryData libraryData = LibraryData.of(data.toString(), World.get().getOptions());
        write(file, accepted + image + "\n" + image + "\n");
        assertThrows(IllegalStateException.class, () -> MixerPremise.pins(libraryData));
        write(file, accepted);
        assertThrows(IllegalStateException.class, () -> MixerPremise.pins(libraryData));
    }

    @Test
    void missingClientJarStandsDown() throws IOException {
        Fixture f = compile(sources(), false);
        Path missing = dir.resolve("missing.jar").toAbsolutePath().normalize();
        solve(f, "reflection-client-jars:" + f.app() + "|" + missing + ";");
        assertEquals(List.of("SD5: client jar " + missing + " is not a file"),
                Probe.premise.standDownReasons());
    }

    @Test
    void parseRejectsEmptyParts() {
        assertThrows(ConfigException.class, () -> MixerPremise.parseClientJars("a.jar||b.jar"));
        assertThrows(ConfigException.class, () -> MixerPremise.parseClientJars(" "));
        assertEquals(2, MixerPremise.parseClientJars("a.jar|b.jar").size());
    }

    @Test
    void standDownLogIsCapped() {
        List<String> lines = MixerPremise.standDownLines(
                IntStream.range(0, 49).mapToObj(i -> "r" + i).toList());
        assertEquals(50, lines.size());
        assertFalse(lines.get(49).contains("more"));
        lines = MixerPremise.standDownLines(IntStream.range(0, 60).mapToObj(i -> "r" + i).toList());
        assertEquals(50, lines.size());
        assertTrue(lines.get(49).contains("12 more"), lines.get(49));
    }

    @Test
    void namesInDescriptorsAndDottedText() {
        Set<String> names = Sets.newSet();
        MixerPremise.forEachName("(ILnet/x/A;[Lnet/x/B;)V", names::add);
        MixerPremise.forEachName("net.x.C", names::add);
        assertTrue(names.containsAll(Set.of("net/x/A", "net/x/B", "net/x/C")), names::toString);
    }

    @Test
    void allowedSiteOfAnotherShapeStandsDown() throws IOException {
        Fixture f = compile(with("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory$2",
                "/*GSON*/", "public static void write(Object o) { }"), false);
        solve(f, on(f));
        assertEquals(1, Probe.premise.standDownReasons().size());
        assertTrue(Probe.premise.standDownReasons().get(0).startsWith(
                "SHAPE: allowed site " + GSON2 + "#write has not its shape"), Probe.premise.standDownReasons()::toString);
    }

    /**
     * The library's Constructor.newInstance: on the client class dropped,
     * on a library class kept (lane mx3, ruling R3).
     */
    @Test
    void libraryConstructorNewInstanceDropsOnlyClientClasses() throws IOException {
        Map<String, String> s = with("lib/Lib", "/*LIB*/", """
                public static Object ctor(Class<?> c) throws Exception {
                    return c.getDeclaredConstructors()[0].newInstance();
                }
                """);
        String find = "Object found = lib.Lib.find(MxClient.class);";
        s.put("cl/App", s.get("cl/App").replace(find, find
                + " Object c1 = lib.Lib.ctor(MxClient.class); Object c2 = lib.Lib.ctor(lib.LibTask.class);"));
        Fixture f = compile(s, false);
        String ctor = "<lib.Lib: java.lang.Object ctor";
        solve(f, "");
        assertTrue(edge(ctor, MX + "void <init>()>"));
        assertTrue(holds(ctor, "cl.MxClient"));
        World.reset();
        solve(f, on(f));
        assertTrue(Probe.premise.isActive(), () -> Probe.premise.standDownReasons().toString());
        assertFalse(edge(ctor, MX + "void <init>()>"));
        assertFalse(holds(ctor, "cl.MxClient"));
        assertTrue(edge(ctor, "<lib.LibTask: void <init>()>"));
        assertTrue(holds(ctor, "lib.LibTask"));
    }

    private static final String RECORD_ADAPTER = "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$RecordAdapter";

    /**
     * Sources with gson-shaped allowed sites (lane mx5): a generic
     * RecordAdapter whose {@code T finalize(Object[])} gets a javac bridge
     * {@code finalize(Object)}, and a ConstructorConstructor whose third lambda
     * ({@code lambda$newDefaultConstructor$2}, a synthetic method that is not
     * a bridge) calls Constructor.newInstance. {@code extra} is put into the
     * RecordAdapter.
     */
    private static Map<String, String> bridgeSources(String extra) {
        Map<String, String> s = sources();
        s.put("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory$RecordAdapter", """
                package com.google.gson.internal.bind;
                import java.lang.reflect.Constructor;
                abstract class RecordBase<T, A> {
                    abstract T finalize(A accumulator);
                }
                public class ReflectiveTypeAdapterFactory$RecordAdapter<T> extends RecordBase<T, Object[]> {
                    private final Constructor<?> ctor;
                    ReflectiveTypeAdapterFactory$RecordAdapter(Constructor<?> ctor) { this.ctor = ctor; }
                    @SuppressWarnings("unchecked")
                    @Override
                    T finalize(Object[] args) {
                        try {
                            return (T) ctor.newInstance(args);
                        } catch (ReflectiveOperationException e) {
                            throw new IllegalStateException(e);
                        }
                    }
                    public static Object build(Class<?> c) {
                        return new ReflectiveTypeAdapterFactory$RecordAdapter<Object>(
                                c.getDeclaredConstructors()[0]).finalize(new Object[0]);
                    }
                    /*EXTRA*/
                }
                """.replace("/*EXTRA*/", extra));
        s.put("com/google/gson/internal/ConstructorConstructor", """
                package com.google.gson.internal;
                import java.lang.reflect.Constructor;
                import java.util.function.Supplier;
                public class ConstructorConstructor {
                    public static Object newDefaultConstructor(Constructor<?> c) {
                        Supplier<Object> first = () -> null;
                        Supplier<Object> second = () -> null;
                        Supplier<Object> third = () -> {
                            try {
                                return c.newInstance();
                            } catch (ReflectiveOperationException e) {
                                throw new IllegalStateException(e);
                            }
                        };
                        return first.get() == second.get() ? third.get() : null;
                    }
                }
                """);
        String find = "Object found = lib.Lib.find(MxClient.class);";
        s.put("cl/App", s.get("cl/App").replace(find, find
                + " Object rec = com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$RecordAdapter"
                + ".build(MxClient.class); Object dc = com.google.gson.internal.ConstructorConstructor"
                + ".newDefaultConstructor(MxClient.class.getDeclaredConstructors()[0]);"));
        return s;
    }

    private Fixture compileBridge(String extra) throws IOException {
        return compileBridge(extra, s -> { });
    }

    private Fixture compileBridge(String extra, Consumer<Map<String, String>> edit) throws IOException {
        Map<String, String> sources = bridgeSources(extra);
        edit.accept(sources);
        Fixture f = compile(sources, false);
        Set<String> audited = Sets.newSet();
        audited.addAll(AUDITED);
        audited.add("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory$RecordAdapter#build"
                + "#(Ljava/lang/Class;)Ljava/lang/Object;");
        audited.add("com/google/gson/internal/ConstructorConstructor#newDefaultConstructor"
                + "#(Ljava/lang/reflect/Constructor;)Ljava/lang/Object;");
        MixerPremise.setTestAudited(audited);
        return f;
    }

    /**
     * A compiler bridge next to the real allowed method is no second method of
     * the pin, and a synthetic lambda body may hold a pinned site (lane mx5).
     */
    @Test
    void bridgeNextToAllowedSiteIsSkipped() throws IOException {
        Fixture f = compileBridge("");
        String fin = "<" + RECORD_ADAPTER + ": java.lang.Object finalize(java.lang.Object[])>";
        solve(f, "");
        assertTrue(edge(fin, MX + "void <init>()>"), Probe.EDGES::toString);
        World.reset();
        solve(f, on(f));
        assertEquals(List.of(), Probe.premise.standDownReasons());
        assertTrue(Probe.premise.isActive());
        assertTrue(edge(fin, MX + "void <init>()>"), Probe.EDGES::toString);
    }

    /**
     * Two methods of the allowed name that are not bridges: the pin is
     * ambiguous and the premise stands down (lane mx5).
     */
    @Test
    void twoNonBridgeMethodsOfAllowedNameStandDown() throws IOException {
        Fixture f = compileBridge("T finalize(String s) { return null; }");
        solve(f, on(f));
        assertEquals(List.of("SHAPE: allowed site " + RECORD_ADAPTER + "#finalize has not its shape"
                        + " (2 methods, 0 calls of <java.lang.reflect.Constructor: java.lang.Object"
                        + " newInstance(java.lang.Object[])>)"),
                Probe.premise.standDownReasons());
        assertFalse(Probe.premise.isActive());
    }

    /**
     * The allowed lambda site is found by its call, not by javac's number:
     * one more lambda before it makes it {@code lambda$newDefaultConstructor$3}
     * and the premise still holds; a second lambda body with the call makes
     * the site ambiguous and the premise stands down.
     */
    @Test
    void theAllowedLambdaIsFoundByItsCall() throws IOException {
        String cc = "com/google/gson/internal/ConstructorConstructor";
        Fixture f = compileBridge("", s -> s.put(cc, s.get(cc).replace(
                "Supplier<Object> first = () -> null;",
                "Supplier<Object> zero = () -> null; Supplier<Object> first = () -> zero.get();")));
        solve(f, on(f));
        assertEquals(List.of(), Probe.premise.standDownReasons());
        World.reset();
        Fixture two = compileBridge("", s -> s.put(cc, s.get(cc).replace(
                "Supplier<Object> first = () -> null;",
                "Supplier<Object> first = () -> { try { return c.newInstance(); }"
                        + " catch (ReflectiveOperationException e) { return null; } };")));
        solve(two, on(two));
        assertEquals(List.of("SHAPE: allowed site com.google.gson.internal.ConstructorConstructor"
                        + "#newDefaultConstructor (lambda body) has not its shape (2 methods, 0 calls of"
                        + " <java.lang.reflect.Constructor: java.lang.Object newInstance(java.lang.Object[])>)"),
                Probe.premise.standDownReasons());
    }

    /**
     * SD2 audits the hand-off of Field, RecordComponent and MethodType values
     * too (lane mx3, ruling R2), next to the types of mx2.
     */
    @Test
    void handedTypesIncludeFieldRecordComponentMethodType() {
        assertTrue(MixerPremise.handsOff("(Ljava/lang/reflect/Field;)V"));
        assertTrue(MixerPremise.handsOff("(ILjava/lang/reflect/RecordComponent;)V"));
        assertTrue(MixerPremise.handsOff("(Ljava/lang/invoke/MethodType;)Ljava/lang/Object;"));
        assertTrue(MixerPremise.handsOff("([Ljava/lang/Class;)V"));
        assertFalse(MixerPremise.handsOff("(Ljava/lang/Object;)Ljava/lang/reflect/Field;"));
    }

    /**
     * The audited set and the pins come from the library data of the
     * program's jars and of the JDK only: a key filed for a jar the program
     * does not have is not audited, its pin not read; a line without an
     * audit reference fails.
     */
    @Test
    void auditedAndPinsComeFromTheLibraryDataOfTheProgramsJars() throws IOException {
        assertEquals("a#b#()V", MixerPremise.auditedKey("a#b#()V\tref"));
        assertThrows(IllegalStateException.class, () -> MixerPremise.auditedKey("a#b#()V"));
        assertThrows(IllegalStateException.class, () -> MixerPremise.auditedKey("a#b#()V\t "));
        Fixture f = compile(sources(), false);
        solve(f, "");
        MixerPremise.setTestAudited(null);
        MixerPremise.setTestPins(null);
        Path data = dir.resolve("data");
        write(data.resolve("lib.jar").resolve(MixerPremise.AUDITED), "# lib\nlib/Lib#find#()V\tref 1\n");
        write(data.resolve("lib.jar").resolve(MixerPremise.PINS), "# lib\n" + LibraryData.ACCEPTED + MixerPremise.OPTION + " S118-P9\n" + "a".repeat(64) + "\n");
        write(data.resolve(LibraryData.JDK).resolve(MixerPremise.AUDITED), "java/lang/Class#x#()V\tref 2\n");
        write(data.resolve(LibraryData.JDK).resolve(MixerPremise.PINS), LibraryData.ACCEPTED + MixerPremise.OPTION + " S118-P9\n" + "b".repeat(64) + "\n");
        write(data.resolve("other.jar").resolve(MixerPremise.AUDITED), "other/O#y#()V\tref 3\n");
        write(data.resolve("other.jar").resolve(MixerPremise.PINS), LibraryData.ACCEPTED + MixerPremise.OPTION + " S118-P9\n" + "c".repeat(64) + "\n");
        LibraryData libraryData = LibraryData.of(data.toString(), World.get().getOptions());
        assertEquals(Set.of("lib/Lib#find#()V", "java/lang/Class#x#()V"), MixerPremise.audited(libraryData));
        assertEquals(Map.of("lib.jar", Set.of("a".repeat(64)), MixerPremise.JDK_PIN, Set.of("b".repeat(64))),
                MixerPremise.pins(libraryData));
        assertEquals(Set.of(), MixerPremise.audited(LibraryData.NONE));
        assertEquals(Map.of(), MixerPremise.pins(LibraryData.NONE));
        assertEquals(Map.of(), MixerPremise.refusals(libraryData));
        // without the acceptance line the jar has no pin, and the reason says why
        write(data.resolve(LibraryData.JDK).resolve(MixerPremise.PINS),
                LibraryData.ACCEPTED + "gson-read-closure S118-P9\n" + "b".repeat(64) + "\n");
        assertEquals(Map.of("lib.jar", Set.of("a".repeat(64))), MixerPremise.pins(libraryData));
        assertEquals(List.of(MixerPremise.JDK_PIN), List.copyOf(MixerPremise.refusals(libraryData).keySet()));
        assertTrue(MixerPremise.refusals(libraryData).get(MixerPremise.JDK_PIN)
                .endsWith(" is not accepted for reflection-client-jars (no line \"#! accepted"
                        + " reflection-client-jars <premise>\")"));
        write(data.resolve("lib.jar").resolve(MixerPremise.PINS), "a".repeat(64) + "\n" + "d".repeat(64) + "\n");
        assertThrows(IllegalStateException.class, () -> MixerPremise.pins(libraryData));
        write(data.resolve("lib.jar").resolve(MixerPremise.AUDITED), "lib/Lib#find#()V\n");
        assertThrows(IllegalStateException.class, () -> MixerPremise.audited(libraryData));
    }

    private static void write(Path file, String text) throws IOException {
        Files.createDirectories(file.getParent());
        Files.writeString(file, text);
    }

    @Test
    void lookupInLibraryFindsNoClientMember() throws IOException {
        Fixture f = compile(sources(), false);
        solve(f, "handle-invokedynamic:true;");
        assertTrue(holds("<lib.Lib: java.lang.Object find", "java.lang.invoke.MethodHandle", "hello"),
                Probe.VARS::toString);
        World.reset();
        solve(f, "handle-invokedynamic:true;" + on(f));
        assertTrue(Probe.premise.isActive(), () -> Probe.premise.standDownReasons().toString());
        assertFalse(holds("<lib.Lib: java.lang.Object find", "java.lang.invoke.MethodHandle", "hello"));
    }

    /**
     * Records the premise at the start and, at the end, the call edges and
     * the objects of every variable (as their string forms).
     */
    public static class Probe implements Plugin {

        static MixerPremise premise;

        static final Map<String, Set<String>> VARS = Maps.newMap();

        static final List<String> EDGES = new ArrayList<>();

        private Solver solver;

        static void clear() {
            premise = null;
            VARS.clear();
            EDGES.clear();
        }

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            premise = MixerPremise.forSolver(solver);
        }

        @Override
        public void onFinish() {
            PointerAnalysisResult result = solver.getResult();
            result.getCallGraph().reachableMethods().forEach(m -> {
                for (Var v : m.getIR().getVars()) {
                    Set<String> objs = Sets.newSet();
                    result.getPointsToSet(v).forEach(o -> objs.add(o.getType() + " " + o));
                    VARS.put(m + "/" + v.getName(), objs);
                }
            });
            result.getCallGraph().edges().forEach(e ->
                    EDGES.add(e.getCallSite().getContainer() + " -> " + e.getCallee()));
        }
    }
}
