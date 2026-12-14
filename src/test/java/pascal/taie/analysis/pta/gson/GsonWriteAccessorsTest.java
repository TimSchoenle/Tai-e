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
 * Option {@code gson-write-accessor-record} on a fake gson
 * {@code ReflectiveTypeAdapterFactory} of the shape of gson 2.14.0 (the
 * anonymous bound field is {@code $2}, its captured accessor
 * {@code val$accessor}; the pins are those of the compiled fixture,
 * injected by the test hook). The analysis does not see the record guard,
 * so the accessor of the legitimate path also holds the public methods of
 * the plain class; the application also enters {@code createBoundField} and
 * the {@code $2} constructor reflectively and writes {@code val$accessor}
 * by {@code Field.set}, each with a Method of {@code Other}.
 */
class GsonWriteAccessorsTest {

    private static final String ON = GsonWriteAccessors.OPTION + ":true;";

    private static final String SITE = "<com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$2: "
            + "void write(com.google.gson.stream.JsonWriter,java.lang.Object)>";

    private static final String PLAIN_SECRET = "<Plain: java.lang.Object secret()>";

    private static final String RECORD_ACCESSOR = "<Rec: java.lang.Object x()>";

    @TempDir
    private Path dir;

    private int compiles;

    @AfterEach
    void reset() {
        Probe.clear();
        GsonPins.setTestPins(null);
        World.reset();
    }

    private static Map<String, String> sources(String appExtra) {
        Map<String, String> s = Maps.newOrderedMap();
        s.put("com/google/gson/stream/JsonWriter", """
                package com.google.gson.stream;
                public class JsonWriter { public void value(Object value) { } }
                """);
        s.put("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory", """
                package com.google.gson.internal.bind;
                import com.google.gson.stream.JsonWriter;
                import java.lang.reflect.Field;
                import java.lang.reflect.Method;
                public final class ReflectiveTypeAdapterFactory {
                    static final Runnable FIRST = new Runnable() { public void run() { } };
                    public BoundField[] create(Class<?> raw) {
                        return getBoundFields(raw, raw.isRecord());
                    }
                    public static void writeAll(BoundField[] fields, Object source) throws Exception {
                        for (BoundField f : fields) { f.write(new JsonWriter(), source); }
                    }
                    private BoundField[] getBoundFields(Class<?> raw, boolean isRecord) {
                        Field[] fields = raw.getDeclaredFields();
                        BoundField[] out = new BoundField[fields.length];
                        for (int i = 0; i < fields.length; ++i) {
                            Field field = fields[i];
                            Method accessor = null;
                            if (isRecord) {
                                for (Method m : raw.getMethods()) {
                                    if (m.getName().equals(field.getName()) && m.getParameterCount() == 0) {
                                        accessor = m;
                                    }
                                }
                            }
                            out[i] = createBoundField(field, accessor);
                        }
                        return out;
                    }
                    private BoundField createBoundField(Field boundField, Method accessor) {
                        return new BoundField(boundField) {
                            @Override void write(JsonWriter writer, Object source) throws Exception {
                                Object value = accessor != null ? accessor.invoke(source) : field.get(source);
                                writer.value(value);
                            }
                        };
                    }
                    public abstract static class BoundField {
                        final Field field;
                        BoundField(Field field) { this.field = field; }
                        abstract void write(JsonWriter writer, Object source) throws Exception;
                    }
                }
                """);
        s.put("App", """
                import com.google.gson.internal.bind.ReflectiveTypeAdapterFactory;
                import java.lang.reflect.Constructor;
                import java.lang.reflect.Field;
                import java.lang.reflect.Method;
                public class App {
                    public static void main(String[] args) throws Exception {
                        ReflectiveTypeAdapterFactory factory = new ReflectiveTypeAdapterFactory();
                        ReflectiveTypeAdapterFactory.BoundField[] recs = factory.create(Rec.class);
                        ReflectiveTypeAdapterFactory.BoundField[] plains = factory.create(Plain.class);
                        ReflectiveTypeAdapterFactory.writeAll(recs, new Rec(new Payload()));
                        ReflectiveTypeAdapterFactory.writeAll(plains, new Plain());
                        Field x = Rec.class.getDeclaredField("x");
                        for (Method m : factory.getClass().getDeclaredMethods()) {
                            m.setAccessible(true);
                            m.invoke(factory, x, Other.class.getDeclaredMethod("hidden1"));
                        }
                        Object bound = recs[0];
                        for (Constructor<?> c : bound.getClass().getDeclaredConstructors()) {
                            c.setAccessible(true);
                            c.newInstance(factory, x, Other.class.getDeclaredMethod("hidden2"));
                        }
                        for (Field f : bound.getClass().getDeclaredFields()) {
                            f.setAccessible(true);
                            f.set(bound, Other.class.getDeclaredMethod("hidden3"));
                        }
                        /*EXTRA*/
                    }
                }
                record Rec(Object x) { static Object s() { return null; } }
                class Plain { Object y; public Object secret() { return new Payload(); } }
                class Other {
                    public Object hidden1() { return null; }
                    public Object hidden2() { return null; }
                    public Object hidden3() { return null; }
                }
                class Payload { }
                """.replace("/*EXTRA*/", appExtra));
        return s;
    }

    /**
     * Compiles the fixture and pins its gson classes.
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
        try (Stream<Path> files = Files.walk(out.resolve("com/google/gson"))) {
            for (Path f : files.filter(p -> p.toString().endsWith(".class")).toList()) {
                String name = out.relativize(f).toString().replace('\\', '/');
                pins.put(name.substring(0, name.length() - ".class".length()),
                        GsonPins.sha256(Files.readAllBytes(f)));
            }
        }
        GsonPins.setTestPins(pins);
        return out;
    }

    private static void solve(Path out, String options) {
        Probe.clear();
        Main.main("-cp", out.toString(), "-m", "App", "-a",
                "pta=implicit-entries:false;only-app:true;cs:ci;reflection-members:true;"
                        + options + "plugins:[" + Probe.class.getName() + "];");
    }

    private static boolean siteCalls(String callee) {
        return Probe.edges.stream().anyMatch(e -> e.contains(SITE) && e.contains(callee));
    }

    private static boolean accessorHolds(String name) {
        return Probe.accessors.stream().anyMatch(o -> o.contains(name));
    }

    @Test
    void siteRunsOnlyRecordAccessors() throws IOException {
        Path out = compile(sources(""));
        solve(out, "");
        assertNull(Probe.rule);
        assertTrue(siteCalls(PLAIN_SECRET), Probe.edges.toString());
        assertTrue(siteCalls(RECORD_ACCESSOR), Probe.edges.toString());
        World.reset();
        solve(out, ON);
        assertNotNull(Probe.rule, "the rule holds on the fixture");
        assertFalse(siteCalls(PLAIN_SECRET), Probe.edges.toString());
        assertTrue(siteCalls(RECORD_ACCESSOR), Probe.edges.toString());
    }

    @Test
    void reflectiveEntriesStoreNoAccessor() throws IOException {
        Path out = compile(sources(""));
        solve(out, "");
        for (String hidden : List.of("hidden1", "hidden2", "hidden3")) {
            assertTrue(accessorHolds(hidden), hidden + " " + Probe.accessors);
        }
        World.reset();
        solve(out, ON);
        assertNotNull(Probe.rule);
        assertFalse(accessorHolds("hidden1"), "createBoundField " + Probe.accessors);
        assertFalse(accessorHolds("hidden2"), "$2 constructor " + Probe.accessors);
        assertFalse(accessorHolds("hidden3"), "Field.set " + Probe.accessors);
        assertTrue(accessorHolds("x()"), Probe.accessors.toString());
    }

    @Test
    void optionOffIsTheSameAsWithoutIt() throws IOException {
        Path out = compile(sources(""));
        solve(out, "");
        List<String> without = List.copyOf(Probe.edges);
        List<String> accessors = List.copyOf(Probe.accessors);
        World.reset();
        solve(out, GsonWriteAccessors.OPTION + ":false;");
        assertEquals(without, Probe.edges);
        assertEquals(accessors, Probe.accessors);
    }

    @Test
    void standsDownOnAPinMismatch() throws IOException {
        Path out = compile(sources(""));
        Map<String, String> pins = Maps.newOrderedMap();
        pins.put("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory$2", "0".repeat(64));
        GsonPins.setTestPins(pins);
        assertStandsDown(out, "none");
    }

    @Test
    void standsDownOnASecondMethodInvokeInWrite() throws IOException {
        Map<String, String> s = sources("");
        String factory = "com/google/gson/internal/bind/ReflectiveTypeAdapterFactory";
        s.put(factory, s.get(factory).replace("writer.value(value);",
                "writer.value(value); if (value == null) { accessor.invoke(writer); }"));
        assertStandsDown(compile(s), "SD1");
    }

    @Test
    void standsDownOnTheStringCreateBoundField() throws IOException {
        assertStandsDown(compile(sources("Class.forName(\"createBoundField\");")), "SD-REF");
    }

    @Test
    void standsDownOnAStringNamingTheBoundField() throws IOException {
        assertStandsDown(compile(sources(
                "Class.forName(\"com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$2\");")), "SD-REF");
    }

    @Test
    void recordAccessorShape() throws IOException {
        Path out = compile(sources(""));
        solve(out, ON);
        JClass rec = World.get().getClassHierarchy().getClass("Rec");
        JClass plain = World.get().getClassHierarchy().getClass("Plain");
        assertNotNull(rec);
        assertNotNull(plain);
        assertTrue(GsonWriteAccessors.isRecordAccessor(rec.getDeclaredMethod("x")));
        assertFalse(GsonWriteAccessors.isRecordAccessor(plain.getDeclaredMethod("secret")));
        assertFalse(GsonWriteAccessors.isRecordAccessor(rec.getDeclaredMethod("equals")));
        assertFalse(GsonWriteAccessors.isRecordAccessor(rec.getDeclaredMethod("s")));
    }

    /**
     * @param code the code of the check after the pins that fails ("none"
     *             when the pins failed)
     */
    private void assertStandsDown(Path out, String code) {
        solve(out, ON);
        assertNull(Probe.rule, "the option stands down");
        assertEquals(code, Probe.code);
        assertTrue(siteCalls(PLAIN_SECRET), Probe.edges.toString());
        assertTrue(accessorHolds("hidden3"), Probe.accessors.toString());
    }

    /**
     * Takes the rule (and the code of a failed check after the pins) and,
     * at the end, the call edges and the objects of {@code val$accessor}
     * of the {@code $2} objects.
     */
    public static class Probe implements Plugin {

        static GsonWriteAccessors rule;

        static String code;

        static final List<String> edges = new ArrayList<>();

        static final List<String> accessors = new ArrayList<>();

        private Solver solver;

        static void clear() {
            rule = null;
            code = null;
            edges.clear();
            accessors.clear();
        }

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            rule = solver.getGsonWriteAccessors();
            try {
                GsonWriteAccessors.checkAfterPins(World.get().getClassHierarchy());
                code = "none";
            } catch (StandDown e) {
                code = e.code();
            }
        }

        @Override
        public void onFinish() {
            PointerAnalysisResult result = solver.getResult();
            JClass bound = World.get().getClassHierarchy()
                    .getClass("com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$2");
            assertNotNull(bound);
            JField accessor = bound.getDeclaredField("val$accessor");
            assertNotNull(accessor);
            for (Obj obj : result.getObjects()) {
                if (obj.getType() == bound.getType()) {
                    result.getPointsToSet(obj, accessor).forEach(o -> accessors.add(o.toString()));
                }
            }
            result.getCallGraph().edges().forEach(e -> edges.add(e.toString()));
            edges.sort(null);
            accessors.sort(null);
        }
    }
}
