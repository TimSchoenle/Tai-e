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
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code gson-read-targets-kept} on the fake gson of
 * {@link GsonReadClosureTest} with a bound-field read chain of the shape of
 * gson 2.14.0 (the pins are those of the compiled fixture, injected by the
 * test hook). The application reaches {@code readIntoField} also by
 * {@code Method.invoke} with objects gson never makes: the option drops
 * those as targets of the {@code Field.set}.
 */
class GsonReadTargetsTest {

    private static final String CLOSURE = "gson-read-closure:true;pfg-transfer-union:true;";

    private static final String ON = GsonReadTargets.OPTION + ":true;";

    private static final String PAYLOAD = "Payload";

    @TempDir
    private Path dir;

    private int compiles;

    @AfterEach
    void reset() {
        Probe.clear();
        GsonPins.setTestPins(null);
        World.reset();
    }

    private static Map<String, String> sources() {
        Map<String, String> s = GsonReadClosureTest.sources();
        s.put("com/google/gson/InstanceCreator", """
                package com.google.gson;
                import java.lang.reflect.Type;
                public interface InstanceCreator<T> { T createInstance(Type type); }
                """);
        s.put("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory", """
                package com.google.gson.internal.bind;
                import com.google.gson.Gson;
                import com.google.gson.TypeAdapter;
                import com.google.gson.TypeAdapterFactory;
                import com.google.gson.internal.ConstructorConstructor;
                import com.google.gson.internal.ObjectConstructor;
                import com.google.gson.reflect.TypeToken;
                import java.lang.reflect.Constructor;
                import java.lang.reflect.Field;
                public final class ReflectiveTypeAdapterFactory implements TypeAdapterFactory {
                    private final ConstructorConstructor cc = new ConstructorConstructor();
                    public <T> TypeAdapter<T> create(Gson gson, TypeToken<T> type) {
                        return new FieldReflectionAdapter<T>(cc.get(type, true),
                                bound(((Class<?>) type.getType()).getDeclaredFields()));
                    }
                    public static Object[] boundOf(Object src) {
                        return bound(src.getClass().getDeclaredFields());
                    }
                    private static BoundField[] bound(Field[] fields) {
                        BoundField[] out = new BoundField[fields.length];
                        for (int i = 0; i < fields.length; ++i) {
                            out[i] = createBoundField(fields[i]);
                        }
                        return out;
                    }
                    private static BoundField createBoundField(Field boundField) {
                        return new BoundField(boundField) {
                            @Override void readIntoField(Object reader, Object target)
                                    throws IllegalAccessException {
                                Object value = ((Source) reader).next();
                                field.set(target, value);
                            }
                        };
                    }
                    public interface Source { Object next(); }
                    public abstract static class BoundField {
                        final Field field;
                        BoundField(Field field) { this.field = field; }
                        abstract void readIntoField(Object reader, Object target)
                                throws IllegalAccessException;
                    }
                    public abstract static class Adapter<T, A> extends TypeAdapter<T> {
                        final BoundField[] fields;
                        Adapter(BoundField[] fields) { this.fields = fields; }
                        @Override public T read(Object in) {
                            A accumulator = createAccumulator();
                            try {
                                for (BoundField f : fields) { readField(accumulator, in, f); }
                            } catch (IllegalAccessException e) { throw new RuntimeException(e); }
                            return finalize(accumulator);
                        }
                        abstract A createAccumulator();
                        abstract void readField(A accumulator, Object in, BoundField field)
                                throws IllegalAccessException;
                        abstract T finalize(A accumulator);
                    }
                    public static final class FieldReflectionAdapter<T> extends Adapter<T, T> {
                        private final ObjectConstructor<T> constructor;
                        FieldReflectionAdapter(ObjectConstructor<T> constructor, BoundField[] fields) {
                            super(fields);
                            this.constructor = constructor;
                        }
                        @Override T createAccumulator() { return constructor.construct(); }
                        @Override void readField(T accumulator, Object in, BoundField field)
                                throws IllegalAccessException {
                            field.readIntoField(in, accumulator);
                        }
                        @Override T finalize(T accumulator) { return accumulator; }
                    }
                    public static final class RecordAdapter {
                        private final Constructor<?> constructor;
                        public RecordAdapter(Class<?> raw) throws NoSuchMethodException {
                            constructor = raw.getDeclaredConstructor();
                        }
                        public Object finalize(Object[] args) {
                            try { return constructor.newInstance(args); }
                            catch (Exception e) { throw new RuntimeException(e); }
                        }
                    }
                }
                """);
        s.put("Model", s.get("Model") + """
                class Doc { Object slot; }
                class Foreign { Object slot; }
                class Bag extends java.util.ArrayList<Object> { Object slot; }
                class Payload { }
                class Values implements com.google.gson.internal.bind.ReflectiveTypeAdapterFactory.Source {
                    public Object next() { return new Payload(); }
                }
                """);
        return with(s, "App", "/*EXTRA*/", """
                GSON.getAdapter(Doc.class).read(new Values());
                foreign(new Foreign());
                foreign(new Bag());
                /*EXTRA*/""");
    }

    private static Map<String, Set<String>> copy(Map<String, Set<String>> map) {
        Map<String, Set<String>> copy = Maps.newOrderedMap();
        copy.putAll(map);
        return copy;
    }

    private static Map<String, String> with(Map<String, String> s, String file, String marker,
                                            String code) {
        String text = s.get(file);
        assertTrue(text.contains(marker), marker);
        s.put(file, text.replace(marker, code));
        return s;
    }

    /**
     * The application method that reaches every declared method of the
     * bound fields of the target's class by reflection, with the target.
     */
    private static Map<String, String> withForeignCall(Map<String, String> s) {
        return with(s, "App", "static Object[] touch() {", """
                static void foreign(Object target) throws Exception {
                        for (Object f : com.google.gson.internal.bind.ReflectiveTypeAdapterFactory.boundOf(target)) {
                            for (java.lang.reflect.Method m : f.getClass().getDeclaredMethods()) {
                                m.setAccessible(true);
                                m.invoke(f, new Values(), target);
                            }
                        }
                    }
                    static Object[] touch() {""");
    }

    /**
     * Compiles the fixture (Missing into a separate directory that is not
     * on the analysed class path, so it is phantom) and pins the compiled
     * gson classes.
     */
    private Path compile(Map<String, String> sources) throws IOException {
        Path root = dir.resolve("c" + compiles++);
        Path lib = root.resolve("lib");
        Path out = root.resolve("out");
        Path src = root.resolve("src");
        Files.createDirectories(lib);
        Files.createDirectories(out);
        Path missing = src.resolve("missing/Missing.java");
        Files.createDirectories(missing.getParent());
        Files.writeString(missing, "public class Missing { }\n");
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-d", lib.toString(), missing.toString()));
        List<String> args = new ArrayList<>(List.of("-d", out.toString(), "-cp", lib.toString()));
        for (Map.Entry<String, String> e : sources.entrySet()) {
            Path file = src.resolve("main/" + e.getKey() + ".java");
            Files.createDirectories(file.getParent());
            Files.writeString(file, e.getValue());
            args.add(file.toString());
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                args.toArray(String[]::new)));
        Map<String, String> pins = Maps.newOrderedMap();
        Path gson = out.resolve("com/google/gson");
        try (Stream<Path> files = Files.walk(gson)) {
            for (Path f : files.filter(p -> p.toString().endsWith(".class")).toList()) {
                String name = out.relativize(f).toString().replace('\\', '/');
                pins.put(name.substring(0, name.length() - ".class".length()),
                        GsonPins.sha256(Files.readAllBytes(f)));
            }
        }
        GsonPins.setTestPins(pins);
        return out;
    }

    /**
     * Solves with the class path entry as the only one and as the entry jar
     * of the read closure.
     */
    private static void solve(Path out, String options) {
        Probe.clear();
        Main.main("-cp", out.toString(), "-m", "App", "-a",
                "pta=implicit-entries:false;only-app:true;cs:ci;reflection-members:true;"
                        + "gson-entry-jars:" + out + ";" + options
                        + "plugins:[" + Probe.class.getName() + "];");
    }

    private Path compileFixture() throws IOException {
        return compile(withForeignCall(sources()));
    }

    @Test
    void targetsOutsideTheKeepSetGetNoField() throws IOException {
        Path out = compileFixture();
        solve(out, CLOSURE);
        assertNotNull(Probe.closure);
        assertTrue(Probe.closure.isActive(), String.valueOf(Probe.closure.standDownMessage()));
        assertNull(Probe.rule);
        Map<String, Set<String>> off = copy(Probe.SLOTS);
        World.reset();
        solve(out, CLOSURE + ON);
        assertNotNull(Probe.rule, "the rule holds on the fixture");
        Map<String, Set<String>> on = copy(Probe.SLOTS);
        assertTrue(off.get("Foreign").contains(PAYLOAD), off.toString());
        assertTrue(off.get("Doc").contains(PAYLOAD), off.toString());
        assertTrue(off.get("Bag").contains(PAYLOAD), off.toString());
        assertFalse(on.get("Foreign").contains(PAYLOAD), on.toString());
        assertTrue(on.get("Doc").contains(PAYLOAD), on.toString());
        assertTrue(on.get("Bag").contains(PAYLOAD), on.toString());
    }

    @Test
    void optionOffIsTheSameAsWithoutIt() throws IOException {
        Path out = compileFixture();
        solve(out, CLOSURE);
        Map<String, Set<String>> without = copy(Probe.ALL);
        List<String> edges = Probe.EDGES.stream().sorted().toList();
        World.reset();
        solve(out, CLOSURE + GsonReadTargets.OPTION + ":false;");
        assertNull(Probe.rule);
        assertEquals(without, Probe.ALL);
        assertEquals(edges, Probe.EDGES.stream().sorted().toList());
    }

    /**
     * Without the reflective calls nothing reaches the site that the option
     * drops: on and off give the same points-to sets and call edges.
     */
    @Test
    void onWithoutForeignTargetsIsTheSameAsOff() throws IOException {
        Path out = compile(with(sources(), "App", "static Object[] touch() {", """
                static void foreign(Object target) { }
                    static Object[] touch() {"""));
        solve(out, CLOSURE);
        Map<String, Set<String>> off = copy(Probe.ALL);
        List<String> edges = Probe.EDGES.stream().sorted().toList();
        assertTrue(Probe.SLOTS.get("Doc").contains(PAYLOAD), Probe.SLOTS.toString());
        World.reset();
        solve(out, CLOSURE + ON);
        assertNotNull(Probe.rule, "the rule holds on the fixture");
        assertEquals(off, Probe.ALL);
        assertEquals(edges, Probe.EDGES.stream().sorted().toList());
    }

    @Test
    void standsDownWithoutTheReadClosure() throws IOException {
        Path out = compileFixture();
        solve(out, ON);
        assertNull(Probe.rule);
        assertEquals("SD-CLOSURE", Probe.code);
        assertTrue(Probe.SLOTS.get("Foreign").contains(PAYLOAD), Probe.SLOTS.toString());
    }

    /**
     * A lambda implementing InstanceCreator has no class in the hierarchy;
     * the type in its invokedynamic and cast stands the option down.
     */
    @Test
    void standsDownOnALambdaInstanceCreator() throws IOException {
        assertStandsDown(with(withForeignCall(sources()), "App", "/*EXTRA*/",
                "String.valueOf((com.google.gson.InstanceCreator<Object>) t -> new Foreign());"),
                "SD-CHAIN");
    }

    @Test
    void standsDownOnAnInstanceCreator() throws IOException {
        Map<String, String> s = withForeignCall(sources());
        s.put("Model", s.get("Model") + """
                class Creator implements com.google.gson.InstanceCreator<Object> {
                    public Object createInstance(java.lang.reflect.Type type) { return new Foreign(); }
                }
                """);
        assertStandsDown(with(s, "App", "/*EXTRA*/", "new Creator();"), "SD-CREATOR");
    }

    @Test
    void standsDownOnAChainName() throws IOException {
        assertStandsDown(with(withForeignCall(sources()), "App", "/*EXTRA*/",
                "String.valueOf(\"readIntoField\");"), "SD-CHAIN");
    }

    @Test
    void standsDownOnAForeignObjectConstructor() throws IOException {
        Map<String, String> s = withForeignCall(sources());
        s.put("Model", s.get("Model") + """
                class Maker implements com.google.gson.internal.ObjectConstructor<Object> {
                    public Object construct() { return new Foreign(); }
                }
                """);
        assertStandsDown(with(s, "App", "/*EXTRA*/", "new Maker();"), "SD-SUBTYPE");
    }

    /**
     * A gson method other than readField that calls readIntoField may pass
     * any target: the option stands down.
     */
    @Test
    void standsDownOnAnotherReadIntoFieldCall() throws IOException {
        String factory = "com/google/gson/internal/bind/ReflectiveTypeAdapterFactory";
        Map<String, String> s = with(withForeignCall(sources()), factory,
                "    public interface Source { Object next(); }", """
                    public interface Source { Object next(); }
                    public static void other(Object f, Object target) throws IllegalAccessException {
                        ((BoundField) f).readIntoField(null, target);
                    }""");
        assertStandsDown(with(s, "App", "/*EXTRA*/",
                "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory.other(null, new Foreign());"), "SD1");
    }

    private void assertStandsDown(Map<String, String> sources, String code) throws IOException {
        Path out = compile(sources);
        solve(out, CLOSURE + ON);
        assertNotNull(Probe.closure);
        assertTrue(Probe.closure.isActive(), String.valueOf(Probe.closure.standDownMessage()));
        assertNull(Probe.rule, "the option stands down");
        assertEquals(code, Probe.code);
        assertTrue(Probe.SLOTS.get("Foreign").contains(PAYLOAD), Probe.SLOTS.toString());
    }

    @Test
    void admitsByType() throws IOException {
        Path out = compileFixture();
        solve(out, CLOSURE + ON);
        GsonReadTargets rule = Probe.rule;
        assertNotNull(rule);
        TypeSystem types = World.get().getTypeSystem();
        assertTrue(rule.admits(types.getClassType("Doc")));
        assertFalse(rule.admits(types.getClassType("Foreign")));
        assertTrue(rule.admits(types.getClassType("Bag")));
        assertTrue(rule.admits(types.getClassType("java.util.HashMap")));
        assertTrue(rule.admits(types.getClassType("Missing")));
    }

    /**
     * Takes the rule, the read closure and, at the end, the points-to sets
     * of the field {@code slot} of the objects of Doc, Foreign and Bag, of
     * every variable, and the call edges.
     */
    public static class Probe implements Plugin {

        static GsonReadTargets rule;

        static GsonReadClosure closure;

        /**
         * The code of the failed check when the rule stood down.
         */
        static String code;

        static final Map<String, Set<String>> SLOTS = Maps.newOrderedMap();

        static final Map<String, Set<String>> ALL = Maps.newOrderedMap();

        static final List<String> EDGES = new ArrayList<>();

        private Solver solver;

        static void clear() {
            rule = null;
            closure = null;
            code = null;
            SLOTS.clear();
            ALL.clear();
            EDGES.clear();
        }

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            rule = solver.getGsonReadTargets();
            closure = solver.getGsonReadClosure();
            code = null;
            if (rule == null) {
                ClassHierarchy hierarchy = World.get().getClassHierarchy();
                try {
                    GsonReadTargets.checkAfterPins(hierarchy, World.get().getTypeSystem(), closure);
                    code = "none";
                } catch (StandDown e) {
                    code = e.code();
                }
            }
        }

        @Override
        public void onFinish() {
            PointerAnalysisResult result = solver.getResult();
            for (String name : List.of("Doc", "Foreign", "Bag")) {
                JClass c = World.get().getClassHierarchy().getClass(name);
                assertNotNull(c, name);
                JField slot = c.getDeclaredField("slot");
                assertNotNull(slot, name);
                Set<String> values = Sets.newOrderedSet();
                for (Obj obj : result.getObjects()) {
                    if (obj.getType().getName().equals(name)) {
                        values.addAll(names(result.getPointsToSet(obj, slot)));
                    }
                }
                SLOTS.put(name, values);
            }
            result.getCallGraph().reachableMethods().forEach(m -> {
                for (Var v : m.getIR().getVars()) {
                    ALL.put(m + "/" + v.getName(), names(result.getPointsToSet(v)));
                }
            });
            result.getCallGraph().edges().forEach(e -> EDGES.add(e.toString()));
        }

        private static Set<String> names(Set<Obj> objs) {
            Set<String> out = Sets.newOrderedSet();
            for (Obj obj : objs) {
                out.add(obj.getType().getName());
            }
            return out;
        }
    }
}
