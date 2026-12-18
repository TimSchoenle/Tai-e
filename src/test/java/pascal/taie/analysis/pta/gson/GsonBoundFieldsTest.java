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
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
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
 * Option {@code gson-bound-fields-instance-only} on a fake gson with the
 * bound-field shapes of gson 2.14.0 (Excluder mask stored in its
 * constructor, {@code BoundField.field} read by the {@code Field.get} of
 * {@code write} and the {@code Field.set} of {@code readIntoField}); the
 * pins are those of the compiled fixture, injected by the test hook.
 */
class GsonBoundFieldsTest {

    private static final String ON = GsonBoundFields.OPTION + ":true;";

    private static final String METHOD = "java.lang.reflect.Method";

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
        Map<String, String> s = Maps.newOrderedMap();
        s.put("com/google/gson/internal/Excluder", """
                package com.google.gson.internal;
                import java.lang.reflect.Field;
                import java.lang.reflect.Modifier;
                public final class Excluder {
                    private int modifiers = Modifier.TRANSIENT | Modifier.STATIC;
                    public Excluder withModifiers(int... mods) {
                        Excluder result = new Excluder();
                        result.modifiers = 0;
                        for (int m : mods) { result.modifiers |= m; }
                        return result;
                    }
                    public boolean excludeField(Field field, boolean serialize) {
                        if ((modifiers & field.getModifiers()) != 0) { return true; }
                        return field.isSynthetic();
                    }
                }
                """);
        s.put("com/google/gson/GsonBuilder", """
                package com.google.gson;
                import com.google.gson.internal.Excluder;
                public final class GsonBuilder {
                    private Excluder excluder = new Excluder();
                    public GsonBuilder excludeFieldsWithModifiers(int... modifiers) {
                        excluder = excluder.withModifiers(modifiers);
                        return this;
                    }
                    public Excluder excluder() { return excluder; }
                }
                """);
        s.put("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory", """
                package com.google.gson.internal.bind;
                import com.google.gson.internal.Excluder;
                import java.lang.reflect.Field;
                public final class ReflectiveTypeAdapterFactory {
                    private final Excluder excluder;
                    public ReflectiveTypeAdapterFactory(Excluder excluder) { this.excluder = excluder; }
                    private boolean includeField(Field f, boolean serialize) {
                        return !excluder.excludeField(f, serialize);
                    }
                    public BoundField[] getBoundFields(Class<?> raw) {
                        Field[] fields = raw.getDeclaredFields();
                        BoundField[] result = new BoundField[fields.length];
                        for (int i = 0; i < fields.length; ++i) {
                            Field field = fields[i];
                            boolean serialize = includeField(field, true);
                            boolean deserialize = includeField(field, false);
                            if (!serialize && !deserialize) { continue; }
                            field.setAccessible(true);
                            result[i] = createBoundField(field);
                        }
                        return result;
                    }
                    private BoundField createBoundField(Field boundField) {
                        return new BoundField(boundField.getName(), boundField) {
                            @Override public Object write(Object writer, Object source)
                                    throws IllegalAccessException {
                                return /*GET*/field.get(source);
                            }
                            @Override public void readIntoField(Object reader, Object target)
                                    throws IllegalAccessException {
                                Object value = ((Source) reader).next();
                                field.set(target, value);
                            }
                        };
                    }
                    public interface Source { Object next(); }
                    public abstract static class BoundField {
                        final String name;
                        final Field field;
                        protected BoundField(String name, Field field) {
                            this.name = name;
                            this.field = field;
                        }
                        public abstract Object write(Object writer, Object source)
                                throws IllegalAccessException;
                        public abstract void readIntoField(Object reader, Object target)
                                throws IllegalAccessException;
                    }
                    /*EXTRA_GSON*/
                }
                """);
        s.put("com/google/gson/internal/bind/EnumTypeAdapter", """
                package com.google.gson.internal.bind;
                import java.lang.reflect.Field;
                import java.util.ArrayList;
                import java.util.List;
                public final class EnumTypeAdapter {
                    public static List<Object> constants(Class<?> c) throws IllegalAccessException {
                        List<Object> out = new ArrayList<>();
                        for (Field f : c.getDeclaredFields()) {
                            if (f.isEnumConstant()) { out.add(f.get(null)); }
                        }
                        return out;
                    }
                }
                """);
        s.put("Model", """
                import com.google.gson.internal.bind.ReflectiveTypeAdapterFactory;
                import java.lang.reflect.Method;
                class Target {
                    static Method sm;
                    static Object sGet = new StaticOnly();
                    transient Object tr = new TransientOnly();
                    Object inst = new InstanceOnly();
                    class Inner { Object x = new InnerOnly(); }
                }
                class StaticOnly { } class TransientOnly { } class InstanceOnly { } class InnerOnly { }
                class Payload { }
                enum Color { RED, GREEN }
                class Values implements ReflectiveTypeAdapterFactory.Source {
                    public Object next() {
                        Object m;
                        try { m = Values.class.getDeclaredMethod("next"); }
                        catch (NoSuchMethodException e) { m = null; }
                        return m == null ? new Payload() : m;
                    }
                }
                """);
        s.put("App", """
                import com.google.gson.internal.Excluder;
                import com.google.gson.internal.bind.EnumTypeAdapter;
                import com.google.gson.internal.bind.ReflectiveTypeAdapterFactory;
                public class App {
                    public static void main(String[] args) throws Exception {
                        ReflectiveTypeAdapterFactory factory = new ReflectiveTypeAdapterFactory(new Excluder());
                        Target target = new Target();
                        Values source = new Values();
                        for (ReflectiveTypeAdapterFactory.BoundField f : factory.getBoundFields(Target.class)) {
                            f.readIntoField(source, target);
                            f.write(null, target);
                        }
                        Target.Inner inner = target.new Inner();
                        for (ReflectiveTypeAdapterFactory.BoundField f : factory.getBoundFields(Target.Inner.class)) {
                            f.write(null, inner);
                        }
                        EnumTypeAdapter.constants(Color.class);
                        /*EXTRA*/
                    }
                }
                """);
        return s;
    }

    private static <V> Map<String, V> copy(Map<String, V> map) {
        Map<String, V> copy = Maps.newOrderedMap();
        copy.putAll(map);
        return copy;
    }

    private static Map<String, String> with(String file, String marker, String code) {
        Map<String, String> s = sources();
        String text = s.get(file);
        assertTrue(text.contains(marker), marker);
        s.put(file, text.replace(marker, code));
        return s;
    }

    /**
     * Compiles the fixture and pins the compiled gson classes.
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

    private static void solve(Path out, String options) {
        Probe.clear();
        Main.main("-cp", out.toString(), "-m", "App", "-a",
                "pta=implicit-entries:false;only-app:true;cs:ci;reflection-members:true;" + options
                        + "plugins:[" + Probe.class.getName() + "];");
    }

    @Test
    void boundFieldSitesSkipStaticTransientAndSyntheticFields() throws IOException {
        Path out = compile(sources());
        solve(out, "");
        assertNull(Probe.rule);
        Map<String, Set<String>> off = copy(Probe.FACTS);
        World.reset();
        solve(out, ON);
        assertNotNull(Probe.rule, "the rule holds on the fixture");
        assertEquals(2, Probe.rule.sites().size());
        Map<String, Set<String>> on = copy(Probe.FACTS);
        // off: the Field.set stores the value into the static Method field and the transient field
        assertTrue(off.get("Target.sm").contains(METHOD), off.toString());
        assertTrue(off.get("Target.tr").containsAll(Set.of("Payload", METHOD)), off.toString());
        // on: no store into either
        assertEquals(Set.of(), on.get("Target.sm"), on.toString());
        assertEquals(Set.of("TransientOnly"), on.get("Target.tr"), on.toString());
        // the instance field gets the stores either way
        assertTrue(off.get("Target.inst").containsAll(Set.of("InstanceOnly", "Payload", METHOD)));
        assertEquals(off.get("Target.inst"), on.get("Target.inst"));
        // off: the Field.get of write reads the static, transient and synthetic (this$0) fields
        assertTrue(off.get("write").containsAll(Set.of("StaticOnly", "TransientOnly", "Target",
                "InstanceOnly", "InnerOnly")), off.toString());
        // on: only the bound instance fields
        assertEquals(Set.of("InstanceOnly", "InnerOnly", "Payload", METHOD), on.get("write"),
                on.toString());
        // EnumTypeAdapter's Field.get (static enum constants) is not a site
        assertTrue(on.get("enum").containsAll(Set.of("Color")), on.toString());
        assertEquals(off.get("enum"), on.get("enum"));
    }

    @Test
    void optionOffIsTheSameAsWithoutIt() throws IOException {
        Path out = compile(sources());
        solve(out, "");
        Map<String, Set<String>> without = copy(Probe.ALL);
        List<String> edges = Probe.EDGES.stream().sorted().toList();
        World.reset();
        solve(out, GsonBoundFields.OPTION + ":false;");
        assertNull(Probe.rule);
        assertEquals(without, Probe.ALL);
        assertEquals(edges, Probe.EDGES.stream().sorted().toList());
    }

    /**
     * A class outside gson that calls excludeFieldsWithModifiers may make
     * static or transient fields bound: the option stands down, the facts
     * are those of the option off.
     */
    @Test
    void callerOfExcludeFieldsWithModifiersStandsDown() throws IOException {
        Path out = compile(with("App", "/*EXTRA*/",
                "new com.google.gson.GsonBuilder().excludeFieldsWithModifiers(java.lang.reflect.Modifier.TRANSIENT);"));
        solve(out, "");
        Map<String, Set<String>> off = copy(Probe.ALL);
        World.reset();
        solve(out, ON);
        assertNull(Probe.rule);
        assertTrue(Probe.FACTS.get("Target.sm").contains(METHOD), Probe.FACTS.toString());
        assertEquals(off, Probe.ALL);
    }

    @Test
    void callerOfWithModifiersStandsDown() throws IOException {
        solve(compile(with("App", "/*EXTRA*/",
                "new Excluder().withModifiers(java.lang.reflect.Modifier.TRANSIENT);")), ON);
        assertNull(Probe.rule);
        assertTrue(Probe.FACTS.get("Target.sm").contains(METHOD), Probe.FACTS.toString());
    }

    @Test
    void stringNamingTheSetterStandsDown() throws IOException {
        solve(compile(with("App", "/*EXTRA*/",
                "System.out.println(\"excludeFieldsWithModifiers\");")), ON);
        assertNull(Probe.rule);
    }

    /**
     * Another gson method that changes the mask: stands down.
     */
    @Test
    void gsonMaskWriterElsewhereStandsDown() throws IOException {
        solve(compile(with("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory",
                "/*EXTRA_GSON*/",
                "static Excluder widen(Excluder e) { return e.withModifiers(0); }")), ON);
        assertNull(Probe.rule);
    }

    /**
     * The Field.get of write on another Field than this.field: the site
     * shape differs, the option stands down.
     */
    @Test
    void otherSiteShapeStandsDown() throws IOException {
        solve(compile(with("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory",
                "/*GET*/field.get(source)", "Object.class.getDeclaredFields()[0].get(source)")), ON);
        assertNull(Probe.rule);
    }

    @Test
    void pinMismatchStandsDown() throws IOException {
        Path out = compile(sources());
        Map<String, String> pins = copy(GsonPins.releases(LibraryData.NONE).get(0).pins());
        pins.replaceAll((k, v) -> k.endsWith("Excluder") ? "0".repeat(64) : v);
        GsonPins.setTestPins(pins);
        solve(out, ON);
        assertNull(Probe.rule);
        assertFalse(Probe.FACTS.get("Target.sm").isEmpty(), Probe.FACTS.toString());
    }

    /**
     * Records the rule at the start and, at the end, the objects of the
     * fields of Target, of the Field.get results of the bound field's write
     * and of EnumTypeAdapter, every variable's objects and the call edges.
     */
    public static class Probe implements Plugin {

        static GsonBoundFields rule;

        static final Map<String, Set<String>> FACTS = Maps.newOrderedMap();

        static final Map<String, Set<String>> ALL = Maps.newOrderedMap();

        static final List<String> EDGES = new ArrayList<>();

        private Solver solver;

        static void clear() {
            rule = null;
            FACTS.clear();
            ALL.clear();
            EDGES.clear();
        }

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            rule = solver.getGsonBoundFields();
        }

        @Override
        public void onFinish() {
            PointerAnalysisResult result = solver.getResult();
            JClass target = World.get().getClassHierarchy().getClass("Target");
            assertNotNull(target);
            FACTS.put("Target.sm", names(result.getPointsToSet(target.getDeclaredField("sm"))));
            Set<String> tr = Sets.newOrderedSet();
            Set<String> inst = Sets.newOrderedSet();
            for (Var v : method("App", "main").getIR().getVars()) {
                if (v.getName().equals("target") || v.getType().getName().equals("Target")) {
                    for (Obj base : result.getPointsToSet(v)) {
                        tr.addAll(names(result.getPointsToSet(base, target.getDeclaredField("tr"))));
                        inst.addAll(names(result.getPointsToSet(base, target.getDeclaredField("inst"))));
                    }
                }
            }
            FACTS.put("Target.tr", tr);
            FACTS.put("Target.inst", inst);
            Set<String> write = Sets.newOrderedSet();
            for (JClass c : World.get().getClassHierarchy().allClasses().toList()) {
                if (c.getName().startsWith("com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$")
                        && !c.getName().endsWith("BoundField") && !c.getName().endsWith("Source")) {
                    JMethod m = c.getDeclaredMethods().stream()
                            .filter(x -> x.getName().equals("write")).findFirst().orElseThrow();
                    write.addAll(results(result, m, "get"));
                }
            }
            FACTS.put("write", write);
            FACTS.put("enum", results(result, method("com.google.gson.internal.bind.EnumTypeAdapter",
                    "constants"), "get"));
            result.getCallGraph().reachableMethods().forEach(m -> {
                for (Var v : m.getIR().getVars()) {
                    ALL.put(m + "/" + v.getName(), names(result.getPointsToSet(v)));
                }
            });
            result.getCallGraph().edges().forEach(e -> EDGES.add(e.toString()));
        }

        private static JMethod method(String className, String name) {
            JClass c = World.get().getClassHierarchy().getClass(className);
            assertNotNull(c, className);
            return c.getDeclaredMethods().stream().filter(m -> m.getName().equals(name))
                    .findFirst().orElseThrow();
        }

        private static Set<String> results(PointerAnalysisResult result, JMethod m, String callee) {
            Set<String> out = Sets.newOrderedSet();
            for (Stmt stmt : m.getIR().getStmts()) {
                if (stmt instanceof Invoke invoke && invoke.getResult() != null
                        && invoke.getMethodRef().getName().equals(callee)
                        && invoke.getMethodRef().getDeclaringClass().getName()
                        .equals("java.lang.reflect.Field")) {
                    out.addAll(names(result.getPointsToSet(invoke.getResult())));
                }
            }
            return out;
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
