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
import pascal.taie.language.classes.ClassMember;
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

class GsonReflectGuards2Test {

    private static final String ON = GsonReflectGuards2.OPTION + ":true;";

    /**
     * Every class whose Class object reaches the two lookups through the
     * merged TypeToken of the fixture.
     */
    private static final Set<String> ALL_CLASSES = Set.of("Plain", "Rec", "Annotated", "AdapterValue",
            "App$1", "App$2", "App$1Local", "App$1LocalAdapter", "App$1Local2");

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
        s.put("com/google/gson/reflect/TypeToken", """
                package com.google.gson.reflect;
                public class TypeToken<T> {
                    private final Class<? super T> rawType;
                    TypeToken(Class<? super T> rawType) { this.rawType = rawType; }
                    public final Class<? super T> getRawType() { return rawType; }
                    public static <T> TypeToken<T> get(Class<T> type) { return new TypeToken<>(type); }
                }
                """);
        s.put("com/google/gson/annotations/JsonAdapter", """
                package com.google.gson.annotations;
                import java.lang.annotation.ElementType;
                import java.lang.annotation.Retention;
                import java.lang.annotation.RetentionPolicy;
                import java.lang.annotation.Target;
                @Retention(RetentionPolicy.RUNTIME)
                @Target({ElementType.TYPE, ElementType.FIELD})
                public @interface JsonAdapter { Class<?> value(); }
                """);
        s.put("com/google/gson/Gson", """
                package com.google.gson;
                import com.google.gson.internal.ConstructorConstructor;
                import com.google.gson.internal.bind.CollectionTypeAdapterFactory;
                import com.google.gson.internal.bind.JsonAdapterAnnotationTypeAdapterFactory;
                import com.google.gson.internal.bind.ReflectiveTypeAdapterFactory;
                import com.google.gson.reflect.TypeToken;
                public final class Gson {
                    private final ConstructorConstructor cc = new ConstructorConstructor();
                    private final JsonAdapterAnnotationTypeAdapterFactory adapters =
                            new JsonAdapterAnnotationTypeAdapterFactory(cc);
                    private final CollectionTypeAdapterFactory collections = new CollectionTypeAdapterFactory(cc);
                    private final ReflectiveTypeAdapterFactory reflective = new ReflectiveTypeAdapterFactory(cc);
                    public void make(TypeToken<?> type) {
                        adapters.create(type);
                        collections.create(type);
                        reflective.create(this, type);
                    }
                }
                """);
        s.put("com/google/gson/internal/ConstructorConstructor", """
                package com.google.gson.internal;
                import com.google.gson.reflect.TypeToken;
                import java.lang.reflect.Constructor;
                public final class ConstructorConstructor {
                    public <T> Object get(TypeToken<T> type) { return get(type, true); }
                    public <T> Object get(TypeToken<T> type, boolean allow) {
                        Class<? super T> raw = type.getRawType();
                        return newDefaultConstructor(raw, allow);
                    }
                    private static Object newDefaultConstructor(Class<?> raw, boolean allow) {
                        try {
                            Constructor<?> c = raw.getDeclaredConstructor(new Class<?>[0]);
                            return c.newInstance(new Object[0]);
                        } catch (ReflectiveOperationException e) {
                            return null;
                        }
                    }
                }
                """);
        s.put("com/google/gson/internal/reflect/ReflectionHelper", """
                package com.google.gson.internal.reflect;
                import java.lang.reflect.Constructor;
                import java.lang.reflect.Modifier;
                public final class ReflectionHelper {
                    private static final RecordHelper RECORD_HELPER = new RecordSupportedHelper();
                    public static boolean isRecord(Class<?> raw) { return RECORD_HELPER.isRecord(raw); }
                    public static <T> Constructor<T> getCanonicalRecordConstructor(Class<T> raw) {
                        return RECORD_HELPER.getCanonicalRecordConstructor(raw);
                    }
                    public static boolean isStatic(Class<?> c) { return Modifier.isStatic(c.getModifiers()); }
                    public static boolean isAnonymousOrNonStaticLocal(Class<?> c) {
                        return !isStatic(c) && (c.isAnonymousClass() || c.isLocalClass());
                    }
                    private abstract static class RecordHelper {
                        abstract boolean isRecord(Class<?> clazz);
                        abstract <T> Constructor<T> getCanonicalRecordConstructor(Class<T> raw);
                    }
                    private static final class RecordSupportedHelper extends RecordHelper {
                        @Override boolean isRecord(Class<?> clazz) { return clazz.isRecord(); }
                        @Override <T> Constructor<T> getCanonicalRecordConstructor(Class<T> raw) {
                            try {
                                Class<?>[] types = new Class<?>[1];
                                types[0] = int.class;
                                return raw.getDeclaredConstructor(types);
                            } catch (NoSuchMethodException e) {
                                throw new IllegalStateException(e);
                            }
                        }
                    }
                }
                """);
        s.put("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory", """
                package com.google.gson.internal.bind;
                import com.google.gson.Gson;
                import com.google.gson.internal.ConstructorConstructor;
                import com.google.gson.internal.reflect.ReflectionHelper;
                import com.google.gson.reflect.TypeToken;
                import java.lang.reflect.Constructor;
                public final class ReflectiveTypeAdapterFactory {
                    private final ConstructorConstructor cc;
                    public ReflectiveTypeAdapterFactory(ConstructorConstructor cc) { this.cc = cc; }
                    public Object create(Gson gson, TypeToken<?> type) {
                        Class<?> raw = type.getRawType();
                        /*OBJECT*/if (!Object.class.isAssignableFrom(raw)) { return null; }
                        /*ANON*/if (ReflectionHelper.isAnonymousOrNonStaticLocal(raw)) { return null; }
                        /*RECORD*/if (ReflectionHelper.isRecord(raw)) {
                            return new RecordAdapter<>(raw);
                        }
                        return cc.get(type, true);
                    }
                    static final class RecordAdapter<T> {
                        private final Constructor<T> constructor;
                        RecordAdapter(Class<T> raw) {
                            this.constructor = ReflectionHelper.getCanonicalRecordConstructor(raw);
                        }
                        T construct(Object[] args) throws ReflectiveOperationException {
                            return constructor.newInstance(args);
                        }
                    }
                }
                """);
        s.put("com/google/gson/internal/bind/CollectionTypeAdapterFactory", """
                package com.google.gson.internal.bind;
                import com.google.gson.internal.ConstructorConstructor;
                import com.google.gson.reflect.TypeToken;
                import java.util.Collection;
                public final class CollectionTypeAdapterFactory {
                    private final ConstructorConstructor cc;
                    public CollectionTypeAdapterFactory(ConstructorConstructor cc) { this.cc = cc; }
                    public Object create(TypeToken<?> type) {
                        Class<?> raw = type.getRawType();
                        /*COLL*/if (!Collection.class.isAssignableFrom(raw)) { return null; }
                        return cc.get(type, false);
                    }
                }
                """);
        s.put("com/google/gson/internal/bind/JsonAdapterAnnotationTypeAdapterFactory", """
                package com.google.gson.internal.bind;
                import com.google.gson.annotations.JsonAdapter;
                import com.google.gson.internal.ConstructorConstructor;
                import com.google.gson.reflect.TypeToken;
                public final class JsonAdapterAnnotationTypeAdapterFactory {
                    private final ConstructorConstructor cc;
                    public JsonAdapterAnnotationTypeAdapterFactory(ConstructorConstructor cc) { this.cc = cc; }
                    public Object create(TypeToken<?> type) {
                        JsonAdapter annotation = type.getRawType().getAnnotation(JsonAdapter.class);
                        if (annotation == null) { return null; }
                        return createAdapter(cc, annotation.value());
                    }
                    private static Object createAdapter(ConstructorConstructor cc, Class<?> value) {
                        return cc.get(TypeToken.get(value), true);
                    }
                }
                """);
        s.put("Model", """
                import com.google.gson.annotations.JsonAdapter;
                class Plain { public Plain() { } }
                record Rec(int id) { }
                class AdapterValue { }
                @JsonAdapter(AdapterValue.class) class Annotated { }
                """);
        s.put("App", """
                import com.google.gson.Gson;
                import com.google.gson.annotations.JsonAdapter;
                import com.google.gson.reflect.TypeToken;
                import java.util.ArrayList;
                import java.util.List;
                public class App {
                    public static void main(String[] args) {
                        Gson gson = new Gson();
                        class Local { }
                        class LocalAdapter { }
                        @JsonAdapter(LocalAdapter.class) class Local2 { }
                        record LR(int a) { }
                        Object anon = new Object() { };
                        List<String> anonList = new ArrayList<String>() { };
                        gson.make(TypeToken.get(Plain.class));
                        gson.make(TypeToken.get(Rec.class));
                        gson.make(TypeToken.get(Annotated.class));
                        gson.make(TypeToken.get(Local.class));
                        gson.make(TypeToken.get(Local2.class));
                        gson.make(TypeToken.get(anon.getClass()));
                        gson.make(TypeToken.get(anonList.getClass()));
                        /*EXTRA*/
                    }
                }
                """);
        return s;
    }

    private static Map<String, String> with(String file, String marker, String code) {
        Map<String, String> s = sources();
        String text = s.get(file);
        assertTrue(text.contains(marker), marker);
        s.put(file, text.replace(marker, code));
        return s;
    }

    private static <V> Map<String, V> copy(Map<String, V> map) {
        Map<String, V> copy = Maps.newOrderedMap();
        copy.putAll(map);
        return copy;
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
    void guardsCutTheReceiversOfTheTwoLookups() throws IOException {
        Path out = compile(sources());
        solve(out, "");
        assertNull(Probe.rule);
        Map<String, Set<String>> off = copy(Probe.FACTS);
        World.reset();
        solve(out, ON);
        assertNotNull(Probe.rule, "the option holds on the fixture");
        assertEquals(Set.of("RECORD_CTOR", "NO_ANON"), Probe.rule.activeGuards());
        Map<String, Set<String>> on = copy(Probe.FACTS);
        // off: the merged TypeToken carries every class to both lookups
        assertEquals(ALL_CLASSES, off.get("record"), off.toString());
        assertEquals(ALL_CLASSES, off.get("default"), off.toString());
        // on: the canonical constructor only of the record
        assertEquals(Set.of("Rec"), on.get("record"), on.toString());
        // on: no anonymous or local class, except the anonymous ArrayList
        // (the collection factory tests Collection) and the local class that
        // is a @JsonAdapter value
        Set<String> kept = Sets.newSet(ALL_CLASSES);
        kept.removeAll(Set.of("App$1", "App$1Local", "App$1Local2"));
        assertEquals(kept, on.get("default"), on.toString());
    }

    @Test
    void classFileTestMatchesTheJdk() throws IOException {
        Path out = compile(sources());
        solve(out, ON);
        assertNotNull(Probe.rule);
        // read through the rule: the solve releases the class files of
        // classes whose IR it built
        Map<String, Boolean> expected = Map.of("Plain", false, "Rec", false, "App$1", true,
                "App$2", true, "App$1Local", true, "App$1LocalAdapter", true, "App$1Local2", true,
                // a local record is static (InnerClasses ACC_STATIC)
                "App$1LR", false);
        expected.forEach((name, anonymous) -> {
            JClass c = World.get().getClassHierarchy().getClass(name);
            assertNotNull(c, name);
            assertEquals(anonymous, Probe.rule.isAnonymous(c), name);
        });
    }

    @Test
    void optionOffIsTheSameAsWithoutIt() throws IOException {
        Path out = compile(sources());
        solve(out, "");
        Map<String, Set<String>> without = copy(Probe.ALL);
        List<String> edges = Probe.EDGES.stream().sorted().toList();
        World.reset();
        solve(out, GsonReflectGuards2.OPTION + ":false;");
        assertNull(Probe.rule);
        assertEquals(without, Probe.ALL);
        assertEquals(edges, Probe.EDGES.stream().sorted().toList());
    }

    /**
     * create constructs RecordAdapter without the isRecord test: the record
     * guard stands down.
     */
    @Test
    void adapterWithoutRecordTestStandsDownTheRecordGuard() throws IOException {
        solve(compile(with("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory",
                "/*RECORD*/if (ReflectionHelper.isRecord(raw))", "if (raw.getName().length() > 3)")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("NO_ANON"), Probe.rule.activeGuards());
        assertTrue(Probe.FACTS.get("record").containsAll(Set.of("Plain", "Rec")), Probe.FACTS.toString());
    }

    /**
     * create calls isRecord(raw) but constructs RecordAdapter whatever the
     * result: the record guard stands down.
     */
    @Test
    void recordTestThatDoesNotGuardStandsDownTheRecordGuard() throws IOException {
        solve(compile(with("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory",
                "/*RECORD*/if (ReflectionHelper.isRecord(raw))",
                "boolean rec = ReflectionHelper.isRecord(raw);\n        System.out.println(rec);\n"
                        + "        if (raw.getName().length() > 3)")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("NO_ANON"), Probe.rule.activeGuards());
    }

    @Test
    void stringNamingTheCanonicalLookupStandsDownTheRecordGuard() throws IOException {
        solve(compile(with("App", "/*EXTRA*/",
                "System.out.println(\"getCanonicalRecordConstructor\");")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("NO_ANON"), Probe.rule.activeGuards());
    }

    /**
     * create calls get without the anonymous test: the no-anonymous guard
     * stands down.
     */
    @Test
    void getWithoutAnonymousTestStandsDownTheAnonymousGuard() throws IOException {
        String factory = "com/google/gson/internal/bind/ReflectiveTypeAdapterFactory";
        Map<String, String> s = with(factory,
                "/*ANON*/if (ReflectionHelper.isAnonymousOrNonStaticLocal(raw)) { return null; }", "");
        s.put(factory, s.get(factory).replace(
                "/*OBJECT*/if (!Object.class.isAssignableFrom(raw)) { return null; }", ""));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD_CTOR"), Probe.rule.activeGuards());
        assertTrue(Probe.FACTS.get("default").containsAll(Set.of("App$1", "App$1Local")),
                Probe.FACTS.toString());
    }

    /**
     * The collection factory calls get without its Collection test: the
     * no-anonymous guard stands down.
     */
    @Test
    void collectionFactoryWithoutTestStandsDownTheAnonymousGuard() throws IOException {
        solve(compile(with("com/google/gson/internal/bind/CollectionTypeAdapterFactory",
                "/*COLL*/if (!Collection.class.isAssignableFrom(raw)) { return null; }",
                "if (raw == null) { return null; }")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD_CTOR"), Probe.rule.activeGuards());
    }

    @Test
    void pinMismatchStandsDownEveryGuard() throws IOException {
        Path out = compile(sources());
        Map<String, String> pins = copy(GsonPins.releases(LibraryData.NONE).get(0).pins());
        pins.replaceAll((k, v) -> k.endsWith("ConstructorConstructor") ? "0".repeat(64) : v);
        GsonPins.setTestPins(pins);
        solve(out, ON);
        assertNull(Probe.rule);
        assertFalse(Probe.FACTS.get("default").isEmpty(), Probe.FACTS.toString());
        assertTrue(Probe.FACTS.get("record").contains("Plain"), Probe.FACTS.toString());
    }

    /**
     * Records the rule at the start and, at the end, the declaring classes
     * of the constructor objects at the two guarded lookups, every
     * variable's objects and the call edges.
     */
    public static class Probe implements Plugin {

        static GsonReflectGuards2 rule;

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
            rule = solver.getGsonReflectGuards2();
        }

        @Override
        public void onFinish() {
            PointerAnalysisResult result = solver.getResult();
            FACTS.put("record", members(result, method(
                    "com.google.gson.internal.reflect.ReflectionHelper$RecordSupportedHelper",
                    "getCanonicalRecordConstructor")));
            FACTS.put("default", members(result, method(
                    "com.google.gson.internal.ConstructorConstructor", "newDefaultConstructor")));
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
            return c.getDeclaredMethods().stream().filter(m -> m.getName().equals(name)
                            && !m.isAbstract()).filter(m -> !m.getIR().invokes(false).toList().isEmpty())
                    .findFirst().orElseThrow();
        }

        /**
         * @return the declaring classes of the constructor objects the
         * getDeclaredConstructor calls in the method give
         */
        private static Set<String> members(PointerAnalysisResult result, JMethod m) {
            Set<String> out = Sets.newOrderedSet();
            for (Stmt stmt : m.getIR().getStmts()) {
                if (stmt instanceof Invoke invoke && !invoke.isDynamic() && invoke.getResult() != null
                        && invoke.getMethodRef().getName().equals("getDeclaredConstructor")
                        && invoke.getMethodRef().getDeclaringClass().getName().equals("java.lang.Class")) {
                    for (Obj obj : result.getPointsToSet(invoke.getResult())) {
                        out.add(obj.getAllocation() instanceof ClassMember member
                                ? member.getDeclaringClass().getName() : obj.getType().getName());
                    }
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
