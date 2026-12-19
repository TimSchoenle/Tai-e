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
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code gson-reflect-guards} on a fake gson with the shapes of gson
 * 2.14.0 at the three guarded sites: the {@code getMethod} of
 * {@code RecordSupportedHelper#getAccessor} (reached from
 * {@code getBoundFields} only under its {@code isRecord} parameter, which
 * {@code create} passes as 1 only when {@code ReflectionHelper.isRecord(raw)}
 * holds), the {@code getDeclaredConstructors} of
 * {@code ConstructorConstructor#newUnsafeAllocator} (only when
 * {@code useJdkUnsafe} is false, which only {@code disableJdkUnsafe} makes
 * it) and the {@code getDeclaredFields} of the {@code EnumTypeAdapter}
 * constructor (called by the factory only on a subclass of {@code Enum} or
 * its superclass). The TypeToken objects of one allocation site carry every
 * class to every site when the option is off. The pins are those of the
 * compiled fixture, injected by the test hook.
 */
class GsonReflectGuardsTest {

    private static final String ON = GsonReflectGuards.OPTION + ":true;";

    @TempDir
    private Path dir;

    private int compiles;

    @AfterEach
    void reset() {
        Probe.clear();
        Probe.appIR = false;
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
        s.put("com/google/gson/GsonBuilder", """
                package com.google.gson;
                public final class GsonBuilder {
                    boolean useJdkUnsafe;
                    public GsonBuilder() { this.useJdkUnsafe = true; }
                    public GsonBuilder disableJdkUnsafe() { this.useJdkUnsafe = false; return this; }
                    public Gson create() { return new Gson(this); }
                }
                """);
        s.put("com/google/gson/Gson", """
                package com.google.gson;
                import com.google.gson.internal.ConstructorConstructor;
                import com.google.gson.reflect.TypeToken;
                public final class Gson {
                    final boolean useJdkUnsafe;
                    private final ConstructorConstructor constructorConstructor;
                    Gson(GsonBuilder builder) {
                        this.useJdkUnsafe = builder.useJdkUnsafe;
                        this.constructorConstructor = new ConstructorConstructor(this.useJdkUnsafe);
                    }
                    public Object make(TypeToken<?> type) { return constructorConstructor.get(type); }
                }
                """);
        s.put("com/google/gson/internal/ConstructorConstructor", """
                package com.google.gson.internal;
                import com.google.gson.reflect.TypeToken;
                public final class ConstructorConstructor {
                    private final boolean useJdkUnsafe;
                    public ConstructorConstructor(boolean useJdkUnsafe) {
                        this.useJdkUnsafe = /*FLAG*/useJdkUnsafe;
                    }
                    public Object get(TypeToken<?> type) { return newUnsafeAllocator(type.getRawType()); }
                    private Object newUnsafeAllocator(Class<?> rawType) {
                        if (useJdkUnsafe) { return rawType; }
                        return rawType.getDeclaredConstructors()[0];
                    }
                }
                """);
        s.put("com/google/gson/internal/reflect/ReflectionHelper", """
                package com.google.gson.internal.reflect;
                import java.lang.reflect.Field;
                import java.lang.reflect.Method;
                public final class ReflectionHelper {
                    private static final RecordHelper RECORD_HELPER = new RecordSupportedHelper();
                    public static boolean isRecord(Class<?> raw) { return RECORD_HELPER.isRecord(raw); }
                    public static Method getAccessor(Class<?> raw, Field field) {
                        return RECORD_HELPER.getAccessor(raw, field);
                    }
                    private abstract static class RecordHelper {
                        abstract boolean isRecord(Class<?> clazz);
                        abstract Method getAccessor(Class<?> raw, Field field);
                    }
                    private static final class RecordSupportedHelper extends RecordHelper {
                        @Override boolean isRecord(Class<?> clazz) { return clazz.isRecord(); }
                        @Override Method getAccessor(Class<?> raw, Field field) {
                            try {
                                return raw.getMethod("id", new Class<?>[0]);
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
                import com.google.gson.internal.reflect.ReflectionHelper;
                import com.google.gson.reflect.TypeToken;
                import java.lang.reflect.Field;
                import java.util.ArrayList;
                import java.util.List;
                public final class ReflectiveTypeAdapterFactory {
                    public Object create(Gson gson, TypeToken<?> type) {
                        Class<?> raw = type.getRawType();
                        if (ReflectionHelper.isRecord(raw)) {
                            return getBoundFields(gson, type, raw, false, true);
                        }
                        return getBoundFields(gson, type, raw, false, false);
                    }
                    private List<Object> getBoundFields(Gson context, TypeToken<?> type, Class<?> raw,
                                                        boolean blockInaccessible, boolean isRecord) {
                        List<Object> out = new ArrayList<>();
                        while (raw != Object.class) {
                            Field[] fields = raw.getDeclaredFields();
                            for (Field field : fields) {
                                /*RECORD*/if (isRecord) {
                                    out.add(ReflectionHelper.getAccessor(raw, field));
                                }
                                out.add(field);
                            }
                            type = TypeToken.get(raw.getSuperclass());
                            raw = type.getRawType();
                        }
                        return out;
                    }
                }
                """);
        s.put("com/google/gson/internal/bind/EnumTypeAdapter", """
                package com.google.gson.internal.bind;
                import com.google.gson.reflect.TypeToken;
                import java.lang.reflect.Field;
                public final class EnumTypeAdapter<T> {
                    public static final Factory FACTORY = new Factory();
                    final Field[] fields;
                    private EnumTypeAdapter(Class<T> classOfT) { this.fields = classOfT.getDeclaredFields(); }
                    public static final class Factory {
                        @SuppressWarnings({"rawtypes", "unchecked"})
                        public Object create(TypeToken<?> type) {
                            Class<?> raw = type.getRawType();
                            /*ENUM*/if (!Enum.class.isAssignableFrom(raw) || raw == Enum.class) { return null; }
                            if (!raw.isEnum()) { raw = raw.getSuperclass(); }
                            return new EnumTypeAdapter(raw);
                        }
                    }
                }
                """);
        s.put("Model", """
                class Plain { int count; public int id() { return 1; } }
                record Rec(int id) { }
                enum Color { RED; int shade; public int id() { return 0; } }
                """);
        s.put("App", """
                import com.google.gson.Gson;
                import com.google.gson.GsonBuilder;
                import com.google.gson.internal.bind.EnumTypeAdapter;
                import com.google.gson.internal.bind.ReflectiveTypeAdapterFactory;
                import com.google.gson.reflect.TypeToken;
                public class App {
                    public static void main(String[] args) {
                        Gson gson = new GsonBuilder().create();
                        ReflectiveTypeAdapterFactory factory = new ReflectiveTypeAdapterFactory();
                        TypeToken<?> plain = TypeToken.get(Plain.class);
                        TypeToken<?> rec = TypeToken.get(Rec.class);
                        TypeToken<?> color = TypeToken.get(Color.class);
                        gson.make(plain);
                        factory.create(gson, plain);
                        factory.create(gson, rec);
                        EnumTypeAdapter.FACTORY.create(color);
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
        return compile(sources, Map.of());
    }

    /**
     * Compiles the fixture, then {@code again} over it (class files that
     * refer to members of an earlier form), and pins the compiled gson
     * classes.
     */
    private Path compile(Map<String, String> sources, Map<String, String> again) throws IOException {
        Path root = dir.resolve("c" + compiles++);
        Path out = root.resolve("out");
        Files.createDirectories(out);
        javac(root.resolve("src"), out, sources);
        if (!again.isEmpty()) {
            javac(root.resolve("src2"), out, again);
        }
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

    private static void javac(Path src, Path out, Map<String, String> sources) throws IOException {
        List<String> args = new ArrayList<>(List.of("-d", out.toString(), "-cp", out.toString()));
        for (Map.Entry<String, String> e : sources.entrySet()) {
            Path file = src.resolve(e.getKey() + ".java");
            Files.createDirectories(file.getParent());
            Files.writeString(file, e.getValue());
            args.add(file.toString());
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                args.toArray(String[]::new)));
    }

    private static void solve(Path out, String options) {
        Probe.clear();
        Main.main("-cp", out.toString(), "-m", "App", "-a",
                "pta=implicit-entries:false;only-app:true;cs:ci;reflection-members:true;" + options
                        + "plugins:[" + Probe.class.getName() + "];");
    }

    @Test
    void guardsCutTheReceiversOfTheThreeSites() throws IOException {
        Path out = compile(sources());
        solve(out, "");
        assertNull(Probe.rule);
        Map<String, Set<String>> off = copy(Probe.FACTS);
        World.reset();
        solve(out, ON);
        assertNotNull(Probe.rule, "the option holds on the fixture");
        assertEquals(Set.of("RECORD", "UNSAFE", "ENUM"), Probe.rule.activeGuards());
        Map<String, Set<String>> on = copy(Probe.FACTS);
        // off: the merged TypeToken carries Plain, Rec and Color to every site
        assertTrue(off.get("accessor").containsAll(Set.of("Plain", "Rec", "Color")), off.toString());
        assertTrue(off.get("unsafe").containsAll(Set.of("Plain", "Rec", "Color")), off.toString());
        assertTrue(off.get("enum").containsAll(Set.of("Plain", "Rec", "Color")), off.toString());
        // on: the record accessor only of records, no unsafe-disabled constructor
        // lookup, the enum constants only of enums
        assertEquals(Set.of("Rec"), on.get("accessor"), on.toString());
        assertEquals(Set.of(), on.get("unsafe"), on.toString());
        // (the guard admits Enum itself: the analysis also gives the
        // superclass of Color, which the factory passes on for a constant body)
        assertTrue(on.get("enum").contains("Color"), on.toString());
        assertTrue(Set.of("Color", "java.lang.Enum").containsAll(on.get("enum")), on.toString());
        // the unguarded getDeclaredFields of getBoundFields keeps every class
        assertEquals(off.get("bound"), on.get("bound"));
        assertTrue(on.get("bound").containsAll(Set.of("Plain", "Rec", "Color")), on.toString());
    }

    @Test
    void optionOffIsTheSameAsWithoutIt() throws IOException {
        Path out = compile(sources());
        solve(out, "");
        Map<String, Set<String>> without = copy(Probe.ALL);
        List<String> edges = Probe.EDGES.stream().sorted().toList();
        World.reset();
        solve(out, GsonReflectGuards.OPTION + ":false;");
        assertNull(Probe.rule);
        assertEquals(without, Probe.ALL);
        assertEquals(edges, Probe.EDGES.stream().sorted().toList());
    }

    /**
     * A class outside gson calls disableJdkUnsafe: only the unsafe guard
     * stands down.
     */
    @Test
    void callerOfDisableJdkUnsafeStandsDownTheUnsafeGuard() throws IOException {
        solve(compile(with("App", "/*EXTRA*/", "new GsonBuilder().disableJdkUnsafe();")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
        assertTrue(Probe.FACTS.get("unsafe").containsAll(Set.of("Plain", "Rec", "Color")),
                Probe.FACTS.toString());
        assertEquals(Set.of("Rec"), Probe.FACTS.get("accessor"));
    }

    @Test
    void stringNamingDisableJdkUnsafeStandsDownTheUnsafeGuard() throws IOException {
        solve(compile(with("App", "/*EXTRA*/", "System.out.println(\"disableJdkUnsafe\");")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * useJdkUnsafe stored from a value that may be false: the unsafe guard
     * stands down.
     */
    @Test
    void otherFlagValueStandsDownTheUnsafeGuard() throws IOException {
        solve(compile(with("com/google/gson/internal/ConstructorConstructor", "/*FLAG*/useJdkUnsafe",
                "useJdkUnsafe && Boolean.getBoolean(\"x\")")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
        assertTrue(Probe.FACTS.get("unsafe").contains("Plain"), Probe.FACTS.toString());
    }

    /**
     * The Gson of the shape of gson 2.13.2: a non-public many-argument
     * constructor stores useJdkUnsafe from its parameter; {@code Gson()}
     * passes 1 and {@code GsonBuilder#create} the builder's flag; the
     * constructor passes its flag parameter on to
     * {@code ConstructorConstructor} (as gson 2.13.2's Gson does).
     *
     * @param access the access of that constructor ("" or "public")
     */
    private static Map<String, String> gson213(String access) {
        Map<String, String> s = sources();
        s.put("com/google/gson/GsonBuilder", s.get("com/google/gson/GsonBuilder")
                .replace("return new Gson(this);", "return new Gson(this, useJdkUnsafe);"));
        s.put("com/google/gson/Gson", """
                package com.google.gson;
                import com.google.gson.internal.ConstructorConstructor;
                import com.google.gson.reflect.TypeToken;
                public final class Gson {
                    final boolean useJdkUnsafe;
                    private final ConstructorConstructor constructorConstructor;
                    public Gson() { this(null, true); }
                    ACCESS Gson(GsonBuilder builder, boolean useJdkUnsafe) {
                        this.useJdkUnsafe = useJdkUnsafe;
                        this.constructorConstructor = new ConstructorConstructor(/*PASS*/useJdkUnsafe);
                    }
                    public Object make(TypeToken<?> type) { return constructorConstructor.get(type); }
                    /*INSIDE*/
                }
                """.replace("ACCESS", access));
        s.put("App", s.get("App").replace("/*EXTRA*/", "new Gson().make(plain);\n/*EXTRA*/"));
        return s;
    }

    private static final String FLAG_CONSTRUCTOR = "(Lcom/google/gson/GsonBuilder;Z)V";

    /**
     * Owner rulings S124-P14 and S124-P16, the shape of gson 2.13.2: the
     * parameter store of the non-public Gson constructor is accepted, and
     * so is its passing that unassigned flag parameter on to
     * {@code ConstructorConstructor}; {@code new Gson()} stays allowed.
     */
    @Test
    void theFlagParameterOfTheNonPublicGsonConstructorHoldsTheUnsafeGuard() throws IOException {
        solve(compile(gson213("")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "UNSAFE", "ENUM"), Probe.rule.activeGuards());
        assertEquals(Set.of(), Probe.FACTS.get("unsafe"), Probe.FACTS.toString());
    }

    /**
     * Owner ruling S124-P14: the Gson constructor passes the flag field
     * (not its parameter) on to {@code ConstructorConstructor}.
     */
    @Test
    void theFlagFieldPassedOnHoldsTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("");
        s.put("com/google/gson/Gson", s.get("com/google/gson/Gson")
                .replace("/*PASS*/useJdkUnsafe", "this.useJdkUnsafe"));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "UNSAFE", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * The Gson constructor assigns its flag parameter before passing it on
     * to {@code ConstructorConstructor}: the unsafe guard stands down.
     */
    @Test
    void anAssignedFlagParameterPassedOnStandsDownTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("");
        s.put("com/google/gson/Gson", s.get("com/google/gson/Gson")
                .replace("this.constructorConstructor =",
                        "useJdkUnsafe = Boolean.getBoolean(\"x\");\n this.constructorConstructor ="));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
        assertTrue(Probe.FACTS.get("unsafe").contains("Plain"), Probe.FACTS.toString());
    }

    /**
     * A gson method that is not a flag constructor passes its own parameter
     * on to {@code ConstructorConstructor}: the unsafe guard stands down.
     */
    @Test
    void aParameterOfAnotherGsonMethodPassedOnStandsDownTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("");
        s.put("com/google/gson/Gson", s.get("com/google/gson/Gson").replace("/*INSIDE*/",
                "static ConstructorConstructor relay(boolean b) { return new ConstructorConstructor(b); }"));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * The Gson constructor stores the flag from two parameters: the unsafe
     * guard stands down.
     */
    @Test
    void twoFlagParametersStandDownTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("");
        s.put("com/google/gson/GsonBuilder", s.get("com/google/gson/GsonBuilder")
                .replace("new Gson(this, useJdkUnsafe)", "new Gson(this, useJdkUnsafe, true)"));
        s.put("com/google/gson/Gson", s.get("com/google/gson/Gson")
                .replace("this(null, true);", "this(null, true, true);")
                .replace("boolean useJdkUnsafe) {", "boolean useJdkUnsafe, boolean other) {")
                .replace("this.useJdkUnsafe = useJdkUnsafe;",
                        "if (builder == null) { this.useJdkUnsafe = useJdkUnsafe; } else { this.useJdkUnsafe = other; }"));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * The Gson constructor passes another parameter (not its flag
     * parameter) to {@code ConstructorConstructor}: the unsafe guard stands
     * down.
     */
    @Test
    void anotherParameterPassedOnStandsDownTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("");
        s.put("com/google/gson/GsonBuilder", s.get("com/google/gson/GsonBuilder")
                .replace("new Gson(this, useJdkUnsafe)", "new Gson(this, useJdkUnsafe, false)"));
        s.put("com/google/gson/Gson", s.get("com/google/gson/Gson")
                .replace("this(null, true);", "this(null, true, false);")
                .replace("boolean useJdkUnsafe) {", "boolean useJdkUnsafe, boolean other) {")
                .replace("new ConstructorConstructor(/*PASS*/useJdkUnsafe)", "new ConstructorConstructor(other)"));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
        assertTrue(Probe.FACTS.get("unsafe").contains("Plain"), Probe.FACTS.toString());
    }

    /**
     * A public Gson constructor storing the flag from its parameter is not
     * covered: the unsafe guard stands down.
     */
    @Test
    void theFlagParameterOfAPublicGsonConstructorStandsDownTheUnsafeGuard() throws IOException {
        solve(compile(gson213("public")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * A class outside gson calls the non-public flag constructor (compiled
     * against a public one, then the constructor made package-private): the
     * unsafe guard stands down.
     */
    @Test
    void anOutsideCallOfTheFlagConstructorStandsDownTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("public");
        s.put("App", s.get("App").replace("/*EXTRA*/", "new Gson(null, false).make(plain);"));
        Map<String, String> again = Maps.newOrderedMap();
        again.put("com/google/gson/Gson", gson213("").get("com/google/gson/Gson"));
        solve(compile(s, again), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
        assertTrue(Probe.FACTS.get("unsafe").contains("Plain"), Probe.FACTS.toString());
    }

    /**
     * As {@link #anOutsideCallOfTheFlagConstructorStandsDownTheUnsafeGuard},
     * with App read from its IR (its class file dropped): the call is then
     * seen only as a method reference (no NameAndType constant of the
     * descriptor), and the unsafe guard still stands down.
     */
    @Test
    void anOutsideCallOfTheFlagConstructorReadFromTheIRStandsDownTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("public");
        s.put("App", s.get("App").replace("/*EXTRA*/", "new Gson(null, false).make(plain);"));
        Map<String, String> again = Maps.newOrderedMap();
        again.put("com/google/gson/Gson", gson213("").get("com/google/gson/Gson"));
        Probe.appIR = true;
        solve(compile(s, again), ON);
        assertNull(World.get().getClassHierarchy().getClass("App").getClassSource(),
                "App is read from its IR");
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
        assertTrue(Probe.FACTS.get("unsafe").contains("Plain"), Probe.FACTS.toString());
    }

    /**
     * A string constant equal to the descriptor of the flag constructor
     * outside gson: the unsafe guard stands down.
     */
    @Test
    void aStringNamingTheFlagConstructorStandsDownTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("");
        s.put("App", s.get("App").replace("/*EXTRA*/",
                "System.out.println(\"" + FLAG_CONSTRUCTOR + "\");"));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * A NameAndType constant outside gson with the descriptor of the flag
     * constructor (here of an App method with its parameter types; a
     * MethodType constant is read the same way): the unsafe guard stands
     * down.
     */
    @Test
    void aTypeConstantOfTheFlagConstructorStandsDownTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("");
        s.put("App", s.get("App").replace("/*EXTRA*/", "same(null, true);")
                .replace("public class App {", "public class App {\n    static void same(GsonBuilder b, boolean z) { }"));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * A method handle constant of the flag constructor inside gson (a
     * constructor reference): the unsafe guard stands down.
     */
    @Test
    void aHandleOfTheFlagConstructorInsideGsonStandsDownTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("");
        s.put("com/google/gson/Gson", s.get("com/google/gson/Gson").replace("/*INSIDE*/",
                "static java.util.function.BiFunction<GsonBuilder, Boolean, Gson> maker() { return Gson::new; }"));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * Owner ruling S124-P14 for the flag constructor of
     * {@code ConstructorConstructor}: a string constant of its class name
     * outside gson (the name {@code Class.forName} takes) stands the unsafe
     * guard down.
     */
    @Test
    void aStringNamingTheConstructorConstructorFlagConstructorStandsDownTheUnsafeGuard() throws IOException {
        Map<String, String> s = gson213("");
        s.put("App", s.get("App").replace("/*EXTRA*/",
                "System.out.println(\"com.google.gson.internal.ConstructorConstructor\");"));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * Owner rulings S124-P14 and S124-P16: a method handle constant of the
     * flag constructor of {@code ConstructorConstructor} inside gson (a
     * constructor reference, whose calls the call check does not see)
     * stands the unsafe guard down.
     */
    @Test
    void aHandleOfTheConstructorConstructorFlagConstructorInsideGsonStandsDownTheUnsafeGuard()
            throws IOException {
        Map<String, String> s = gson213("");
        s.put("com/google/gson/Gson", s.get("com/google/gson/Gson").replace("/*INSIDE*/",
                "static java.util.function.Function<Boolean, ConstructorConstructor> maker() {"
                        + " return ConstructorConstructor::new; }"));
        solve(compile(s), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * Owner ruling S124-P13: a release of gson that is not accepted for this
     * option (no line {@code #! accepted gson-reflect-guards <premise>})
     * stands every guard down, though its pins match.
     */
    @Test
    void aReleaseNotAcceptedForTheOptionStandsItDown() throws IOException {
        Path out = compile(sources());
        Map<String, String> pins = GsonPins.releases(LibraryData.NONE).get(0).pins();
        List<String> others = GsonPins.OPTIONS.stream().filter(o -> !o.equals(GsonReflectGuards.OPTION)).toList();
        GsonPins.setTestReleases(List.of(new PinnedRelease("gson-x.jar", pins, GsonPins.acceptingAll(others))));
        solve(out, ON);
        assertNull(Probe.rule);
        assertTrue(Probe.FACTS.get("unsafe").contains("Plain"), Probe.FACTS.toString());
    }

    /**
     * The enum factory without its Enum test: the enum guard stands down.
     */
    @Test
    void enumFactoryWithoutGuardStandsDownTheEnumGuard() throws IOException {
        solve(compile(with("com/google/gson/internal/bind/EnumTypeAdapter", "/*ENUM*/",
                "if (raw == null) { return null; } if (false)")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "UNSAFE"), Probe.rule.activeGuards());
        assertTrue(Probe.FACTS.get("enum").containsAll(Set.of("Plain", "Rec", "Color")),
                Probe.FACTS.toString());
    }

    /**
     * The builder stores the constant false: the unsafe guard stands down.
     */
    @Test
    void falseFlagConstantStandsDownTheUnsafeGuard() throws IOException {
        solve(compile(with("com/google/gson/GsonBuilder", "public GsonBuilder() { this.useJdkUnsafe = true; }",
                "public GsonBuilder() { this.useJdkUnsafe = false; }")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "ENUM"), Probe.rule.activeGuards());
    }

    /**
     * The factory tests Enum.class.isAssignableFrom(raw) but constructs the
     * adapter whatever the result: the enum guard stands down.
     */
    @Test
    void enumTestThatDoesNotGuardStandsDownTheEnumGuard() throws IOException {
        solve(compile(with("com/google/gson/internal/bind/EnumTypeAdapter",
                "/*ENUM*/if (!Enum.class.isAssignableFrom(raw) || raw == Enum.class) { return null; }\n"
                        + "            if (!raw.isEnum()) { raw = raw.getSuperclass(); }",
                "if (!Enum.class.isAssignableFrom(raw)) { System.out.println(raw); }")),
                ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("RECORD", "UNSAFE"), Probe.rule.activeGuards());
    }

    /**
     * getBoundFields calls getAccessor without the isRecord test: the record
     * guard stands down.
     */
    @Test
    void accessorWithoutRecordTestStandsDownTheRecordGuard() throws IOException {
        solve(compile(with("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory",
                "/*RECORD*/if (isRecord)", "if (fields.length > 0)")), ON);
        assertNotNull(Probe.rule);
        assertEquals(Set.of("UNSAFE", "ENUM"), Probe.rule.activeGuards());
        assertTrue(Probe.FACTS.get("accessor").containsAll(Set.of("Plain", "Rec")),
                Probe.FACTS.toString());
    }

    @Test
    void pinMismatchStandsDownEveryGuard() throws IOException {
        Path out = compile(sources());
        Map<String, String> pins = copy(GsonPins.releases(LibraryData.NONE).get(0).pins());
        pins.replaceAll((k, v) -> k.endsWith("EnumTypeAdapter") ? "0".repeat(64) : v);
        GsonPins.setTestPins(pins);
        solve(out, ON);
        assertNull(Probe.rule);
        assertTrue(Probe.FACTS.get("enum").contains("Plain"), Probe.FACTS.toString());
    }

    /**
     * Records the rule at the start and, at the end, the classes of the
     * member objects at the guarded sites and at getBoundFields'
     * getDeclaredFields, every variable's objects and the call edges.
     */
    public static class Probe implements Plugin {

        static GsonReflectGuards rule;

        /**
         * Whether the IR of App is built before the solver is set up (kept
         * across {@link #clear}, reset after each test).
         */
        static boolean appIR;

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
            if (appIR) {
                // the frontend drops the class file of App: the guards then
                // read App's constants from its IR (ConstantScan's fallback)
                World.get().getClassHierarchy().getClass("App").getDeclaredMethods()
                        .forEach(JMethod::getIR);
            }
        }

        @Override
        public void onStart() {
            rule = solver.getGsonReflectGuards();
        }

        @Override
        public void onFinish() {
            PointerAnalysisResult result = solver.getResult();
            FACTS.put("accessor", members(result, method(
                    "com.google.gson.internal.reflect.ReflectionHelper$RecordSupportedHelper",
                    "getAccessor"), "getMethod", false));
            FACTS.put("unsafe", members(result, method(
                    "com.google.gson.internal.ConstructorConstructor", "newUnsafeAllocator"),
                    "getDeclaredConstructors", true));
            FACTS.put("enum", members(result, method(
                    "com.google.gson.internal.bind.EnumTypeAdapter", "<init>"),
                    "getDeclaredFields", true));
            FACTS.put("bound", members(result, method(
                    "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory", "getBoundFields"),
                    "getDeclaredFields", true));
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
         * @return the declaring classes of the member objects the calls of
         * {@code Class#<callee>} in the method give (array elements when
         * {@code array})
         */
        private static Set<String> members(PointerAnalysisResult result, JMethod m, String callee,
                                           boolean array) {
            Set<String> out = Sets.newOrderedSet();
            for (Stmt stmt : m.getIR().getStmts()) {
                if (stmt instanceof Invoke invoke && invoke.getResult() != null
                        && invoke.getMethodRef().getName().equals(callee)
                        && invoke.getMethodRef().getDeclaringClass().getName().equals("java.lang.Class")) {
                    for (Obj obj : result.getPointsToSet(invoke.getResult())) {
                        if (array) {
                            result.getPointsToSet(obj).forEach(e -> out.add(owner(e)));
                        } else {
                            out.add(owner(obj));
                        }
                    }
                }
            }
            return out;
        }

        private static String owner(Obj obj) {
            return obj.getAllocation() instanceof ClassMember member
                    ? member.getDeclaringClass().getName() : obj.getType().getName();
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
