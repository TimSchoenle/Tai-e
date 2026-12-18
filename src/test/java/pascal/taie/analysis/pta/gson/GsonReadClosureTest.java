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
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;

import javax.tools.ToolProvider;
import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.function.Predicate;
import java.util.jar.JarEntry;
import java.util.jar.JarOutputStream;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code gson-read-closure} on a fake gson with the site shapes of
 * gson 2.14.0 (design gs2 section 6, tests T1-T6 and T8; the pins are those
 * of the compiled fixture, injected by the test hook).
 */
class GsonReadClosureTest {

    private static final String ON = "gson-read-closure:true;";

    private static final String UNION = "pfg-transfer-union:true;";

    @TempDir
    private Path dir;

    private int compiles;

    @AfterEach
    void reset() {
        Probe.clear();
        GsonPins.setTestPins(null);
        World.reset();
    }

    static Map<String, String> sources() {
        Map<String, String> s = new TreeMap<>();
        s.put("com/google/gson/reflect/TypeToken", """
                package com.google.gson.reflect;
                import java.lang.reflect.Type;
                public class TypeToken<T> {
                    private final Type type;
                    protected TypeToken() { this.type = Object.class; }
                    private TypeToken(Type type) { this.type = type; }
                    public final Type getType() { return type; }
                    public static TypeToken<?> get(Type type) { return new TypeToken<Object>(type); }
                    public static <T> TypeToken<T> get(Class<T> type) { return new TypeToken<T>(type); }
                    public static TypeToken<?> getParameterized(Type rawType, Type... typeArguments) {
                        return new TypeToken<Object>(rawType);
                    }
                    public static TypeToken<?> getArray(Type componentType) {
                        return new TypeToken<Object>(componentType);
                    }
                }
                """);
        s.put("com/google/gson/internal/ObjectConstructor", """
                package com.google.gson.internal;
                public interface ObjectConstructor<T> { T construct(); }
                """);
        s.put("com/google/gson/internal/UnsafeAllocator", """
                package com.google.gson.internal;
                public abstract class UnsafeAllocator {
                    public abstract <T> T newInstance(Class<T> c) throws Exception;
                    public static final UnsafeAllocator INSTANCE = new UnsafeAllocator() {
                        @Override public <T> T newInstance(Class<T> c) { return null; }
                    };
                }
                """);
        s.put("com/google/gson/internal/ConstructorConstructor", """
                package com.google.gson.internal;
                import com.google.gson.reflect.TypeToken;
                import java.lang.reflect.Constructor;
                public final class ConstructorConstructor {
                    public <T> ObjectConstructor<T> get(TypeToken<T> typeToken, boolean allowUnsafe) {
                        Class<?> raw = (Class<?>) typeToken.getType();
                        if (allowUnsafe) { return newUnsafeAllocator(raw); }
                        return newDefaultConstructor(raw);
                    }
                    private static <T> ObjectConstructor<T> newDefaultConstructor(Class<?> raw) {
                        Constructor<?> found;
                        try { found = raw.getDeclaredConstructor(); }
                        catch (NoSuchMethodException e) { return null; }
                        Constructor<?> c = found;
                        return new ObjectConstructor<T>() {
                            @SuppressWarnings("unchecked")
                            public T construct() { return (T) lambda$newDefaultConstructor$2(c); }
                        };
                    }
                    private static <T> ObjectConstructor<T> newUnsafeAllocator(Class<?> raw) {
                        return new ObjectConstructor<T>() {
                            @SuppressWarnings("unchecked")
                            public T construct() { return (T) lambda$newUnsafeAllocator$4(raw); }
                        };
                    }
                    private static Object lambda$newDefaultConstructor$2(Constructor<?> constructor) {
                        try { return constructor.newInstance(); }
                        catch (Exception e) { throw new RuntimeException(e); }
                    }
                    private static Object lambda$newUnsafeAllocator$4(Class<?> c) {
                        try { return UnsafeAllocator.INSTANCE.newInstance(c); }
                        catch (Exception e) { throw new RuntimeException(e); }
                    }
                }
                """);
        s.put("com/google/gson/internal/Excluder", """
                package com.google.gson.internal;
                import java.lang.reflect.Modifier;
                public final class Excluder {
                    private double version = -1.0;
                    private int modifiers = Modifier.TRANSIENT | Modifier.STATIC;
                    int modifiers() { return modifiers; }
                }
                """);
        s.put("com/google/gson/TypeAdapter", """
                package com.google.gson;
                public abstract class TypeAdapter<T> { public abstract T read(Object in); }
                """);
        s.put("com/google/gson/TypeAdapterFactory", """
                package com.google.gson;
                import com.google.gson.reflect.TypeToken;
                public interface TypeAdapterFactory {
                    <T> TypeAdapter<T> create(Gson gson, TypeToken<T> type);
                }
                """);
        s.put("com/google/gson/GsonBuilder", """
                package com.google.gson;
                public final class GsonBuilder {
                    public GsonBuilder excludeFieldsWithModifiers(int... modifiers) { return this; }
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
        s.put("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory", """
                package com.google.gson.internal.bind;
                import com.google.gson.Gson;
                import com.google.gson.TypeAdapter;
                import com.google.gson.TypeAdapterFactory;
                import com.google.gson.internal.ConstructorConstructor;
                import com.google.gson.reflect.TypeToken;
                import java.lang.reflect.Constructor;
                public final class ReflectiveTypeAdapterFactory implements TypeAdapterFactory {
                    private final ConstructorConstructor cc = new ConstructorConstructor();
                    public <T> TypeAdapter<T> create(Gson gson, TypeToken<T> type) {
                        cc.get(type, true).construct();
                        return null;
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
        s.put("com/google/gson/internal/bind/ArrayTypeAdapter", """
                package com.google.gson.internal.bind;
                import java.lang.reflect.Array;
                public final class ArrayTypeAdapter<E> extends com.google.gson.TypeAdapter<Object> {
                    private final Class<E> componentType;
                    public ArrayTypeAdapter(Class<E> componentType) { this.componentType = componentType; }
                    @Override public Object read(Object in) {
                        if (in == null) { return Array.newInstance(componentType, 0); }
                        return Array.newInstance(componentType, 1);
                    }
                }
                """);
        s.put("com/google/gson/Gson", """
                package com.google.gson;
                import com.google.gson.internal.ConstructorConstructor;
                import com.google.gson.internal.Excluder;
                import com.google.gson.internal.bind.ArrayTypeAdapter;
                import com.google.gson.internal.bind.ReflectiveTypeAdapterFactory;
                import com.google.gson.reflect.TypeToken;
                import java.lang.reflect.Type;
                public final class Gson {
                    private final ConstructorConstructor cc = new ConstructorConstructor();
                    private final Excluder excluder = new Excluder();
                    private final TypeAdapterFactory factory = new ReflectiveTypeAdapterFactory();
                    @SuppressWarnings("unchecked")
                    public <T> T fromJson(String json, Class<T> classOfT) {
                        return (T) cc.get(TypeToken.get(classOfT), true).construct();
                    }
                    public Object fromJson(String json, Type typeOfT) {
                        return cc.get(TypeToken.get(typeOfT), true).construct();
                    }
                    public Object fromJson(String json, TypeToken<?> token) {
                        return cc.get(token, true).construct();
                    }
                    public Object fromObject(Object holder) {
                        return cc.get(TypeToken.get((Class<?>) holder), true).construct();
                    }
                    public <T> TypeAdapter<T> getAdapter(TypeToken<T> type) { return factory.create(this, type); }
                    public <T> TypeAdapter<T> getAdapter(Class<T> type) { return getAdapter(TypeToken.get(type)); }
                    public <T> TypeAdapter<T> getDelegateAdapter(TypeAdapterFactory skip, TypeToken<T> type) {
                        return factory.create(this, type);
                    }
                    public Object readArray(Class<?> component) {
                        return new ArrayTypeAdapter<>(component).read(null);
                    }
                    public Object readArrayObject(Object component) {
                        return new ArrayTypeAdapter<>((Class<?>) component).read(null);
                    }
                    public Object readRecord(Class<?> c) throws Exception {
                        return new ReflectiveTypeAdapterFactory.RecordAdapter(c).finalize(new Object[0]);
                    }
                    public Object readRecordObject(Object c) throws Exception { return readRecord((Class<?>) c); }
                    public String toJson(Object src) { return String.valueOf(src); }
                }
                """);
        s.put("Model", """
                import com.google.gson.annotations.JsonAdapter;
                import java.util.List;
                import java.util.Map;
                class Base { BaseField bf; static StaticField sf; transient TransientField tf; }
                class GenSuper<T> extends Base { T value; }
                class Kept extends GenSuper<SuperArg> implements Comparable<IfaceArg> {
                    List<ElemT> list; Map<KeyT, ValT> map; Wild<? extends UpperT> up; Wild<? super LowerT> low;
                    Multi[][] grid; List<ArrArg[]> arrs; Shape shape; Outer.Inner inner;
                    public int compareTo(IfaceArg o) { return 0; }
                }
                class BaseField { } class StaticField { } class TransientField { } class SuperArg { }
                class IfaceArg { } class ElemT { } class KeyT { } class ValT { } class Wild<W> { }
                class UpperT { } class LowerT { } class Multi { } class ArrArg { }
                interface Shape { } class ShapeImpl implements Shape { }
                class Outer { int n; class Inner { int get() { return n; } } }
                class Generic { } class NameAndId { } class Chain { } class Holder { ArrElem[] items; }
                class ArrElem { } class Rec { } class Dropped { } class AdapterVal { } class FieldAdapterVal { }
                @JsonAdapter(AdapterVal.class) class Annotated { @JsonAdapter(FieldAdapterVal.class) Object x; }
                """);
        s.put("App", """
                import com.google.gson.Gson;
                import com.google.gson.reflect.TypeToken;
                import java.lang.reflect.Array;
                import java.lang.reflect.Type;
                import java.util.List;
                import java.util.Map;
                public class App {
                    static final Gson GSON = new Gson();
                    static final Type LIST_TYPE = TypeToken.getParameterized(List.class, NameAndId.class).getType();
                    /*FIELDS*/
                    public static void main(String[] args) throws Exception {
                        GSON.fromJson("", Kept.class);
                        GSON.fromJson("", new TypeToken<Map<String, Generic>>() { }.getType());
                        GSON.fromJson("", LIST_TYPE);
                        viaParam(Chain.class);
                        GSON.fromJson("", Holder.class);
                        GSON.readArray(ArrElem.class);
                        GSON.readRecord(Rec.class);
                        GSON.fromObject(Dropped.class);
                        GSON.fromObject(Missing.class);
                        GSON.readArrayObject(Dropped.class);
                        GSON.readArrayObject(Missing.class);
                        GSON.readRecordObject(Dropped.class);
                        GSON.toJson(new Annotated());
                        own();
                        /*EXTRA*/
                    }
                    private static void viaParam(Class<?> c) { GSON.fromJson("", c); }
                    static Object own() throws Exception {
                        Object made = Dropped.class.getDeclaredConstructor().newInstance();
                        Object array = Array.newInstance(Dropped.class, 3);
                        return made == null ? array : made;
                    }
                    static Object[] touch() {
                        // the closed-world frontend loads only classes the constant pool
                        // names; Generic to ArrArg are otherwise named only in signatures
                        return new Object[] {AdapterVal.class, FieldAdapterVal.class, new ShapeImpl(),
                                Generic.class, SuperArg.class, ElemT.class, KeyT.class, ValT.class,
                                UpperT.class, LowerT.class, ArrArg.class};
                    }
                }
                """);
        return s;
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
        Map<String, String> pins = new TreeMap<>();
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
     * Solves with the class path entry as the only one; with the option on
     * and no {@code gson-entry-jars} given, the entry (which holds App, the
     * only class that calls gson) is the entry jar.
     */
    private static void solve(Path out, String options) {
        String entry = options.contains(ON) && !options.contains("gson-entry-jars")
                ? "gson-entry-jars:" + out + ";" : "";
        solve(out.toString(), options + entry);
    }

    private static void solve(String classPath, String options) {
        Probe.clear();
        Main.main("-cp", classPath, "-m", "App", "-a",
                "pta=implicit-entries:false;only-app:true;cs:ci;" + options
                        + "plugins:[" + Probe.class.getName() + "];");
    }

    /**
     * Writes the class files under the root that the filter accepts (by
     * path relative to the root) into a new jar.
     */
    private static Path jar(Path root, Path jar, Predicate<String> include) throws IOException {
        try (JarOutputStream out = new JarOutputStream(Files.newOutputStream(jar));
             Stream<Path> files = Files.walk(root)) {
            for (Path f : files.filter(p -> p.toString().endsWith(".class")).sorted().toList()) {
                String name = root.relativize(f).toString().replace('\\', '/');
                if (include.test(name)) {
                    out.putNextEntry(new JarEntry(name));
                    out.write(Files.readAllBytes(f));
                    out.closeEntry();
                }
            }
        }
        return jar;
    }

    private static Map<String, String> with(String marker, String code) {
        Map<String, String> s = sources();
        s.put("App", s.get("App").replace(marker, code));
        return s;
    }

    private static Set<String> keepNames() {
        GsonReadClosure closure = Probe.closure;
        assertNotNull(closure);
        assertTrue(closure.isActive(), String.valueOf(closure.standDownMessage()));
        return closure.keepSet().stream().map(Type::getName).collect(Collectors.toSet());
    }

    @Test
    void seedsAndClosure() throws IOException {
        solve(compile(sources()), UNION + ON);
        Set<String> keep = keepNames();
        // T1 seeds: class literal, anonymous TypeToken signature, getParameterized
        // into a static final field, parameter chain, getArray-free arrays
        // T2 closure: superclass, generic superclass and interface arguments,
        // fields (descriptor and signature, Map K/V, wildcards, arrays at
        // every dimension), interface without subtypes, @JsonAdapter values
        for (String kept : List.of("Kept", "GenSuper", "SuperArg", "Base", "BaseField",
                "java.lang.Comparable", "IfaceArg", "java.util.List", "ElemT", "java.util.Map",
                "KeyT", "ValT", "Wild", "UpperT", "LowerT", "Multi[][]", "Multi[]", "Multi",
                "ArrArg[]", "ArrArg", "Shape", "Outer$Inner", "Generic", "java.lang.String",
                "NameAndId", "Chain", "Holder", "ArrElem[]", "ArrElem", "Rec", "AdapterVal",
                "FieldAdapterVal", "java.lang.Object")) {
            assertTrue(keep.contains(kept), kept + " kept");
        }
        // static, transient, synthetic (Inner.this$0) fields; subtypes; never seeded
        for (String left : List.of("StaticField", "TransientField", "ShapeImpl", "Outer",
                "Dropped", "Missing", "Annotated", "App$1", "App")) {
            assertFalse(keep.contains(left), left + " left out");
        }
    }

    @Test
    void sinksDropOnlyClassesOutsideTheKeepSet() throws IOException {
        Path out = compile(sources());
        solve(out, UNION);
        assertNull(Probe.closure);
        Map<String, Set<String>> off = new TreeMap<>(Probe.SITES);
        World.reset();
        solve(out, UNION + ON);
        assertTrue(Probe.closure != null && Probe.closure.isActive());
        Map<String, Set<String>> on = new TreeMap<>(Probe.SITES);
        // T3 S1 (Class objects into UnsafeAllocator#newInstance): the phantom
        // Missing passes
        assertTrue(off.get("S1").containsAll(Set.of("Dropped", "Kept", "Chain", "Missing")),
                off.toString());
        assertEquals(minus(off.get("S1"), "Dropped"), on.get("S1"));
        // T4 S2 (default constructor) and S3 (record finalize)
        assertTrue(off.get("S2").containsAll(Set.of("Dropped", "Kept", "Chain")), off.toString());
        assertEquals(minus(off.get("S2"), "Dropped"), on.get("S2"));
        assertEquals(Set.of("Rec", "Dropped"), off.get("S3"));
        assertEquals(Set.of("Rec"), on.get("S3"));
        // T5 S4 (Array#newInstance): kept array type, phantom component passes
        assertEquals(Set.of("ArrElem[]", "Dropped[]", "Missing[]"), off.get("S4"));
        assertEquals(Set.of("ArrElem[]", "Missing[]"), on.get("S4"));
        // an unrelated site of the same calls is unaffected
        assertEquals(Set.of("Dropped"), on.get("own-constructor"));
        assertEquals(Set.of("Dropped[]"), on.get("own-array"));
        assertEquals(off.get("own-constructor"), on.get("own-constructor"));
        assertEquals(off.get("own-array"), on.get("own-array"));
    }

    /**
     * A plain (non-generic) subclass of a plain class has no Signature
     * attribute: its superclass enters by the class file's super_class.
     */
    @Test
    void plainSuperclassIsKept() throws IOException {
        Map<String, String> s = with("/*EXTRA*/", "GSON.fromJson(\"\", PlainSub.class);");
        s.put("Model", s.get("Model")
                + "class PlainSub extends PlainBase { } class PlainBase { PlainField pf; } class PlainField { }\n");
        solve(compile(s), UNION + ON);
        assertTrue(keepNames().containsAll(Set.of("PlainSub", "PlainBase", "PlainField")),
                keepNames().toString());
    }

    /**
     * S4 keeps an array only when the array type is in the keep set: Rec is
     * kept (a record seed) but Rec[] is not.
     */
    @Test
    void arraySinkChecksTheArrayType() throws IOException {
        Path out = compile(with("/*EXTRA*/", "GSON.readArrayObject(Rec.class);"));
        solve(out, UNION);
        assertTrue(Probe.SITES.get("S4").contains("Rec[]"), Probe.SITES.toString());
        World.reset();
        solve(out, UNION + ON);
        assertTrue(keepNames().contains("Rec"));
        assertFalse(keepNames().contains("Rec[]"));
        assertFalse(Probe.SITES.get("S4").contains("Rec[]"), Probe.SITES.toString());
    }

    /**
     * S4 keeps an array of arrays whose type is in the keep set: Multi[][]
     * is kept (field Kept.grid), and the adapter of Multi[] makes it with
     * the component Multi[] (s120 fx51).
     */
    @Test
    void arraySinkKeepsAnArrayOfArrays() throws IOException {
        Path out = compile(with("/*EXTRA*/", "GSON.readArrayObject(Multi[].class);"));
        solve(out, UNION);
        assertTrue(Probe.SITES.get("S4").contains("Multi[][]"), Probe.SITES.toString());
        World.reset();
        solve(out, UNION + ON);
        assertTrue(keepNames().contains("Multi[][]"));
        assertTrue(Probe.SITES.get("S4").contains("Multi[][]"), Probe.SITES.toString());
    }

    private static Set<String> minus(Set<String> set, String element) {
        Set<String> result = new TreeSet<>(set);
        result.remove(element);
        return result;
    }

    @Test
    void bindingMethodsFollowRulingR4() throws IOException {
        solve(compile(sources()), UNION + ON);
        List<JClass> gson = World.get().getClassHierarchy().allClasses()
                .filter(GsonModel::isGson).toList();
        GsonModel model = assertDoesNotStandDown(gson);
        Set<String> sinkReaching = model.sinkReaching.stream()
                .map(JMethod::toString).collect(Collectors.toSet());
        Set<String> binding = model.binding.stream()
                .map(JMethod::toString).collect(Collectors.toSet());
        for (String m : List.of(
                "<com.google.gson.Gson: com.google.gson.TypeAdapter getAdapter(com.google.gson.reflect.TypeToken)>",
                "<com.google.gson.Gson: com.google.gson.TypeAdapter getAdapter(java.lang.Class)>",
                "<com.google.gson.Gson: com.google.gson.TypeAdapter getDelegateAdapter(com.google.gson.TypeAdapterFactory,com.google.gson.reflect.TypeToken)>",
                "<com.google.gson.Gson: java.lang.Object fromObject(java.lang.Object)>",
                "<com.google.gson.TypeAdapter: java.lang.Object read(java.lang.Object)>")) {
            assertTrue(sinkReaching.contains(m), m);
            assertTrue(binding.contains(m), m);
        }
        String typeOnly = "<com.google.gson.reflect.TypeToken: com.google.gson.reflect.TypeToken getArray(java.lang.reflect.Type)>";
        assertTrue(binding.contains(typeOnly));
        assertFalse(sinkReaching.contains(typeOnly));
        assertFalse(binding.contains("<com.google.gson.Gson: java.lang.String toJson(java.lang.Object)>"));
        assertEquals(136, model.excludedModifiers);
    }

    private static GsonModel assertDoesNotStandDown(List<JClass> gson) {
        try {
            return new GsonModel(World.get().getClassHierarchy(), World.get().getTypeSystem(), gson);
        } catch (StandDown e) {
            throw new AssertionError(e.getMessage(), e);
        }
    }

    private void assertStandsDown(Map<String, String> sources, String code) throws IOException {
        solve(compile(sources), UNION + ON);
        GsonReadClosure closure = Probe.closure;
        assertNotNull(closure);
        assertFalse(closure.isActive());
        assertEquals(code, closure.standDownCode(), closure.standDownMessage());
        assertNull(closure.unsafeSite());
        // stood down = off: the sinks make every class
        assertTrue(Probe.SITES.get("S3").contains("Dropped"));
        assertTrue(Probe.SITES.get("S4").contains("Dropped[]"));
    }

    @Test
    void standDownOnPins() throws IOException {
        Path out = compile(sources());
        Map<String, String> pins = new TreeMap<>(GsonPins.releases(LibraryData.NONE).get(0).pins());
        pins.put("com/google/gson/Gson", "0".repeat(64));
        GsonPins.setTestPins(pins);
        solve(out, UNION + ON);
        assertEquals("SD1", Probe.closure.standDownCode());
        World.reset();
        pins.remove("com/google/gson/Gson");
        solve(out, UNION + ON);
        assertEquals("SD1", Probe.closure.standDownCode());
    }

    /**
     * A program of the second pinned release holds; one whose classes match
     * no single release does not, though each class is pinned in one.
     */
    @Test
    void holdsForOneReleaseAndNotForAMixture() throws IOException {
        Path out = compile(sources());
        Map<String, String> compiled = GsonPins.releases(LibraryData.NONE).get(0).pins();
        PinnedRelease otherGson = with(compiled, "com/google/gson/Gson");
        GsonPins.setTestReleases(List.of(otherGson,
                new PinnedRelease("compiled", compiled, GsonPins.acceptingAll(GsonPins.OPTIONS))));
        solve(out, UNION + ON);
        assertTrue(Probe.closure.isActive(), () -> Probe.closure.standDownMessage());
        assertTrue(keepNames().contains("Kept"));
        World.reset();
        GsonPins.setTestReleases(List.of(otherGson, with(compiled, "com/google/gson/internal/UnsafeAllocator")));
        solve(out, UNION + ON);
        assertEquals("SD1", Probe.closure.standDownCode());
    }

    /**
     * Owner ruling S124-P13: the matched release holds the option only with
     * its line {@code #! accepted gson-read-closure <premise>}; an
     * acceptance for another option does not count.
     */
    @Test
    void aReleaseNotAcceptedForTheOptionStandsItDown() throws IOException {
        Path out = compile(sources());
        Map<String, String> compiled = GsonPins.releases(LibraryData.NONE).get(0).pins();
        GsonPins.setTestReleases(List.of(new PinnedRelease("gson-x.jar", compiled,
                GsonPins.acceptingAll(List.of(GsonReflectGuards.OPTION)))));
        solve(out, UNION + ON);
        assertEquals("SD-ACCEPT", Probe.closure.standDownCode(), () -> Probe.closure.standDownMessage());
        assertEquals("SD-ACCEPT: gson-x.jar is not accepted for gson-read-closure (no line"
                + " \"#! accepted gson-read-closure <premise>\")", Probe.closure.standDownMessage());
        World.reset();
        GsonPins.setTestReleases(List.of(new PinnedRelease("gson-x.jar", compiled,
                GsonPins.acceptingAll(List.of(GsonReadClosure.OPTION)))));
        solve(out, UNION + ON);
        assertTrue(Probe.closure.isActive(), () -> Probe.closure.standDownMessage());
    }

    /**
     * The two lambda bodies are found by their sink call, not by javac's
     * number: renumbered ({@code $9}, {@code $7}) the same class files hold;
     * a second lambda body of a family with the sink call, of any arity,
     * stands down.
     */
    @Test
    void theLambdaBodiesAreFoundByTheirSinkCall() throws IOException {
        Map<String, String> s = sources();
        String name = "com/google/gson/internal/ConstructorConstructor";
        s.put(name, s.get(name).replace("lambda$newUnsafeAllocator$4", "lambda$newUnsafeAllocator$9")
                .replace("lambda$newDefaultConstructor$2", "lambda$newDefaultConstructor$7")
                // another lambda body of the family without the sink, and a
                // method with the sink whose name is not javac's form
                .replace("    private static Object lambda$newUnsafeAllocator$9(", """
                        private static Object lambda$newUnsafeAllocator$2(Class<?> c) { return null; }
                        private static Object lambda$newUnsafeAllocator$x(Class<?> c) {
                            try { return UnsafeAllocator.INSTANCE.newInstance(c); }
                            catch (Exception e) { throw new RuntimeException(e); }
                        }
                        private static Object lambda$newUnsafeAllocator$9(""".stripIndent()));
        solve(compile(s), UNION + ON);
        assertTrue(Probe.closure.isActive(), () -> Probe.closure.standDownMessage());
        assertNotNull(Probe.closure.unsafeSite());
        World.reset();
        Map<String, String> two = sources();
        two.put(name, two.get(name).replace("    private static Object lambda$newUnsafeAllocator$4(",
                """
                        private static Object lambda$newUnsafeAllocator$1(Class<?> c, Object captured) {
                            try { return UnsafeAllocator.INSTANCE.newInstance(c); }
                            catch (Exception e) { throw new RuntimeException(e); }
                        }
                        private static Object lambda$newUnsafeAllocator$4(""".stripIndent()));
        solve(compile(two), UNION + ON);
        assertEquals("SD1", Probe.closure.standDownCode());
        assertTrue(Probe.closure.standDownMessage().contains(
                "lambda$newUnsafeAllocator$<n>: 2 lambda bodies call"), Probe.closure.standDownMessage());
        World.reset();
        // the one body with the sink takes two parameters: not the shape
        Map<String, String> arity = sources();
        arity.put(name, arity.get(name)
                .replace("lambda$newUnsafeAllocator$4(raw)", "lambda$newUnsafeAllocator$4(raw, null)")
                .replace("lambda$newUnsafeAllocator$4(Class<?> c)",
                        "lambda$newUnsafeAllocator$4(Class<?> c, Object captured)"));
        solve(compile(arity), UNION + ON);
        assertEquals("SD1", Probe.closure.standDownCode());
        assertTrue(Probe.closure.standDownMessage().contains("has not one parameter"),
                Probe.closure.standDownMessage());
    }

    /**
     * Another body of the lambda under the same name, still with its one
     * call of the allocator, differs from the pin of its class.
     */
    @Test
    void anotherBodyOfTheUnsafeLambdaStandsDown() throws IOException {
        compile(sources());
        Map<String, String> pinned = GsonPins.releases(LibraryData.NONE).get(0).pins();
        Map<String, String> s = sources();
        String name = "com/google/gson/internal/ConstructorConstructor";
        String call = "UnsafeAllocator.INSTANCE.newInstance(";
        assertTrue(s.get(name).contains(call), s.get(name));
        s.put(name, s.get(name).replace(call, "UnsafeAllocator.INSTANCE.newInstance((Class) (Object) "));
        Path changed = compile(s);
        Map<String, String> bytes = GsonPins.releases(LibraryData.NONE).get(0).pins();
        assertNotEquals(pinned.get(name), bytes.get(name), "the body is another one");
        GsonPins.setTestPins(pinned);
        solve(changed, UNION + ON);
        assertEquals("SD1", Probe.closure.standDownCode());
        assertTrue(Probe.closure.standDownMessage().contains("ConstructorConstructor differs from"),
                Probe.closure.standDownMessage());
    }

    private static PinnedRelease with(Map<String, String> compiled, String name) {
        Map<String, String> pins = new TreeMap<>(compiled);
        assertNotNull(pins.put(name, "0".repeat(64)), name);
        return new PinnedRelease("other " + name, pins,
                GsonPins.acceptingAll(GsonPins.OPTIONS));
    }

    /**
     * With option {@code reflection-client-jars} on as well, its shape check
     * builds the IR of the allowed gson sites (ConstructorConstructor and
     * RecordAdapter) while the plugins are set up, before the solve starts;
     * building the IR releases the class file. SD1 reads the gson class files
     * before that, so the gson option still acts (lane gx1, trial24). The
     * client jar given is not in the world, so the mixer premise itself
     * stands down (SD5) after its shape check.
     */
    @Test
    void pinsHoldWhenMixerPremiseBuildsGsonIRFirst() throws IOException {
        Path out = compile(sources());
        solve(out, UNION + ON + "reflection-client-jars:" + out.resolveSibling("client.jar") + ";");
        assertTrue(keepNames().contains("Kept"));
        assertEquals(Set.of("Rec"), Probe.SITES.get("S3"));
    }

    @Test
    void standDownOnShape() throws IOException {
        Map<String, String> s = sources();
        s.put("com/google/gson/internal/bind/ArrayTypeAdapter",
                s.get("com/google/gson/internal/bind/ArrayTypeAdapter")
                        .replace("return Array.newInstance(componentType, 1);", "return in;"));
        assertStandsDownOnly(s, "SD1");
    }

    /**
     * A stand-down whose fixture no longer has both S4 calls (no S4 check).
     */
    private void assertStandsDownOnly(Map<String, String> sources, String code) throws IOException {
        solve(compile(sources), UNION + ON);
        assertNotNull(Probe.closure);
        assertFalse(Probe.closure.isActive());
        assertEquals(code, Probe.closure.standDownCode(), Probe.closure.standDownMessage());
    }

    /**
     * SD2 by option {@code gson-entry-jars}: App (the only caller of gson)
     * in app.jar, everything else in lib.jar. App's sink-reaching entries
     * act when app.jar is listed (by an unnormalized path, with blanks and
     * a second jar in a '|'-separated list inside the Tai-e option string),
     * and stand down when only lib.jar is.
     */
    @Test
    void standDownOnEntryOutsideTheEntryJars() throws IOException {
        Path out = compile(sources());
        Path root = out.getParent();
        Path app = jar(out, root.resolve("app.jar"), name -> name.startsWith("App"));
        Path lib = jar(out, root.resolve("lib.jar"), name -> !name.startsWith("App"));
        String classPath = lib + File.pathSeparator + app;
        solve(classPath, UNION + ON + "gson-entry-jars:" + root.resolve("x/../app.jar")
                + " | " + root.resolve("other.jar") + ";");
        assertTrue(keepNames().contains("Kept"));
        World.reset();
        solve(classPath, UNION + ON + "gson-entry-jars:" + lib + ";");
        GsonReadClosure closure = Probe.closure;
        assertNotNull(closure);
        assertFalse(closure.isActive());
        assertEquals("SD2", closure.standDownCode(), closure.standDownMessage());
        assertNull(closure.unsafeSite());
        assertTrue(Probe.SITES.get("S3").contains("Dropped"));
    }

    @Test
    void entryJarsAreRequiredAndParsed() throws IOException {
        Path out = compile(sources());
        assertThrows(ConfigException.class,
                () -> solve(out, UNION + ON + "gson-entry-jars:null;"));
        assertThrows(ConfigException.class, () -> GsonReadClosure.parseEntryJars(null));
        assertThrows(ConfigException.class, () -> GsonReadClosure.parseEntryJars(" "));
        Path a = dir.resolve("a.jar");
        Path b = dir.resolve("b.jar");
        assertThrows(ConfigException.class, () -> GsonReadClosure.parseEntryJars(a + "||" + b));
        assertThrows(ConfigException.class, () -> GsonReadClosure.parseEntryJars(a + "| |" + b));
        assertThrows(ConfigException.class, () -> GsonReadClosure.parseEntryJars(a + "|"));
        assertThrows(ConfigException.class, () -> GsonReadClosure.parseEntryJars("|" + a));
        assertEquals(Set.of(a.toAbsolutePath()), GsonReadClosure.parseEntryJars(a.toString()));
        assertEquals(Set.of(a.toAbsolutePath(), b.toAbsolutePath()),
                GsonReadClosure.parseEntryJars(a + " | " + dir.resolve("x/../b.jar")));
    }

    @Test
    void standDownOnMethodHandle() throws IOException {
        assertStandsDown(with("/*EXTRA*/",
                "java.util.function.BiFunction<String, Class<Object>, Object> f = GSON::fromJson;"),
                "SD3");
    }

    @Test
    void standDownOnGsonClassName() throws IOException {
        assertStandsDown(with("/*EXTRA*/", "\"com.google.gson.Gson\".hashCode();"), "SD4");
    }

    @Test
    void standDownOnUncoveredArguments() throws IOException {
        assertStandsDown(with("/*EXTRA*/", "GSON.fromJson(\"\", new Object().getClass());"), "SD5");
        reset();
        assertStandsDown(with("/*FIELDS*/", "static Type mutable = Kept.class;"
                + " static Object use() { return GSON.fromJson(\"\", mutable); }"), "SD5");
        reset();
        assertStandsDown(with("/*FIELDS*/", "static <T> Object tv() {"
                + " return GSON.fromJson(\"\", new TypeToken<List<T>>() { }.getType()); }"), "SD5");
    }

    /**
     * Owner premise S118-P8: a wrapper on the type path whose name equals a
     * string constant of the world is covered when its class is in a jar of
     * {@code gson-entry-jars}, and stands down (a possible reflective call)
     * when it is not. LibWrap (in lib.jar) passes its parameter to the
     * binding method TypeToken#getArray, which reaches no sink (so no SD2).
     */
    @Test
    void wrapperNamedByAStringIsCoveredOnlyInAnEntryJar() throws IOException {
        Map<String, String> s = with("/*EXTRA*/",
                "LibWrap.wrapType(Wrapped.class); \"wrapType\".hashCode();");
        s.put("Model", s.get("Model") + "class Wrapped { }\n"
                + "class LibWrap { static Object wrapType(java.lang.reflect.Type t) {"
                + " return com.google.gson.reflect.TypeToken.getArray(t); } }\n");
        Path out = compile(s);
        Path root = out.getParent();
        Path app = jar(out, root.resolve("app.jar"), name -> name.startsWith("App"));
        Path lib = jar(out, root.resolve("lib.jar"), name -> !name.startsWith("App"));
        String classPath = lib + File.pathSeparator + app;
        solve(classPath, UNION + ON + "gson-entry-jars:" + app + "|" + lib + ";");
        assertTrue(keepNames().contains("Wrapped"), keepNames().toString());
        World.reset();
        solve(classPath, UNION + ON + "gson-entry-jars:" + app + ";");
        GsonReadClosure closure = Probe.closure;
        assertNotNull(closure);
        assertFalse(closure.isActive());
        assertEquals("SD5", closure.standDownCode(), closure.standDownMessage());
        assertTrue(closure.standDownMessage().contains("wrapType")
                && closure.standDownMessage().contains("a string constant"),
                closure.standDownMessage());
    }

    /**
     * Owner premise S118-P8 keeps the method handle test: a wrapper in the
     * entry jar that a method reference names has unknown callers.
     */
    @Test
    void wrapperNamedByAMethodHandleStandsDown() throws IOException {
        Map<String, String> s = with("/*FIELDS*/",
                "private static Object viaHandle(Class<?> c) { return GSON.fromJson(\"\", c); }");
        s.put("App", s.get("App").replace("/*EXTRA*/", "viaHandle(Kept.class);"
                + " java.util.function.Function<Class<?>, Object> h = App::viaHandle;"));
        assertStandsDown(s, "SD5");
        assertTrue(Probe.closure.standDownMessage().contains("viaHandle")
                && Probe.closure.standDownMessage().contains("a method handle constant"),
                Probe.closure.standDownMessage());
    }

    /**
     * Owner premise S118-P8 (ruling of 2026-12-06 16:17): a public instance
     * wrapper on the type path that no call site reaches is covered when its
     * class is in a jar of {@code gson-entry-jars} (it is never called), and
     * stands down when it is not (its callers are unknown).
     */
    @Test
    void zeroCallerWrapperIsCoveredOnlyInAnEntryJar() throws IOException {
        Map<String, String> s = with("/*EXTRA*/", "LibZero.class.hashCode();");
        s.put("Model", s.get("Model")
                + "class LibZero { public Object wrapType(java.lang.reflect.Type t) {"
                + " return com.google.gson.reflect.TypeToken.getArray(t); } }\n");
        Path out = compile(s);
        Path root = out.getParent();
        Path app = jar(out, root.resolve("app.jar"), name -> name.startsWith("App"));
        Path lib = jar(out, root.resolve("lib.jar"), name -> !name.startsWith("App"));
        String classPath = lib + File.pathSeparator + app;
        solve(classPath, UNION + ON + "gson-entry-jars:" + app + "|" + lib + ";");
        assertTrue(keepNames().contains("Kept"), keepNames().toString());
        World.reset();
        solve(classPath, UNION + ON + "gson-entry-jars:" + app + ";");
        GsonReadClosure closure = Probe.closure;
        assertNotNull(closure);
        assertFalse(closure.isActive());
        assertEquals("SD5", closure.standDownCode(), closure.standDownMessage());
        assertTrue(closure.standDownMessage().contains("wrapType")
                && closure.standDownMessage().contains("no caller"),
                closure.standDownMessage());
    }

    /**
     * A wrapper that no call site names directly but that a call on its
     * superclass dispatches to takes that call's argument.
     */
    @Test
    void wrapperReachedThroughASupertypeSiteTakesItsCallers() throws IOException {
        String model = "abstract class WrapBase { public abstract Object wrapType(java.lang.reflect.Type t); }\n"
                + "class WrapImpl extends WrapBase { public Object wrapType(java.lang.reflect.Type t) {"
                + " return com.google.gson.reflect.TypeToken.getArray(t); } }\nclass Wrapped { }\n";
        Map<String, String> s = with("/*EXTRA*/",
                "WrapBase w = new WrapImpl(); w.wrapType(Wrapped.class);");
        s.put("Model", s.get("Model") + model);
        solve(compile(s), UNION + ON);
        assertTrue(keepNames().contains("Wrapped"), keepNames().toString());
        reset();
        s = with("/*EXTRA*/", "WrapBase w = new WrapImpl(); w.wrapType(new Object().getClass());");
        s.put("Model", s.get("Model") + model);
        assertStandsDown(s, "SD5");
    }

    /**
     * A call on an interface reaches a method that a subclass inherits and
     * the interface does not declare over the method's class: WrapJoined
     * extends WrapPlain implements WrapApi, and WrapApi#wrapType dispatches
     * to WrapPlain#wrapType.
     */
    @Test
    void wrapperReachedThroughASiblingInterfaceTakesItsCallers() throws IOException {
        String model = "interface WrapApi { Object wrapType(java.lang.reflect.Type t); }\n"
                + "class WrapPlain { public Object wrapType(java.lang.reflect.Type t) {"
                + " return com.google.gson.reflect.TypeToken.getArray(t); } }\n"
                + "class WrapJoined extends WrapPlain implements WrapApi { }\nclass Wrapped { }\n";
        Map<String, String> s = with("/*EXTRA*/",
                "WrapApi a = new WrapJoined(); a.wrapType(Wrapped.class);");
        s.put("Model", s.get("Model") + model);
        solve(compile(s), UNION + ON);
        assertTrue(keepNames().contains("Wrapped"), keepNames().toString());
        reset();
        s = with("/*EXTRA*/", "WrapApi a = new WrapJoined(); a.wrapType(new Object().getClass());");
        s.put("Model", s.get("Model") + model);
        assertStandsDown(s, "SD5");
    }

    /**
     * A method that a subclass inherits as the implementation of a JDK
     * interface method has callers outside the world: SubJoined extends
     * SubPlain implements Function, and the JDK may call SubPlain#apply.
     */
    @Test
    void inheritedJdkInterfaceMethodStandsDown() throws IOException {
        Map<String, String> s = with("/*EXTRA*/", "new SubJoined().hashCode();");
        s.put("Model", s.get("Model")
                + "class SubPlain { public Object apply(Object o) {"
                + " return com.google.gson.reflect.TypeToken.getArray((java.lang.reflect.Type) o); } }\n"
                + "class SubJoined extends SubPlain implements java.util.function.Function<Object, Object> { }\n");
        assertStandsDown(s, "SD5");
        assertTrue(Probe.closure.standDownMessage().contains("it overrides <java.util.function.Function"),
                Probe.closure.standDownMessage());
    }

    /**
     * Every stand-down reason is found and logged, not only the first: a
     * gson class name (SD4, found first) and an uncovered argument (SD5).
     */
    @Test
    void standDownLogsEveryReason() throws IOException {
        assertStandsDown(with("/*EXTRA*/", "\"com.google.gson.Gson\".hashCode();"
                + " GSON.fromJson(\"\", new Object().getClass());"), "SD4");
        List<String> reasons = Probe.closure.standDownReasons();
        assertEquals(Probe.closure.standDownMessage(), reasons.get(0));
        assertTrue(reasons.stream().anyMatch(r -> r.startsWith("SD5: ")), reasons.toString());
        List<String> lines = GsonReadClosure.standDownLines(reasons);
        assertEquals(reasons.size() + 1, lines.size(), lines.toString());
        assertTrue(lines.get(0).contains("stands down") && lines.get(0).contains(reasons.size() + " reason"),
                lines.get(0));
        for (int i = 0; i < reasons.size(); ++i) {
            assertTrue(lines.get(i + 1).endsWith(reasons.get(i)), lines.get(i + 1));
        }
    }

    @Test
    void standDownLogIsCapped() {
        List<String> fits = new ArrayList<>();
        for (int i = 0; i < 49; ++i) {
            fits.add("SD5: r" + i);
        }
        List<String> lines = GsonReadClosure.standDownLines(fits);
        assertEquals(50, lines.size());
        assertTrue(lines.get(49).endsWith("SD5: r48"), lines.get(49));
        List<String> many = new ArrayList<>(fits);
        for (int i = 49; i < 60; ++i) {
            many.add("SD5: r" + i);
        }
        lines = GsonReadClosure.standDownLines(many);
        assertEquals(50, lines.size());
        assertTrue(lines.get(48).endsWith("SD5: r47"), lines.get(48));
        assertTrue(lines.get(49).contains("12 more"), lines.get(49));
    }

    @Test
    void standDownOnClosureGaps() throws IOException {
        Map<String, String> s = sources();
        s.put("Model", s.get("Model").replace("{ T value; }", "{ T value; T[] values; }"));
        assertStandsDown(s, "SD-R2");
        reset();
        Map<String, String> m = sources();
        m.put("Model", m.get("Model").replace("Outer.Inner inner;", "Outer.Inner inner; Missing gap;"));
        assertStandsDown(m, "SD-PHANTOM");
    }

    /**
     * A keep-set class that has a class file on the class path but is named
     * only in a generic signature is not loaded by the closed-world frontend:
     * the closure cannot expand it and stands down.
     */
    @Test
    void standDownOnSignatureOnlyClass() throws IOException {
        Map<String, String> s = sources();
        s.put("Model", s.get("Model").replace("Outer.Inner inner;", "Outer.Inner inner; List<SigOnly> sigs;")
                + "class SigOnly { }\n");
        assertStandsDown(s, "SD-PHANTOM");
        assertTrue(Probe.closure.standDownMessage().contains("SigOnly"),
                Probe.closure.standDownMessage());
    }

    /**
     * SD6: with every field kept, static, transient and synthetic fields
     * enter the keep set. The fixture's only seed is Sd6, whose fields name
     * fixture classes only, so the keep set reaches no JDK class but
     * java.lang.Object (a JDK class with every field kept reaches transient
     * fields such as Class#enumConstants, an array of a type variable, and
     * stands down with SD-R2, which is sound but not what this test checks).
     */
    @Test
    void excludeFieldsWithModifiersKeepsEveryField() throws IOException {
        Map<String, String> s = with("/*EXTRA*/",
                "new com.google.gson.GsonBuilder().excludeFieldsWithModifiers(0);");
        String app = s.get("App")
                .replaceAll("static final Type LIST_TYPE = [^\\n]*\\n", "")
                .replaceAll("(?s)GSON\\.fromJson\\(\"\", Kept\\.class\\);.*GSON\\.toJson\\(new Annotated\\(\\)\\);",
                        "GSON.fromJson(\"\", Sd6.class);");
        assertTrue(app.contains("Sd6.class") && !app.contains("Kept.class") && !app.contains("LIST_TYPE"), app);
        s.put("App", app);
        s.put("Model", s.get("Model")
                + "class Sd6 { static StaticField sf; transient TransientField tf; Outer.Inner inner; }\n");
        solve(compile(s), UNION + ON);
        Set<String> keep = keepNames();
        assertTrue(keep.containsAll(Set.of("StaticField", "TransientField", "Outer")), keep.toString());
        assertTrue(keep.stream().noneMatch(n -> n.startsWith("java.") && !n.equals("java.lang.Object")),
                keep.toString());
    }

    @Test
    void refusedWithoutTransferUnion() throws IOException {
        Path out = compile(sources());
        assertThrows(ConfigException.class, () -> solve(out, ON));
    }

    /**
     * The call edges are compared as sorted lists: their iteration order
     * differs between two runs with identical options in one JVM (the call
     * graph's edge map is keyed by identity hash), so it is not a property of
     * the option.
     */
    @Test
    void optionOffIsTheSameAsWithoutIt() throws IOException {
        Path out = compile(sources());
        solve(out, UNION);
        Map<String, Set<String>> without = new TreeMap<>(Probe.ALL);
        List<String> edges = Probe.EDGES.stream().sorted().toList();
        World.reset();
        solve(out, UNION + "gson-read-closure:false;");
        assertNull(Probe.closure);
        assertEquals(without, Probe.ALL);
        assertEquals(edges, Probe.EDGES.stream().sorted().toList());
    }

    /**
     * Records the closure at the start and, at the end, the objects at the
     * sites: S1 the Class objects of the parameter of
     * {@code UnsafeAllocator$1#newInstance}, S2-S4 and App#own the objects
     * the calls make; every variable's objects and the call edges.
     */
    public static class Probe implements Plugin {

        static GsonReadClosure closure;

        static final Map<String, Set<String>> SITES = new TreeMap<>();

        static final Map<String, Set<String>> ALL = new TreeMap<>();

        static final List<String> EDGES = new ArrayList<>();

        private Solver solver;

        static void clear() {
            closure = null;
            SITES.clear();
            ALL.clear();
            EDGES.clear();
        }

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            closure = solver.getGsonReadClosure();
        }

        @Override
        public void onFinish() {
            PointerAnalysisResult result = solver.getResult();
            JMethod unsafe = method("com.google.gson.internal.UnsafeAllocator$1", "newInstance");
            SITES.put("S1", names(result, unsafe.getIR().getParam(0)));
            SITES.put("S2", results(result, method("com.google.gson.internal.ConstructorConstructor",
                    "lambda$newDefaultConstructor$"), "newInstance"));
            SITES.put("S3", results(result, method(
                    "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$RecordAdapter",
                    "finalize"), "newInstance"));
            SITES.put("S4", results(result, method("com.google.gson.internal.bind.ArrayTypeAdapter",
                    "read"), "newInstance"));
            JMethod own = method("App", "own");
            SITES.put("own-constructor", results(result, own, "newInstance", "java.lang.reflect.Constructor"));
            SITES.put("own-array", results(result, own, "newInstance", "java.lang.reflect.Array"));
            result.getCallGraph().reachableMethods().forEach(m -> {
                for (Var v : m.getIR().getVars()) {
                    ALL.put(m + "/" + v.getName(), names(result, v));
                }
            });
            result.getCallGraph().edges().forEach(e -> EDGES.add(e.toString()));
        }

        private static JMethod method(String className, String name) {
            JClass c = World.get().getClassHierarchy().getClass(className);
            assertNotNull(c, className);
            // a name ending in $ is a family of lambda bodies (the fixture has one of each)
            return c.getDeclaredMethods().stream()
                    .filter(m -> name.endsWith("$") ? m.getName().startsWith(name) : m.getName().equals(name))
                    .findFirst().orElseThrow();
        }

        private static Set<String> results(PointerAnalysisResult result, JMethod m, String callee) {
            return results(result, m, callee, null);
        }

        private static Set<String> results(PointerAnalysisResult result, JMethod m, String callee,
                                           String owner) {
            Set<String> out = new TreeSet<>();
            for (Stmt stmt : m.getIR().getStmts()) {
                if (stmt instanceof Invoke invoke && invoke.getResult() != null
                        && invoke.getMethodRef().getName().equals(callee)
                        && (owner == null
                        || invoke.getMethodRef().getDeclaringClass().getName().equals(owner))) {
                    out.addAll(names(result, invoke.getResult()));
                }
            }
            return out;
        }

        private static Set<String> names(PointerAnalysisResult result, Var var) {
            Set<String> out = new TreeSet<>();
            for (Obj obj : result.getPointsToSet(var)) {
                out.add(obj.getAllocation() instanceof ClassLiteral literal
                        && obj.getType().getName().equals("java.lang.Class")
                        ? literal.getTypeValue().getName() : obj.getType().getName());
            }
            return out;
        }
    }
}
