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
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code gson-kept-types-given} on the fake gson of
 * {@link GsonReadClosureTest}, with the {@code TypeToken} of gson 2.14.0
 * (type from {@code GsonTypes#canonicalize}) and one factory that makes the
 * object of a token the five ways gson does: default constructor, Unsafe,
 * record constructor, array, enum constants; the object is written into the
 * fields of the raw class.
 */
class GsonKeptTypesTest {

    private static final String CLOSURE = "gson-read-closure:true;";

    private static final String GIVEN = "gson-kept-types-given:true;";

    /**
     * The kept classes of the model that only a generic signature names.
     */
    private static final List<String> ELEMENTS = List.of("ListElem", "MapValue", "Nested",
            "SuperArg", "ArrayElem", "WildElem");

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        GsonPins.setTestPins(null);
        World.reset();
    }

    private static Map<String, String> sources() {
        Map<String, String> s = GsonReadClosureTest.sources();
        s.put("com/google/gson/internal/GsonTypes", """
                package com.google.gson.internal;
                import java.lang.reflect.ParameterizedType;
                import java.lang.reflect.Type;
                public final class GsonTypes {
                    public static Type canonicalize(Type type) {
                        if (type instanceof Class) {
                            Class<?> c = (Class<?>) type;
                            return c.isArray() ? new ArrayImpl(canonicalize(c.getComponentType())) : c;
                        } else if (type instanceof ParameterizedType) {
                            ParameterizedType p = (ParameterizedType) type;
                            return new ParameterizedImpl(p.getRawType(), p.getActualTypeArguments());
                        }
                        return type;
                    }
                    static final class ArrayImpl implements java.lang.reflect.GenericArrayType {
                        private final Type component;
                        ArrayImpl(Type component) { this.component = canonicalize(component); }
                        public Type getGenericComponentType() { return component; }
                    }
                    static final class ParameterizedImpl implements ParameterizedType {
                        private final Type raw;
                        private final Type[] arguments;
                        ParameterizedImpl(Type raw, Type... arguments) {
                            this.raw = canonicalize(raw);
                            this.arguments = arguments;
                            for (int i = 0; i < arguments.length; i++) {
                                arguments[i] = canonicalize(arguments[i]);
                            }
                        }
                        public Type getRawType() { return raw; }
                        public Type[] getActualTypeArguments() { return arguments; }
                        public Type getOwnerType() { return null; }
                    }
                    public static Class<?> getRawType(Type type) {
                        if (type instanceof Class) { return (Class<?>) type; }
                        return getRawType(((ParameterizedType) type).getRawType());
                    }
                }
                """);
        s.put("com/google/gson/reflect/TypeToken", """
                package com.google.gson.reflect;
                import com.google.gson.internal.GsonTypes;
                import java.lang.reflect.Type;
                public class TypeToken<T> {
                    private final Class<?> rawType;
                    private final Type type;
                    private TypeToken(Type type) {
                        this.type = GsonTypes.canonicalize(type);
                        this.rawType = GsonTypes.getRawType(this.type);
                    }
                    public final Type getType() { return type; }
                    public final Class<?> getRawType() { return rawType; }
                    public static TypeToken<?> get(Type type) { return new TypeToken<Object>(type); }
                    public static <T> TypeToken<T> get(Class<T> type) { return new TypeToken<T>(type); }
                }
                """);
        s.put("com/google/gson/internal/bind/ReflectiveTypeAdapterFactory", """
                package com.google.gson.internal.bind;
                import com.google.gson.Gson;
                import com.google.gson.TypeAdapter;
                import com.google.gson.TypeAdapterFactory;
                import com.google.gson.internal.ConstructorConstructor;
                import com.google.gson.reflect.TypeToken;
                import java.lang.reflect.Constructor;
                import java.lang.reflect.Field;
                public final class ReflectiveTypeAdapterFactory implements TypeAdapterFactory {
                    private final ConstructorConstructor cc = new ConstructorConstructor();
                    public <T> TypeAdapter<T> create(Gson gson, TypeToken<T> type) {
                        try {
                            Class<?> raw = type.getRawType();
                            Object[] made = {cc.get(type, true).construct(),
                                    cc.get(type, false).construct(),
                                    new RecordAdapter(raw).finalize(new Object[0]),
                                    new ArrayTypeAdapter<>(raw).read(null)};
                            for (Field f : raw.getDeclaredFields()) {
                                Object constant = f.get(null);
                                f.set(made[0], constant);
                            }
                            for (Field f : raw.getDeclaredFields()) {
                                create(gson, TypeToken.get(f.getGenericType()));
                            }
                        } catch (Exception e) { throw new RuntimeException(e); }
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
        s.put("Model", """
                import java.util.List;
                import java.util.Map;
                class Sup<T> { T value; }
                class Root extends Sup<SuperArg> {
                    List<ListElem> list; Map<String, MapValue> map; Map<String, List<Nested>> nested;
                    ArrayElem[][] grid; List<? extends WildElem> wild; List<Color> colors;
                    Map<String, Point> points; List<ArrayOnly[]> arrays;
                }
                class ListElem { } class Nested { } class SuperArg { } class ArrayElem { } class WildElem { }
                class MapValue { Holder<Color> held; }
                class Holder<T> { T held; }
                class ArrayOnly { private ArrayOnly(int n) { } }
                record Point() { Point { Model.seen(); } }
                enum Color { RED, GREEN }
                class NotKept { }
                class Model { static void seen() { } }
                """);
        s.put("App", """
                import com.google.gson.Gson;
                public class App {
                    static final Gson GSON = new Gson();
                    public static void main(String[] args) throws Exception {
                        GSON.getAdapter(Root.class);
                        Class<?> other = NotKept.class;
                    }
                    static Object[] touch() {
                        // the closed world loads only classes the constant pool names
                        return new Object[] {ListElem.class, MapValue.class, Nested.class,
                                SuperArg.class, ArrayElem.class, WildElem.class, Color.class,
                                Point.class, ArrayOnly.class, Holder.class};
                    }
                }
                """);
        return s;
    }

    private Path compile(Map<String, String> sources) throws IOException {
        Path out = Files.createDirectories(dir.resolve("out"));
        List<String> args = new ArrayList<>(List.of("-d", out.toString()));
        for (Map.Entry<String, String> e : sources.entrySet()) {
            Path file = dir.resolve("src/" + e.getKey() + ".java");
            Files.createDirectories(file.getParent());
            Files.writeString(file, e.getValue());
            args.add(file.toString());
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                args.toArray(String[]::new)));
        Map<String, String> pins = new TreeMap<>();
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

    private static Solved solve(Path out, String cs, String options) {
        World.reset();
        Main.main("-cp", out.toString(), "-m", "App", "-a",
                "pta=implicit-entries:false;only-app:true;cs:" + cs
                        + ";reflection-members:true;pfg-transfer-union:true;"
                        + "gson-entry-jars:" + out + ";" + options
                        + "plugins:[" + KeptProbe.class.getName() + "];");
        PointerAnalysisResult result = World.get().getResult(PointerAnalysis.ID);
        return new Solved(
                result.getCallGraph().reachableMethods().map(JMethod::toString)
                        .collect(Collectors.toSet()),
                result.getObjects().stream().map(o -> o.getAllocation().getClass().getSimpleName()
                        + " " + o.getType()).collect(Collectors.toSet()),
                // what gson writes into the fields of the raw classes
                result.getInstanceFields().stream()
                        .flatMap(f -> f.getObjects().stream().map(o -> f.getField().getName()
                                + " " + o.getObject()))
                        .collect(Collectors.toSet()),
                result.getInstanceFields().stream()
                        .filter(f -> f.getField().getName().equals("rawType"))
                        .flatMap(f -> f.getObjects().stream())
                        .map(o -> o.getObject().getAllocation())
                        .filter(ClassLiteral.class::isInstance)
                        .map(a -> ((ClassLiteral) a).getTypeValue().getName())
                        .collect(Collectors.toSet()),
                result.getInstanceFields().stream()
                        .filter(f -> f.getBase().getObject().getAllocation() instanceof ClassLiteral)
                        .map(Object::toString).collect(Collectors.toSet()),
                KeptProbe.kept);
    }

    /**
     * Keeps the names of the keep set of the last solve.
     */
    public static final class KeptProbe implements Plugin {

        private static Set<String> kept = Set.of();

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            GsonReadClosure closure = solver.getGsonReadClosure();
            kept = closure == null ? Set.of() : closure.keepSet().stream().map(Type::getName)
                    .collect(Collectors.toSet());
        }
    }

    /**
     * @param rawTypes     the classes in {@code TypeToken.rawType}
     * @param onClassBases the instance fields written on a Class object
     */
    private record Solved(Set<String> methods, Set<String> objects, Set<String> fields,
                          Set<String> rawTypes, Set<String> onClassBases, Set<String> kept) {

        boolean makes(String className) {
            return methods.contains("<" + className + ": void <init>()>");
        }

        boolean hasObject(String type) {
            return objects.stream().anyMatch(o -> o.endsWith(" " + type)
                    && !o.startsWith("ClassLiteral"));
        }
    }

    /**
     * The gap: without the option no class that only a signature names is
     * made. With it every one is made, also in call-site contexts.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-call"})
    void elementTypesAreMade(String cs) throws IOException {
        Path out = compile(sources());
        Solved off = solve(out, cs, CLOSURE);
        assertTrue(off.makes("Root"));
        Solved on = solve(out, cs, CLOSURE + GIVEN);
        for (String element : ELEMENTS) {
            assertFalse(off.makes(element), element + " without the option");
            assertTrue(on.makes(element), element);
        }
        assertFalse(off.makes("Point"));
        assertTrue(on.makes("Point"), "record as map value");
        assertTrue(on.methods.contains("<Model: void seen()>"), "the record constructor runs");
        assertTrue(on.methods.containsAll(off.methods));
        assertTrue(on.objects.containsAll(off.objects));
        assertTrue(on.fields.containsAll(off.fields));
    }

    /**
     * Arrays of element types, a class without a default constructor, and
     * the constants of an enum that only a signature names.
     */
    @Test
    void arraysUnsafeObjectsAndEnumConstants() throws IOException {
        Path out = compile(sources());
        Solved off = solve(out, "ci", CLOSURE);
        Solved on = solve(out, "ci", CLOSURE + GIVEN);
        for (String type : List.of("ArrayOnly", "ArrayOnly[]", "ArrayElem[]", "ArrayElem[][]", "Color")) {
            assertFalse(off.hasObject(type), type + " without the option");
            assertTrue(on.hasObject(type), type);
        }
        assertTrue(on.methods.contains("<Color: void <clinit>()>"));
        assertTrue(on.fields.stream().anyMatch(f -> f.startsWith("held ") && f.contains("Color")),
                "the constant is written into the field of a type variable");
    }

    /**
     * Every TypeToken can have each kept class as its raw class and no other
     * class. No Class object is the receiver of a constructor of gson's own
     * Type implementations.
     */
    @Test
    void givesExactlyTheKeepSet() throws IOException {
        Path out = compile(sources());
        Solved off = solve(out, "ci", CLOSURE);
        Solved on = solve(out, "ci", CLOSURE + GIVEN);
        assertTrue(on.kept.contains("ListElem"));
        Set<String> expected = new TreeSet<>(on.kept);
        expected.addAll(off.rawTypes);
        // the component types of the kept array types
        expected.add("byte");
        Set<String> found = new TreeSet<>(on.rawTypes);
        found.add("byte");
        assertEquals(expected, found);
        assertFalse(on.rawTypes.contains("NotKept"));
        assertEquals(off.onClassBases, on.onClassBases);
    }

    @Test
    void needsTheClosure() throws IOException {
        Path out = compile(sources());
        ConfigException e = assertThrows(ConfigException.class, () -> solve(out, "ci", GIVEN));
        assertTrue(e.getMessage().contains("needs gson-read-closure"), e.getMessage());
    }

    /**
     * A stand-down of the closure (here the pins) leaves no keep set: the
     * option gives nothing.
     */
    @Test
    void givesNothingWhenTheClosureStandsDown() throws IOException {
        Path out = compile(sources());
        GsonPins.setTestPins(Map.of());
        Solved off = solve(out, "ci", CLOSURE);
        GsonPins.setTestPins(Map.of());
        assertEquals(off, solve(out, "ci", CLOSURE + GIVEN));
        assertFalse(off.makes("ListElem"));
    }
}
