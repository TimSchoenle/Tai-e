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
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.solver.DeclaredParamProvider;
import pascal.taie.analysis.pta.core.solver.EntryPoint;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Collection;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-field-name-lookups} on a small writer that calls
 * the accessors of records, against what a real run of it calls.
 */
class FieldNameLookupsTest {

    private static final String SOURCE = """
            import java.lang.reflect.Field;
            import java.lang.reflect.Method;
            import java.util.ArrayList;
            import java.util.List;
            import java.util.TreeSet;

            public class Writer {

                public static final TreeSet<String> CALLED = new TreeSet<>();

                static Object call(String name, Object value) {
                    CALLED.add(name);
                    return value;
                }

                record Point(Object x, Object y) {
                    public Object x() { return call("Point.x", x); }
                    public Object y() { return call("Point.y", y); }
                    public Object other() { return call("Point.other", x); }
                }

                record Line(Point from, List<Object> more) {
                    static Object count;
                    public Point from() { call("Line.from", null); return from; }
                    public List<Object> more() { call("Line.more", null); return more; }
                    public Object from(Object o) { return call("Line.from(Object)", o); }
                }

                record Box<T>(T value) {
                    public T value() { call("Box.value", null); return value; }
                }

                record Handed(Object text) {
                    public Object text() { return call("Handed.text", text); }
                }

                record Changed(Object part) {
                    public Object part() { return call("Changed.part", part); }
                    public Object getPart() { return call("Changed.getPart", part); }
                }

                record Read(Made made) {
                    Read {
                        call("Read.new", made);
                    }
                }

                static class Made {
                    public void seen() { call("Made.seen", null); }
                    /** The class of Later is there only after a Read was read. */
                    public Class<?> next() { return Later.class; }
                }

                record Later(Part part) {
                    Later {
                        call("Later.new", part);
                    }
                }

                static class Part {
                    public void seen() { call("Part.seen", null); }
                }

                record NamedOnly(Object only) {
                    public Object only() { return call("NamedOnly.only", only); }
                }

                record ByReference(Object a) {
                    public Object a() { return call("ByReference.a", a); }
                }

                record ByInvoke(Object b) {
                    public Object b() { return call("ByInvoke.b", b); }
                }

                record ByMember(Object c, Object d) {
                    public Object c() { return call("ByMember.c", c); }
                    public Object d() { return call("ByMember.d", d); }
                }

                record Unwritten(Object x) {
                    public Object x() { return call("Unwritten.x", x); }
                }

                static class Plain {
                    Object x = "plain";
                    public Object x() { return call("Plain.x", x); }
                }

                static class Above {
                    Object high = "above";
                    public Object high() { return call("Above.high", high); }
                }

                static class Below extends Above {
                    Object low = "below";
                    public Object low() { return call("Below.low", low); }
                }

                public static void main(String[] args) throws Exception {
                    List<Object> more = new ArrayList<>();
                    more.add(new Box<>(new Point("c", "d")));
                    write(new Line(new Point("a", "b"), more));
                    handed(new Handed("t"));
                    changed(new Changed("p"));
                    below(new Below());
                    see(new Unwritten("u"), new Plain());
                    Made made = ((Read) read(Read.class, new Made())).made();
                    made.seen();
                    read(made.next(), new Part());
                    byComponentName(new NamedOnly("n"));
                    byReference(new ByReference("a"), Field::getName);
                    byInvoke(new ByInvoke("b"));
                    byMember(new ByMember("c", "d"));
                    byMethodName();
                    byNoClass(null);
                    fieldByMethodName();
                    partlyNamed();
                }

                static void byReference(ByReference value, java.util.function.Function<Field, String> name)
                        throws Exception {
                    Field field = ByReference.class.getDeclaredFields()[0];
                    ByReference.class.getMethod(name.apply(field)).invoke(value);
                }

                static void byInvoke(ByInvoke value) throws Exception {
                    Field field = ByInvoke.class.getDeclaredFields()[0];
                    Object name = Field.class.getMethod("getName").invoke(field);
                    ByInvoke.class.getMethod((String) name).invoke(value);
                }

                /** The name of d is asked for, but no lookup gets it. */
                static void byMember(ByMember value) throws Exception {
                    ByMember.class.getDeclaredField("d").getName();
                    java.lang.reflect.Member field = ByMember.class.getDeclaredField("c");
                    ByMember.class.getMethod(field.getName()).invoke(value);
                }

                /** The analysis reaches the lookup, but no class does. */
                static void byNoClass(Class<?> raw) throws Exception {
                    if (raw != null) {
                        raw.getMethod("seen");
                    }
                }

                /** A constant and a text that is made at run time. */
                static void partlyNamed() throws Exception {
                    String name = "text";
                    if (CALLED.isEmpty()) {
                        name = new String(new char[]{'t', 'e', 'x', 't'});
                    }
                    Handed.class.getMethod(name);
                }

                /** Runs from outside, with a class that nobody knows, beside a known one. */
                static void entered(Class<?> raw) throws Exception {
                    Class<?> asked = Handed.class;
                    if (raw != null) {
                        asked = raw;
                    }
                    asked.getMethod("text");
                }

                /** No field has the name of the method. */
                static void fieldByMethodName() throws Exception {
                    String name = Plain.class.getDeclaredMethods()[0].getName();
                    if (name.isEmpty()) {
                        Plain.class.getDeclaredField(name);
                    }
                }

                /** The name of a method is no object of the analysis. */
                static void byMethodName() throws Exception {
                    Plain.class.getMethod(Plain.class.getDeclaredMethods()[0].getName());
                }

                /** As a library that also runs without records asks for the components. */
                static Object read(Class<?> raw, Object... values) throws Exception {
                    Method components = Class.class.getMethod("getRecordComponents");
                    Method type = Class.forName("java.lang.reflect.RecordComponent").getMethod("getType");
                    Object[] all = (Object[]) components.invoke(raw);
                    Class<?>[] types = new Class<?>[all.length];
                    for (int i = 0; i < all.length; i++) {
                        types[i] = (Class<?>) type.invoke(all[i]);
                    }
                    created(types);
                    return raw.getDeclaredConstructor(types).newInstance(values);
                }

                /** Runs only what the types of the components give. */
                static void created(Class<?>[] types) throws Exception {
                    Object value = types[0].getDeclaredConstructor().newInstance();
                    if (value instanceof Made made) {
                        made.seen();
                    } else {
                        ((Part) value).seen();
                    }
                }

                static void byComponentName(NamedOnly value) throws Exception {
                    Method components = Class.class.getMethod("getRecordComponents");
                    Method name = Class.forName("java.lang.reflect.RecordComponent").getMethod("getName");
                    Object[] all = (Object[]) components.invoke(NamedOnly.class);
                    NamedOnly.class.getMethod((String) name.invoke(all[0])).invoke(value);
                }

                /** Holds the classes and fields that are never written, too. */
                static void see(Object... all) throws Exception {
                    for (Object one : all) {
                        for (Field field : one.getClass().getDeclaredFields()) {
                            if (field.getName().isEmpty()) {
                                accessor(one.getClass(), field);
                            }
                        }
                    }
                }

                static Method accessor(Class<?> raw, Field field) throws Exception {
                    return raw.getMethod(field.getName());
                }

                static void write(Object value) throws Exception {
                    if (value instanceof List<?> list) {
                        for (Object one : list) {
                            write(one);
                        }
                    } else if (value.getClass().isRecord()) {
                        for (Field field : value.getClass().getDeclaredFields()) {
                            if (!java.lang.reflect.Modifier.isStatic(field.getModifiers())) {
                                write(accessor(value.getClass(), field).invoke(value));
                            }
                        }
                    }
                }

                static String same(String text) {
                    String copy = text;
                    return copy;
                }

                static Method find(Class<?> raw, String name) throws Exception {
                    return raw.getDeclaredMethod(name);
                }

                static void handed(Handed value) throws Exception {
                    String name = same(Handed.class.getDeclaredFields()[0].getName());
                    find(Handed.class, name).invoke(value);
                }

                static void changed(Changed value) throws Exception {
                    String name = Changed.class.getDeclaredFields()[0].getName();
                    String upper = name.substring(0, 1).toUpperCase() + name.substring(1);
                    Changed.class.getMethod("get" + upper).invoke(value);
                }

                static void below(Below value) throws Exception {
                    Field high = Above.class.getDeclaredFields()[0];
                    Below.class.getMethod(high.getName()).invoke(value);
                }
            }
            """;

    /** Calls {@code Writer.entered} with an object for its parameter. */
    public static final class FromOutside implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            JMethod entered = solver.getHierarchy()
                    .getMethod("<Writer: void entered(java.lang.Class)>");
            solver.addEntryPoint(new EntryPoint(entered,
                    new DeclaredParamProvider(entered, solver.getHeapModel())));
        }
    }

    /** Called by the real run, but not found: the name of the last one is made out of a field's name. */
    private static final Set<String> CHANGED = Set.of("Changed.getPart");

    /** Called for each object that some library code prints or compares. */
    private static final Set<String> OF_OBJECT = Set.of("equals", "hashCode", "toString");

    @TempDir
    private static Path dir;

    private static Set<String> really;

    @BeforeAll
    static void run() throws Exception {
        Path source = dir.resolve("Writer.java");
        Files.writeString(source, SOURCE);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-d", dir.toString(), source.toString()));
        try (URLClassLoader loader = new URLClassLoader(new URL[]{dir.toUri().toURL()}, null)) {
            Class<?> writer = loader.loadClass("Writer");
            writer.getMethod("main", String[].class).invoke(null, (Object) new String[0]);
            really = ((Collection<?>) writer.getField("CALLED").get(null)).stream()
                    .map(Object::toString).collect(Collectors.toCollection(TreeSet::new));
        }
    }

    @AfterEach
    void reset() {
        World.reset();
    }

    private static Set<String> solve(String options) {
        Main.main("-cp", dir.toString(), "-m", "Writer", "-a",
                "pta=cs:ci;implicit-entries:false;only-app:false;distinguish-string-constants:all;"
                        + "reflection-inference:string-constant;reflection-members:true;"
                        + "reflection-exact-params:true;plugins:[" + FromOutside.class.getName() + "];"
                        + options);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        return pta.getCallGraph().reachableMethods()
                .filter(method -> method.getDeclaringClass().getName().startsWith("Writer$"))
                .filter(method -> !method.isStatic()
                        && (!method.isConstructor() || method.getDeclaringClass().getName().matches(".*\\$(Read|Later)"))
                        && !OF_OBJECT.contains(method.getName()))
                .map(FieldNameLookupsTest::name)
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static String name(JMethod method) {
        return method.getDeclaringClass().getName().substring("Writer$".length()) + "."
                + (method.isConstructor() ? "new" : method.getName())
                + (method.isConstructor() || method.getParamCount() == 0 ? "" : "(Object)");
    }

    @Test
    void theRealRunIsWhatTheSourceSays() {
        assertEquals(new TreeSet<>(Set.of("Point.x", "Point.y", "Line.from", "Line.more", "Box.value",
                "Handed.text", "Changed.getPart", "Above.high", "Read.new", "Made.seen",
                "Later.new", "Part.seen", "NamedOnly.only", "ByReference.a", "ByInvoke.b", "ByMember.c")), really);
    }

    @Test
    void withoutTheOptionOnlyComponentsNameAccessors() {
        assertEquals(new TreeSet<>(Set.of("Read.new", "Read.made", "Made.seen", "Made.next",
                        "Later.new", "Part.seen", "NamedOnly.only")),
                solve(""));
    }

    @ParameterizedTest
    @ValueSource(strings = {"fifo", "topo", "lrf",
            "lrf;getter-inlining:all-lambda;release-solver-state:true;release-pointer-flow-graph:true"})
    void theAccessorsThatRunAreCalled(String order) {
        Set<String> expected = new TreeSet<>(really);
        expected.removeAll(CHANGED);
        expected.addAll(Set.of("Read.made", "Made.next"));
        assertEquals(expected, solve(FieldNameLookups.OPTION + ":true;worklist-order:" + order + ";"));
        Set<Invoke> unresolved = ((PointerAnalysisResult) World.get().getResult(PointerAnalysis.ID))
                .getResult(UnresolvedReflection.KEY);
        Map.of("changed", "getMethod", "byMethodName", "getMethod", "byNoClass", "getMethod",
                "partlyNamed", "getMethod", "entered", "getMethod",
                "fieldByMethodName", "getDeclaredField").forEach((method, lookup) ->
                assertTrue(unresolved.stream().anyMatch(call ->
                        call.getContainer().getName().equals(method)
                                && call.getMethodRef().getName().equals(lookup)),
                        () -> method + ": " + unresolved));
        assertTrue(unresolved.stream().noneMatch(call -> call.getContainer().getName().equals("byMember")
                && call.getMethodRef().getName().equals("getDeclaredField")), unresolved::toString);
    }

    @Test
    void theOptionNeedsTheConstants() {
        assertThrows(ConfigException.class, () -> Main.main("-cp", dir.toString(), "-m", "Writer",
                "-a", "pta=cs:ci;implicit-entries:false;reflection-inference:solar;" + FieldNameLookups.OPTION + ":true"));
    }
}
