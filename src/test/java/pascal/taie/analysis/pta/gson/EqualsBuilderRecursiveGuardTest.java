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
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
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

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code guard-equalsbuilder-recursive} on a fake commons-lang3
 * EqualsBuilder with the shapes of commons-lang3 3.20.0: testRecursive is
 * stored only by setTestRecursive, which only the six-argument
 * reflectionEquals calls with its parameter, which every other call passes
 * as the constant false; append(Object, Object) calls reflectionAppend only
 * when testRecursive is true. Off, the String value of the one field of
 * {@code Named} flows back into reflectionAppend, so getUnchecked also reads
 * the fields of String; on, it reads only the field of {@code Named}.
 */
class EqualsBuilderRecursiveGuardTest {

    private static final String ON = EqualsBuilderRecursiveGuard.OPTION + ":true;";

    private static final String NAMED = "Named";

    private static final String STRING = "java.lang.String";

    @TempDir
    private Path dir;

    private int compiles;

    @AfterEach
    void reset() {
        Probe.clear();
        World.reset();
    }

    private static Map<String, String> sources() {
        Map<String, String> s = Maps.newOrderedMap();
        s.put("org/apache/commons/lang3/builder/Reflection", """
                package org.apache.commons.lang3.builder;
                import java.lang.reflect.Field;
                final class Reflection {
                    static Object getUnchecked(Field field, Object obj) {
                        try {
                            return field.get(obj);
                        } catch (IllegalAccessException e) {
                            throw new IllegalStateException(e);
                        }
                    }
                }
                """);
        s.put("org/apache/commons/lang3/builder/EqualsBuilder", """
                package org.apache.commons.lang3.builder;
                import java.lang.reflect.AccessibleObject;
                import java.lang.reflect.Field;
                import java.lang.reflect.Modifier;
                public class EqualsBuilder {
                    private boolean isEquals = true;
                    private boolean testRecursive;
                    private boolean testTransients;
                    private Class<?> reflectUpToClass;
                    public static boolean reflectionEquals(Object lhs, Object rhs, String... excludeFields) {
                        return reflectionEquals(lhs, rhs, false, null, excludeFields);
                    }
                    public static boolean reflectionEquals(Object lhs, Object rhs, boolean testTransients,
                                                           Class<?> reflectUpToClass, String... excludeFields) {
                        return reflectionEquals(lhs, rhs, testTransients, reflectUpToClass, /*CONST*/false,
                                excludeFields);
                    }
                    public static boolean reflectionEquals(Object lhs, Object rhs, boolean testTransients,
                                                           Class<?> reflectUpToClass, boolean testRecursive,
                                                           String... excludeFields) {
                        if (lhs == rhs) {
                            return true;
                        }
                        if (lhs == null || rhs == null) {
                            return false;
                        }
                        return new EqualsBuilder().setReflectUpToClass(reflectUpToClass)
                                .setTestTransients(testTransients).setTestRecursive(testRecursive)
                                .reflectionAppend(lhs, rhs).isEquals();
                    }
                    public EqualsBuilder setReflectUpToClass(Class<?> reflectUpToClass) {
                        this.reflectUpToClass = reflectUpToClass;
                        return this;
                    }
                    public EqualsBuilder setTestTransients(boolean testTransients) {
                        this.testTransients = testTransients;
                        return this;
                    }
                    public EqualsBuilder setTestRecursive(boolean testRecursive) {
                        this.testRecursive = /*STORE*/testRecursive;
                        return this;
                    }
                    public EqualsBuilder append(Object lhs, Object rhs) {
                        if (!isEquals) {
                            return this;
                        }
                        if (lhs == rhs) {
                            return this;
                        }
                        if (lhs == null || rhs == null) {
                            isEquals = false;
                            return this;
                        }
                        Class<?> lhsClass = lhs.getClass();
                        if (lhsClass.isArray()) {
                            appendArray(lhs, rhs);
                        } else /*GUARD*/if (testRecursive && !isPrimitiveOrWrapper(lhsClass)) {
                            reflectionAppend(lhs, rhs);
                        } else {
                            isEquals = lhs.equals(rhs);
                        }
                        return this;
                    }
                    private static boolean isPrimitiveOrWrapper(Class<?> c) {
                        return c.isPrimitive() || c == Integer.class;
                    }
                    private void appendArray(Object lhs, Object rhs) {
                        Object[] l = (Object[]) lhs;
                        Object[] r = (Object[]) rhs;
                        for (int i = 0; i < l.length && isEquals; ++i) {
                            append(l[i], r[i]);
                        }
                    }
                    public EqualsBuilder reflectionAppend(Object lhs, Object rhs) {
                        if (!isEquals) {
                            return this;
                        }
                        if (lhs == rhs) {
                            return this;
                        }
                        if (lhs == null || rhs == null) {
                            isEquals = false;
                            return this;
                        }
                        Class<?> testClass = lhs.getClass();
                        if (testClass.isArray()) {
                            append(lhs, rhs);
                        } else {
                            reflectionAppend(lhs, rhs, testClass);
                        }
                        return this;
                    }
                    private void reflectionAppend(Object lhs, Object rhs, Class<?> clazz) {
                        Field[] fields = clazz.getDeclaredFields();
                        AccessibleObject.setAccessible(fields, true);
                        for (int i = 0; i < fields.length && isEquals; ++i) {
                            Field field = fields[i];
                            if (!Modifier.isStatic(field.getModifiers())) {
                                append(Reflection.getUnchecked(field, lhs), Reflection.getUnchecked(field, rhs));
                            }
                        }
                    }
                    public boolean isEquals() {
                        return isEquals;
                    }
                }
                """);
        s.put("App", """
                import org.apache.commons.lang3.builder.EqualsBuilder;
                public class App {
                    public static void main(String[] args) {
                        System.out.println(EqualsBuilder.reflectionEquals(new Named("a"), new Named("b")));
                        /*EXTRA*/
                    }
                }
                class Named {
                    private final String name;
                    Named(String name) { this.name = name; }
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
        return out;
    }

    private static void solve(Path out, String options) {
        Probe.clear();
        Main.main("-cp", out.toString(), "-m", "App", "-a",
                "pta=implicit-entries:false;only-app:true;cs:ci;reflection-members:true;" + options
                        + "plugins:[" + Probe.class.getName() + "];");
    }

    private void assertStandsDown(Map<String, String> sources) throws IOException {
        solve(compile(sources), ON);
        assertTrue(Probe.FACTS.get("receivers").containsAll(Set.of(NAMED, STRING)), Probe.FACTS.toString());
        assertTrue(Probe.FACTS.get("fields").containsAll(Set.of(NAMED, STRING)), Probe.FACTS.toString());
    }

    /**
     * In both call loops of the solver (call-batching batched and
     * per-object).
     */
    @Test
    void guardCutsTheRecursiveCall() throws IOException {
        Path out = compile(sources());
        for (String batching : List.of("batched", "per-object")) {
            String mode = "call-batching:" + batching + ";";
            World.reset();
            solve(out, mode);
            Map<String, Set<String>> off = copy(Probe.FACTS);
            World.reset();
            solve(out, mode + ON);
            Map<String, Set<String>> on = copy(Probe.FACTS);
            // off: the String field value flows back into reflectionAppend,
            // and getUnchecked reads the fields of String from it
            assertTrue(off.get("receivers").containsAll(Set.of(NAMED, STRING)), mode + off);
            assertTrue(off.get("fields").containsAll(Set.of(NAMED, STRING)), mode + off);
            // on: getUnchecked reads only the one field of Named from Named
            // objects, and gives only its String values
            assertEquals(Set.of(NAMED), on.get("receivers"), mode + on);
            assertEquals(Set.of(NAMED), on.get("fields"), mode + on);
            assertEquals(Set.of(STRING), on.get("values"), mode + on);
        }
    }

    @Test
    void optionOffIsTheSameAsWithoutIt() throws IOException {
        Path out = compile(sources());
        solve(out, "");
        Map<String, Set<String>> without = copy(Probe.ALL);
        List<String> edges = Probe.EDGES.stream().sorted().toList();
        World.reset();
        solve(out, EqualsBuilderRecursiveGuard.OPTION + ":false;");
        assertEquals(without, Probe.ALL);
        assertEquals(edges, Probe.EDGES.stream().sorted().toList());
    }

    /**
     * A class outside EqualsBuilder calls setTestRecursive: stands down.
     */
    @Test
    void outsideCallOfTheSetterStandsDown() throws IOException {
        assertStandsDown(with("App", "/*EXTRA*/",
                "new EqualsBuilder().setTestRecursive(true).reflectionAppend(args, args);"));
    }

    /**
     * A method reference to setTestRecursive (a method handle constant):
     * stands down.
     */
    @Test
    void methodHandleOfTheSetterStandsDown() throws IOException {
        assertStandsDown(with("App", "/*EXTRA*/",
                "java.util.function.BiFunction<EqualsBuilder, Boolean, EqualsBuilder> f"
                        + " = EqualsBuilder::setTestRecursive;\n"
                        + "        f.apply(new EqualsBuilder(), true).reflectionAppend(args, args);"));
    }

    /**
     * A class outside EqualsBuilder calls the six-argument reflectionEquals:
     * stands down.
     */
    @Test
    void outsideCallOfTheSixArgumentEqualsStandsDown() throws IOException {
        assertStandsDown(with("App", "/*EXTRA*/",
                "System.out.println(EqualsBuilder.reflectionEquals(args, args, false, null, true));"));
    }

    /**
     * A nested class of EqualsBuilder stores the field: stands down.
     */
    @Test
    void nestmateStoreStandsDown() throws IOException {
        assertStandsDown(with("org/apache/commons/lang3/builder/EqualsBuilder",
                "    public boolean isEquals() {",
                "    static final class Flip {\n"
                        + "        static void flip(EqualsBuilder b) { b.testRecursive = true; }\n"
                        + "    }\n"
                        + "    public boolean isEquals() {"));
    }

    /**
     * append reads the field twice: stands down.
     */
    @Test
    void secondReadStandsDown() throws IOException {
        assertStandsDown(with("org/apache/commons/lang3/builder/EqualsBuilder",
                "/*GUARD*/if (testRecursive && ", "if (testRecursive && testRecursive && "));
    }

    /**
     * A string constant naming the field (a reflective lookup by name):
     * stands down.
     */
    @Test
    void stringNamingTheFlagStandsDown() throws IOException {
        assertStandsDown(with("App", "/*EXTRA*/", "System.out.println(\"testRecursive\");"));
    }

    /**
     * The five-argument reflectionEquals passes a value that may be true:
     * stands down.
     */
    @Test
    void nonConstantRecursiveArgumentStandsDown() throws IOException {
        assertStandsDown(with("org/apache/commons/lang3/builder/EqualsBuilder", "/*CONST*/false",
                "Boolean.getBoolean(\"x\")"));
    }

    /**
     * setTestRecursive stores a value other than its parameter: stands down.
     */
    @Test
    void otherStoredValueStandsDown() throws IOException {
        assertStandsDown(with("org/apache/commons/lang3/builder/EqualsBuilder", "/*STORE*/testRecursive",
                "testRecursive || Boolean.getBoolean(\"x\")"));
    }

    /**
     * append calls reflectionAppend also when testRecursive is false:
     * stands down.
     */
    @Test
    void unguardedCallStandsDown() throws IOException {
        assertStandsDown(with("org/apache/commons/lang3/builder/EqualsBuilder",
                "/*GUARD*/if (testRecursive && !isPrimitiveOrWrapper(lhsClass))",
                "if (testRecursive || !isPrimitiveOrWrapper(lhsClass))"));
    }

    /**
     * Records, at the end, the objects getUnchecked reads from, the declaring
     * classes of its Field objects and the classes of its values, every
     * variable's objects and the call edges.
     */
    public static class Probe implements Plugin {

        static final Map<String, Set<String>> FACTS = Maps.newOrderedMap();

        static final Map<String, Set<String>> ALL = Maps.newOrderedMap();

        static final List<String> EDGES = new ArrayList<>();

        private Solver solver;

        static void clear() {
            FACTS.clear();
            ALL.clear();
            EDGES.clear();
        }

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            PointerAnalysisResult result = solver.getResult();
            JClass reflection = World.get().getClassHierarchy()
                    .getClass("org.apache.commons.lang3.builder.Reflection");
            assertNotNull(reflection);
            JMethod getUnchecked = reflection.getDeclaredMethod("getUnchecked");
            assertNotNull(getUnchecked);
            IR ir = getUnchecked.getIR();
            Set<String> fields = Sets.newOrderedSet();
            result.getPointsToSet(ir.getParam(0)).forEach(o -> fields.add(owner(o)));
            FACTS.put("fields", fields);
            FACTS.put("receivers", names(result.getPointsToSet(ir.getParam(1))));
            Set<String> values = Sets.newOrderedSet();
            ir.getReturnVars().forEach(v -> values.addAll(names(result.getPointsToSet(v))));
            FACTS.put("values", values);
            result.getCallGraph().reachableMethods().forEach(m -> {
                for (Var v : m.getIR().getVars()) {
                    ALL.put(m + "/" + v.getName(), names(result.getPointsToSet(v)));
                }
            });
            result.getCallGraph().edges().forEach(e -> EDGES.add(e.toString()));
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
