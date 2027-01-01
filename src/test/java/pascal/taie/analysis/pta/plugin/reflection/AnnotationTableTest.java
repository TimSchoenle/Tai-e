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

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.Type;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.ArrayValue;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.NestedValue;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.Value;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable.Written;

import java.io.IOException;
import java.io.InputStream;
import java.lang.annotation.Annotation;
import java.lang.annotation.ElementType;
import java.lang.annotation.Inherited;
import java.lang.annotation.Repeatable;
import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.annotation.Target;
import java.lang.reflect.Array;
import java.lang.reflect.Constructor;
import java.lang.reflect.Executable;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.lang.reflect.RecordComponent;
import java.net.URI;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link AnnotationTable} against the reflection of the JVM that runs the
 * test: the same annotations with the same values in the same order.
 */
class AnnotationTableTest {

    // ---------- the program ----------

    enum Kind {
        ONE, TWO {
            @Override
            public String toString() {
                return "another text";
            }
        }
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface Inner {
        String value() default "inner";
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface All {
        boolean aBoolean() default true;

        byte aByte() default -1;

        char aChar() default 'a';

        short aShort() default -2;

        int anInt() default 3;

        long aLong() default 4L;

        float aFloat() default Float.NaN;

        double aDouble() default -0.0;

        String aString() default "a \"text\"\twith \\ and \u2028";

        Class<?> aClass() default int[].class;

        Kind anEnum() default Kind.TWO;

        Inner anAnnotation() default @Inner;

        int[] ints() default {1, 2};

        char[] chars() default {'\'', '\n'};

        String[] strings() default {};

        Class<?>[] classes() default {void.class, Map.Entry.class};

        Kind[] enums() default {Kind.ONE, Kind.TWO};

        Inner[] annotations() default {@Inner("first"), @Inner};
    }

    @Retention(RetentionPolicy.RUNTIME)
    @Inherited
    @interface Down {
        String value();
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface Stays {
        String value();
    }

    @Retention(RetentionPolicy.CLASS)
    @interface InTheFile {
    }

    @interface WithoutRetention {
    }

    @Retention(RetentionPolicy.RUNTIME)
    @Inherited
    @Repeatable(Tags.class)
    @interface Tag {
        String value();
    }

    @Retention(RetentionPolicy.RUNTIME)
    @Inherited
    @interface Tags {
        Tag[] value();
    }

    @Down("base")
    @Stays("base")
    @Tag("base 1")
    @Tag("base 2")
    @InTheFile
    static class Base {
    }

    @Stays("child")
    static class Child extends Base {
    }

    @Down("grandchild")
    @Tag("grandchild")
    static class Grandchild extends Child {
    }

    @Down("interface")
    interface AnInterface {
    }

    static class Implements implements AnInterface {
    }

    @Tag("direct")
    @Tags({@Tag("contained 1"), @Tag("contained 2")})
    static class DirectFirst {
    }

    @Tags({@Tag("contained")})
    @Tag("direct")
    static class ContainerFirst {
    }

    record Pair(@Stays("first") int first, @All(aString = "second") String second) {
    }

    static class Members {

        @All
        int defaults;

        @All(aBoolean = false, aByte = 1, aChar = 'z', aShort = 2, anInt = -3, aLong = -4,
                aFloat = 1.5f, aDouble = Double.NEGATIVE_INFINITY, aString = "", aClass = Members.class,
                anEnum = Kind.ONE, anAnnotation = @Inner("other"), ints = {}, chars = 'x',
                strings = {"one", "two"}, classes = String[][].class, enums = {},
                annotations = @Inner("only"))
        int others;

        @InTheFile
        @WithoutRetention
        int invisible;

        @Stays("constructor")
        Members(@Stays("a parameter") int first, int second, @Tag("1") @Tag("2") int third) {
        }

        @Stays("text")
        void method(String text, @InTheFile String other) {
        }

        @Stays("number")
        void method(int number) {
        }

        class OfAnInstance {
            OfAnInstance(@Stays("behind the outer instance") String text) {
            }
        }
    }

    static Class<?> localClass() {
        class Local {
            Local(@Stays("local") String text) {
            }
        }
        return Local.class;
    }

    private static final List<Class<?>> PROGRAM = List.of(Kind.class, Inner.class, All.class,
            Down.class, Stays.class, InTheFile.class, WithoutRetention.class, Tag.class, Tags.class,
            Base.class, Child.class, Grandchild.class, AnInterface.class, Implements.class,
            DirectFirst.class, ContainerFirst.class, Pair.class, Members.class,
            Members.OfAnInstance.class, localClass(), Retention.class, Inherited.class,
            Repeatable.class, Target.class);

    // ---------- the texts to compare ----------

    /**
     * The JVM gives an annotation of a type that its module does not export,
     * but this test may not ask it for its values.
     */
    private static boolean isClosed(String type) {
        try {
            Class<?> loaded = Class.forName(type.replace('/', '.'), false, ClassLoader.getSystemClassLoader());
            return !loaded.getModule().isExported(loaded.getPackageName(), AnnotationTableTest.class.getModule());
        } catch (ClassNotFoundException e) {
            return false;
        }
    }

    private static String text(Annotation annotation) {
        if (isClosed(Type.getInternalName(annotation.annotationType()))) {
            return "@" + Type.getInternalName(annotation.annotationType()) + " closed";
        }
        try {
            Map<String, String> members = new TreeMap<>();
            for (Method member : annotation.annotationType().getDeclaredMethods()) {
                member.setAccessible(true);
                members.put(member.getName(), text(member.invoke(annotation)));
            }
            return "@" + Type.getInternalName(annotation.annotationType()) + members;
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    private static String text(Object value) {
        if (value instanceof Annotation annotation) {
            return text(annotation);
        } else if (value instanceof Class<?> type) {
            return "c:" + Type.getDescriptor(type);
        } else if (value instanceof Enum<?> constant) {
            return "e:" + Type.getDescriptor(constant.getDeclaringClass()) + "." + constant.name();
        } else if (value.getClass().isArray()) {
            List<String> elements = new ArrayList<>();
            for (int i = 0; i < Array.getLength(value); ++i) {
                elements.add(text(Array.get(value, i)));
            }
            return elements.toString();
        }
        char tag = value instanceof String ? 's' : Type.getDescriptor(
                java.lang.invoke.MethodType.methodType(value.getClass()).unwrap().returnType()).charAt(0);
        return AnnotationTable.text(new AnnotationTable.Constant(tag, value));
    }

    private static String text(AnnotationTable table, Written annotation) {
        if (isClosed(annotation.type())) {
            return "@" + annotation.type() + " closed";
        }
        Map<String, String> members = new TreeMap<>();
        table.valuesOf(annotation).forEach((name, value) -> members.put(name, text(table, value)));
        return "@" + annotation.type() + members;
    }

    private static String text(AnnotationTable table, Value value) {
        if (value instanceof NestedValue nested) {
            return text(table, nested.annotation());
        } else if (value instanceof ArrayValue array) {
            return array.values().stream().map(v -> text(table, v)).toList().toString();
        }
        return AnnotationTable.text(value);
    }

    private static List<String> texts(Annotation[] annotations) {
        return Arrays.stream(annotations).map(AnnotationTableTest::text).toList();
    }

    private static List<String> texts(AnnotationTable table, List<Written> annotations) {
        return annotations.stream().map(a -> text(table, a)).toList();
    }

    /**
     * Compares everything that is written at the class and at its members.
     *
     * @return the number of annotations of the JVM
     */
    private static int compare(AnnotationTable table, Class<?> type) {
        String name = Type.getInternalName(type);
        int count = same(type + " declared", type.getDeclaredAnnotations(), table, table.declaredOfClass(name))
                + same(type + " all", type.getAnnotations(), table, table.ofClass(name));
        for (Field field : type.getDeclaredFields()) {
            count += same(field.toString(), field.getAnnotations(), table,
                    table.ofField(name, field.getName(), Type.getDescriptor(field.getType())));
        }
        for (Method method : type.getDeclaredMethods()) {
            count += compare(table, name, method, method.getName(), Type.getMethodDescriptor(method));
            Object value = method.getDefaultValue();
            Value read = table.defaultOf(name, method.getName());
            if (type.isAnnotation()) {
                assertEquals(value == null ? "none" : text(value),
                        read == null ? "none" : text(table, read), "default of " + method);
            }
        }
        for (Constructor<?> constructor : type.getDeclaredConstructors()) {
            count += compare(table, name, constructor, "<init>", Type.getConstructorDescriptor(constructor));
        }
        if (type.isRecord()) {
            for (RecordComponent component : type.getRecordComponents()) {
                count += same(component.toString(), component.getAnnotations(), table,
                        table.ofComponent(name, component.getName()));
            }
        }
        return count;
    }

    private static int compare(AnnotationTable table, String owner, Executable executable,
                               String name, String descriptor) {
        int count = same(executable.toString(), executable.getAnnotations(), table,
                table.ofMethod(owner, name, descriptor));
        if (executable instanceof Constructor<?> && executable.getDeclaringClass().isEnum()) {
            return count; // before JDK 25 the JVM does not count name and ordinal
        }
        Annotation[][] parameters = executable.getParameterAnnotations();
        List<List<Written>> read = table.ofParameters(owner, name, descriptor);
        assertEquals(parameters.length, read.size(), "parameters of " + executable);
        for (int i = 0; i < parameters.length; ++i) {
            count += same(executable + " parameter " + i, parameters[i], table, read.get(i));
        }
        return count;
    }

    private static int same(String place, Annotation[] expected, AnnotationTable table,
                            List<Written> actual) {
        assertEquals(texts(expected), texts(table, actual), place);
        return expected.length;
    }

    private static @Nullable ClassReader classFile(ClassLoader loader, String name) {
        try (InputStream file = loader.getResourceAsStream(name + ".class")) {
            return file == null ? null : new ClassReader(file);
        } catch (IOException e) {
            throw new AssertionError(e);
        }
    }

    private static AnnotationTable table() {
        return new AnnotationTable(name -> classFile(AnnotationTableTest.class.getClassLoader(), name), false);
    }

    // ---------- the tests ----------

    @Test
    void everyPlaceOfTheProgram() {
        AnnotationTable table = table();
        int count = PROGRAM.stream().mapToInt(type -> compare(table, type)).sum();
        assertTrue(count > 60, count + " annotations");
    }

    @Test
    void byTypeWithContainersAndInheritance() {
        AnnotationTable table = table();
        int several = 0;
        for (Class<?> type : PROGRAM) {
            String name = Type.getInternalName(type);
            for (Class<? extends Annotation> asked : List.of(Tag.class, Tags.class, Down.class,
                    Stays.class, InTheFile.class)) {
                String askedName = Type.getInternalName(asked);
                Annotation[] expected = type.getAnnotationsByType(asked);
                same(type + " by " + asked, expected, table, table.byTypeOfClass(name, askedName));
                same(type + " declared by " + asked, type.getDeclaredAnnotationsByType(asked), table,
                        table.byType(table.declaredOfClass(name), askedName));
                several += expected.length > 1 ? 1 : 0;
            }
        }
        assertEquals(4, several, "classes with several annotations of one type");
        Constructor<?> constructor = Members.class.getDeclaredConstructors()[0];
        assertEquals(List.of("@" + Type.getInternalName(Tag.class) + "{value=\"1\"}",
                        "@" + Type.getInternalName(Tag.class) + "{value=\"2\"}"),
                texts(constructor.getParameters()[2].getAnnotationsByType(Tag.class)));
        same("third parameter", constructor.getParameters()[2].getAnnotationsByType(Tag.class), table,
                table.byType(table.ofParameters(Type.getInternalName(Members.class), "<init>",
                        Type.getConstructorDescriptor(constructor)).get(2), Type.getInternalName(Tag.class)));
    }

    /**
     * The JVM leaves out an annotation whose type it does not find.
     */
    @Test
    void aTypeWithoutAClass() throws ClassNotFoundException {
        Set<String> hidden = Set.of(Stays.class.getName());
        ClassLoader without = new ClassLoader(null) {
            @Override
            protected Class<?> findClass(String name) throws ClassNotFoundException {
                String prefix = AnnotationTableTest.class.getName();
                ClassReader file = hidden.contains(name) || !name.startsWith(prefix) ? null
                        : classFile(AnnotationTableTest.class.getClassLoader(), name.replace('.', '/'));
                if (file == null) {
                    throw new ClassNotFoundException(name);
                }
                return defineClass(name, file.b, 0, file.b.length);
            }
        };
        AnnotationTable table = new AnnotationTable(name -> hidden.contains(name.replace('/', '.'))
                ? null : classFile(AnnotationTableTest.class.getClassLoader(), name), false);
        for (Class<?> each : List.of(Base.class, Child.class, Members.class, Pair.class)) {
            compare(table, Class.forName(each.getName(), false, without));
        }
        assertEquals("no class", table.leftOut(Type.getInternalName(Stays.class)));
        assertEquals("no annotation type", table.leftOut(Type.getInternalName(Base.class)));
        assertEquals("retention CLASS", table.leftOut(Type.getInternalName(InTheFile.class)));
        assertEquals("retention CLASS", table.leftOut(Type.getInternalName(WithoutRetention.class)));
    }

    /**
     * Every class of java.base: annotations nobody wrote for this test.
     */
    @Test
    void everyClassOfJavaBase() throws IOException {
        AnnotationTable table = new AnnotationTable(name -> classFile(ClassLoader.getSystemClassLoader(), name),
                false);
        Path base = FileSystems.getFileSystem(URI.create("jrt:/")).getPath("/modules/java.base");
        List<String> names;
        try (Stream<Path> files = Files.walk(base)) {
            names = files.map(file -> base.relativize(file).toString())
                    .filter(file -> file.endsWith(".class") && !file.equals("module-info.class"))
                    .map(file -> file.substring(0, file.length() - ".class".length())).sorted().toList();
        }
        int count = 0;
        List<String> notLoaded = new ArrayList<>();
        for (String name : names) {
            Class<?> type;
            try {
                type = Class.forName(name.replace('/', '.'), false, null);
                type.getDeclaredMethods();
            } catch (ClassNotFoundException | LinkageError e) {
                notLoaded.add(name + ": " + e);
                continue;
            }
            count += compare(table, type);
        }
        assertTrue(names.size() > 6000, names.size() + " classes");
        assertTrue(count > 4500, count + " annotations");
        assertTrue(notLoaded.size() < 20, notLoaded::toString);
    }

    /**
     * The rows hold every annotation of the class files, the left out ones
     * with the reason, and a text can be read back from them.
     */
    @Test
    void theRowsAreComplete() {
        String members = Type.getInternalName(Members.class);
        List<String> rows = table().rows(List.of(members, Type.getInternalName(All.class)));
        assertEquals(rows.stream().sorted().toList(), rows, "order");
        Map<String, Long> kinds = rows.stream().collect(Collectors.groupingBy(
                row -> row.substring(0, row.indexOf('\t')), TreeMap::new, Collectors.counting()));
        // All: its retention and 18 defaults. Members: two visible fields, a constructor, two
        // methods, one annotation at its first parameter and one container at its third;
        // what stands in RuntimeInvisibleAnnotations is no row
        assertEquals(Map.of("class", 1L, "default", 18L, "field", 2L, "method", 3L, "parameter", 2L), kinds);
        assertTrue(rows.stream().allMatch(row -> row.split("\t", -1).length == 7), rows::toString);
        String text = rows.stream().filter(row -> row.startsWith("default\t") && row.contains("\taString\t"))
                .findFirst().orElse(null);
        assertNotNull(text);
        assertTrue(text.endsWith("\t\"a \\\"text\\\"\\u0009with \\\\ and \\u2028\""), text);
        assertTrue(rows.stream().anyMatch(row -> row.startsWith("parameter\t" + members + "\t<init>(III)V\t2\t")),
                rows::toString);
        AnnotationTable without = new AnnotationTable(name -> name.equals(Type.getInternalName(Stays.class))
                ? null : classFile(AnnotationTableTest.class.getClassLoader(), name), false);
        assertEquals(4, without.rows(List.of(members)).stream()
                .filter(row -> row.contains("\tno class\t")).count(), "left out");
    }

    /**
     * A list of enum constants of the JDK.
     */
    @Retention(RetentionPolicy.RUNTIME)
    @interface Names {
        Class<?> value() default Thread[].class;

        Inner inner() default @Inner;
    }

    @Names(Process.class)
    record Naming(@Names(Runtime.class) @Stays("a") Object component) {

        @Names(int.class)
        static Object field;

        @SuppressWarnings("unused")
        void method(@Names(ThreadGroup.class) Object parameter) {
        }
    }

    @Test
    void theClassesThatAClassNamesByItsAnnotations() {
        ClassLoader loader = AnnotationTableTest.class.getClassLoader();
        Set<String> names = AnnotationTable.classesNamedIn(classFile(loader, Type.getInternalName(Naming.class)),
                false);
        assertTrue(names.containsAll(List.of(Names.class.getName(), "java.lang.Process", "java.lang.Runtime",
                "java.lang.ThreadGroup", AnnotationTableTest.class.getPackageName() + ".package-info")), names::toString);
        assertTrue(names.stream().noneMatch(name -> name.equals("int") || name.contains("/")), names::toString);
        names = AnnotationTable.classesNamedIn(classFile(loader, Type.getInternalName(Names.class)),
                false);
        assertTrue(names.containsAll(List.of("java.lang.Thread", Inner.class.getName(), Retention.class.getName(),
                RetentionPolicy.class.getName())), names::toString);
    }

    @Retention(RetentionPolicy.RUNTIME)
    @Target({ElementType.TYPE_USE, ElementType.TYPE_PARAMETER})
    @interface OnType {
        Class<?> value();
    }

    @Retention(RetentionPolicy.CLASS)
    @Target(ElementType.TYPE_USE)
    @interface OnTypeInTheFile {
    }

    record Typed<@OnType(Process.class) T extends @OnType(Runtime.class) Object>(
            @OnType(ThreadGroup.class) @OnTypeInTheFile Object component) implements @OnType(Thread.class) Runnable {

        static @OnType(Integer.class) Object field;

        @Override
        public void run() {
            Object local = (@OnType(Long.class) Object) field;
            field = local;
        }

        <@OnType(Short.class) U> List<@OnType(Byte.class) U> method(@OnType(Float.class) Object one) {
            return List.of();
        }
    }

    /**
     * Every place outside a method body, with the option only.
     */
    @Test
    void theTypeAnnotations() {
        String name = Type.getInternalName(Typed.class);
        AnnotationTable with = new AnnotationTable(
                each -> classFile(AnnotationTableTest.class.getClassLoader(), each), true);
        Map<String, Set<String>> found = new TreeMap<>();
        for (String row : with.rows(List.of(name))) {
            String[] cells = row.split("\t", -1);
            if (cells[0].endsWith("-type")) {
                assertEquals("given", cells[5], row);
                found.computeIfAbsent(cells[0], k -> new TreeSet<>())
                        .add(cells[6].replaceAll(".*java/lang/(\\w+);.*", "$1"));
            }
        }
        // javac writes that of a component to its field, accessor and constructor, too
        assertEquals(Map.of("class-type", Set.of("Process", "Runtime", "Thread"),
                "field-type", Set.of("Integer", "ThreadGroup"),
                "method-type", Set.of("Byte", "Float", "Short", "ThreadGroup"),
                "component-type", Set.of("ThreadGroup")), found);
        assertEquals(List.of(), table().rows(List.of(name)).stream().filter(row -> row.contains("-type\t")).toList());
        assertEquals(List.of(), table().onTypesIn(name));
        assertTrue(with.onTypesIn(name).size() > 8);
        ClassReader file = classFile(AnnotationTableTest.class.getClassLoader(), name);
        assertTrue(AnnotationTable.classesNamedIn(file, true).contains("java.lang.Process"));
        assertTrue(!AnnotationTable.classesNamedIn(file, false).contains("java.lang.Process"));
    }

    @Test
    void aTargetIsGiven() {
        assertEquals(1, table().declaredOfClass(Type.getInternalName(Repeatable.class)).stream()
                .filter(a -> a.type().equals(Type.getInternalName(Target.class))
                        && AnnotationTable.text(a.members().get("value")).contains(ElementType.ANNOTATION_TYPE.name()))
                .count());
    }
}
