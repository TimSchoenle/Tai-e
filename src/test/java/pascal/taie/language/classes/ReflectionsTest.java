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

package pascal.taie.language.classes;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;

import javax.tools.ToolProvider;
import java.lang.reflect.Method;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * {@link Reflections#getMethods} against {@code Class.getMethods()} of the JVM
 * that runs the test, on fixture {@code InterfaceMethods}.
 */
class ReflectionsTest {

    private static final String MAIN = "InterfaceMethods";

    @TempDir
    private static Path classes;

    @BeforeAll
    static void buildWorld() {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, "-nowarn",
                "--release", "8", "-d", classes.toString(), "src/test/resources/world/" + MAIN + ".java"));
        Main.buildWorld("-cp", classes.toString(), "-m", MAIN);
    }

    /**
     * An interface has no superclass: a method of Object is among its methods
     * only if an interface declares it.
     */
    @ParameterizedTest
    @ValueSource(strings = {"Mark", "Named", "Below", "Lowest", "Plain"})
    void anInterfaceHasTheMethodsOfItsInterfaces(String name) throws Exception {
        assertEquals(run(name), all(name));
        assertEquals(run(name), byName(name));
    }

    /**
     * A public method of a class hides those of its interfaces.
     */
    @ParameterizedTest
    @ValueSource(strings = "Implements")
    void aClassHasTheMethodsOfObject(String name) throws Exception {
        assertEquals(run(name), all(name));
        assertEquals(run(name), byName(name));
    }

    private static Set<String> run(String name) throws Exception {
        try (URLClassLoader loader = new URLClassLoader(new URL[] {classes.toUri().toURL()}, null)) {
            return Arrays.stream(loader.loadClass(MAIN + "$" + name).getMethods())
                    .map(ReflectionsTest::text)
                    // of the JDK, whose version differs between the test and the world
                    .filter(m -> !m.startsWith("java.lang.Object#wait"))
                    .collect(Collectors.toCollection(TreeSet::new));
        }
    }

    private static String text(Method method) {
        return method.getDeclaringClass().getName() + "#" + method.getName()
                + Arrays.stream(method.getParameterTypes()).map(Class::getTypeName).toList();
    }

    private static Set<String> all(String name) {
        return texts(Reflections.getMethods(classOf(name)));
    }

    private static Set<String> byName(String name) {
        return texts(Stream.of("value", "toString", "equals", "hashCode", "none", "act", "own",
                        "compareTo", "annotationType", "getClass", "notify", "notifyAll")
                .flatMap(m -> Reflections.getMethods(classOf(name), m)));
    }

    private static JClass classOf(String name) {
        return World.get().getClassHierarchy().getClass(MAIN + "$" + name);
    }

    private static Set<String> texts(Stream<JMethod> methods) {
        return methods.map(m -> m.getDeclaringClass().getName() + "#" + m.getName() + m.getParamTypes())
                .filter(m -> !m.startsWith("java.lang.Object#wait"))
                .collect(Collectors.toCollection(TreeSet::new));
    }
}
