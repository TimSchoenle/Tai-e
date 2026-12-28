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

package pascal.taie.analysis.pta.core.cs.selector;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Set;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * An application of one class that calls a library of one class, each
 * compiled to a class path entry of its own.
 */
class ApplicationMethodsTest {

    @TempDir
    private static Path dir;

    private static String sources;

    private static String app;

    private static String library;

    @BeforeAll
    static void compile() throws IOException {
        sources = Files.createDirectory(dir.resolve("sources")).toString();
        app = dir.resolve("app").toString();
        library = dir.resolve("library").toString();
        compile(dir.resolve("Library.java"), library, "public class Library {"
                + " public static Object make() { return new Object(); } }");
        compile(Path.of(sources, "App.java"), app, "public class App {"
                + " public static void main(String[] args) { Library.make().toString(); } }");
    }

    private static void compile(Path source, String out, String text) throws IOException {
        Files.writeString(source, text);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-d", out, "-cp", library, source.toString()));
    }

    /**
     * Not {@code JClass.isApplication}: it holds for the library too.
     */
    @Test
    void theClassPathEntryTells() {
        load(app);
        assertTrue(method("Library", "make").isApplication());
        ApplicationMethods methods = new ApplicationMethods(List.of(app), List.of(library));
        assertEquals(List.of(true, false, false), answers(methods));
        assertEquals(Set.of(), methods.unknown());
    }

    @Test
    void anEntryOfNeitherClassPathIsNamed() {
        load(app);
        ApplicationMethods methods = new ApplicationMethods(List.of(app), List.of());
        assertEquals(List.of(true, true, false), answers(methods));
        assertEquals(Set.of("Library"), methods.unknown());
    }

    /**
     * A class compiled from a source file has no recorded origin.
     */
    @Test
    void aClassWithoutOriginIsNamed() {
        load(sources);
        ApplicationMethods methods = new ApplicationMethods(List.of(sources), List.of(library));
        assertEquals(List.of(true, false, false), answers(methods));
        assertEquals(Set.of("App"), methods.unknown());
    }

    @Test
    void withoutAnApplicationClassPathAllOutsideTheJreAreOfTheApplication() {
        load(app);
        ApplicationMethods methods = new ApplicationMethods(List.of(), List.of(library));
        assertEquals(List.of(true, true, false), answers(methods));
        assertEquals(Set.of(), methods.unknown());
    }

    private static void load(String application) {
        Main.main("-cp", library, "-acp", application, "-m", "App",
                "-a", "pta=cs:ci;implicit-entries:false;only-app:true;");
    }

    private static JMethod method(String className, String name) {
        return World.get().getClassHierarchy().getClass(className).getDeclaredMethod(name);
    }

    /**
     * @return the answers for a method of the application, the library and
     * the JRE
     */
    private static List<Boolean> answers(ApplicationMethods methods) {
        return Stream.of(method("App", "main"), method("Library", "make"),
                method("java.lang.Object", "toString")).map(methods::test).toList();
    }
}
