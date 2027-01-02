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
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.frontend.java.closedworld.ResourceClassLists.Format;
import pascal.taie.util.collection.Maps;

import javax.tools.ToolProvider;
import java.io.ByteArrayOutputStream;
import java.io.DataOutputStream;
import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.jar.JarEntry;
import java.util.jar.JarOutputStream;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code resource-class-lists}: a small copy of the loading class of
 * Log4j 2 loads the classes that the plug-in files of two jars name. No
 * class refers to the plug-ins.
 */
class ResourceClassListModelTest {

    private static final String REGISTRY = Format.LOG4J_PLUGINS.loader();

    private static final String ON = "resource-class-lists:true;";

    private static final String PROVIDERS = "service-loader-providers:true;service-loader-world-services:true;";

    @TempDir
    Path dir;

    @AfterEach
    void reset() {
        ServiceLoaderModel.setTestServices(null);
        World.reset();
    }

    private static Map<String, String> sources() {
        Map<String, String> s = Maps.newLinkedHashMap();
        s.put(REGISTRY.replace('.', '/'), """
                package org.apache.logging.log4j.core.config.plugins.util;
                import java.io.*;
                import java.net.URL;
                import java.util.*;
                public class PluginRegistry {
                    public static Map<String, List<Class<?>>> load() {
                        return new PluginRegistry().decodeCacheFiles(PluginRegistry.class.getClassLoader());
                    }
                    private Map<String, List<Class<?>>> decodeCacheFiles(ClassLoader loader) {
                        Map<String, List<Class<?>>> all = new HashMap<>();
                        try {
                            Enumeration<URL> files = loader.getResources("FILE");
                            while (files.hasMoreElements()) {
                                try (DataInputStream in = new DataInputStream(files.nextElement().openStream())) {
                                    List<Class<?>> classes = new ArrayList<>();
                                    all.put(in.readUTF(), classes);
                                    classes.add(loader.loadClass(in.readUTF()));
                                }
                            }
                        } catch (IOException | ClassNotFoundException e) {
                            return all;
                        }
                        return all;
                    }
                }
                """.replace("FILE", Format.LOG4J_PLUGINS.resource()));
        s.put("rl/Plugin", "package rl; public interface Plugin { void work(); }\n");
        s.put("rl/App", """
                package rl;
                public class App {
                    public static void main(String[] args) throws Exception {
                        for (java.util.List<Class<?>> classes
                                : org.apache.logging.log4j.core.config.plugins.util.PluginRegistry.load().values()) {
                            for (Class<?> c : classes) {
                                for (java.lang.reflect.Method m : c.getDeclaredMethods()) {
                                    if (m.getName().equals("create")) {
                                        ((Plugin) m.invoke(null)).work();
                                    }
                                }
                            }
                        }
                    }
                }
                """);
        for (String name : List.of("First", "Second", "Unnamed")) {
            s.put("rl/impl/" + name, """
                    package rl.impl;
                    public class NAME implements rl.Plugin {
                        private NAME() { }
                        public static NAME create() { return new NAME(); }
                        public void work() { }
                    }
                    """.replace("NAME", name));
        }
        return s;
    }

    /**
     * A plug-in file with one category and the named classes.
     */
    private static byte[] file(String... names) throws IOException {
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (DataOutputStream out = new DataOutputStream(bytes)) {
            out.writeInt(1);
            out.writeUTF("core");
            out.writeInt(names.length);
            for (String name : names) {
                out.writeUTF(name.toLowerCase());
                out.writeUTF(name);
                out.writeUTF(name);
                out.writeBoolean(false);
                out.writeBoolean(true);
            }
        }
        return bytes.toByteArray();
    }

    private String compile(Map<String, String> sources, byte[] first, byte[] second) throws IOException {
        Path out = Files.createDirectories(dir.resolve("out"));
        List<String> args = new ArrayList<>(List.of("-d", out.toString(), "-nowarn"));
        for (Map.Entry<String, String> e : sources.entrySet()) {
            Path file = dir.resolve("src/" + e.getKey() + ".java");
            Files.createDirectories(file.getParent());
            Files.writeString(file, e.getValue());
            args.add(file.toString());
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, args.toArray(String[]::new)));
        return jar(out, "app.jar", false, first) + File.pathSeparator + jar(out, "lib.jar", true, second);
    }

    private Path jar(Path root, String name, boolean impl, byte[] list) throws IOException {
        Path jar = dir.resolve(name);
        try (JarOutputStream out = new JarOutputStream(Files.newOutputStream(jar));
             Stream<Path> files = Files.walk(root)) {
            for (Path file : files.filter(Files::isRegularFile).sorted().toList()) {
                String entry = root.relativize(file).toString().replace('\\', '/');
                if (entry.startsWith("rl/impl/") == impl) {
                    out.putNextEntry(new JarEntry(entry));
                    out.write(Files.readAllBytes(file));
                    out.closeEntry();
                }
            }
            out.putNextEntry(new JarEntry(Format.LOG4J_PLUGINS.resource()));
            out.write(list);
            out.closeEntry();
        }
        return jar;
    }

    private static PointerAnalysisResult solve(String classPath, String options) {
        Main.main("-cp", classPath, "-m", "rl.App", "-a",
                "pta=implicit-entries:false;only-app:false;"
                        + "reflection-inference:string-constant;reflection-members:true;" + options);
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static boolean reached(PointerAnalysisResult result, String method) {
        return result.getCallGraph().reachableMethods().anyMatch(m -> m.toString().equals(method));
    }

    private static boolean works(PointerAnalysisResult result, String name) {
        return result.getCallGraph().edges().anyMatch(e ->
                e.getCallSite().getContainer().toString().equals("<rl.App: void main(java.lang.String[])>")
                        && e.getCallee().toString().equals("<rl.impl." + name + ": void work()>"));
    }

    private static boolean inWorld(String name) {
        return World.get().getClassHierarchy().getClass(name) != null;
    }

    private static Set<String> leftOut(PointerAnalysisResult result) {
        return result.getResult(ResourceClassListModel.LEFT_OUT_KEY);
    }

    @Test
    void offAddsNothing() throws IOException {
        PointerAnalysisResult result = solve(
                compile(sources(), file("rl.impl.First"), file("rl.impl.Second")), "");
        assertFalse(inWorld("rl.impl.First"));
        assertFalse(works(result, "First"));
        assertFalse(result.hasResult(ResourceClassListModel.LEFT_OUT_KEY));
    }

    /**
     * The files of both jars count, and a class that none of them names
     * stays out of the world.
     */
    @Test
    void theNamedClassesOfEveryFileAreLoaded() throws IOException {
        PointerAnalysisResult result = solve(
                compile(sources(), file("rl.impl.First"), file("rl.impl.Second", "rl.impl.First")), ON);
        for (String name : List.of("First", "Second")) {
            assertTrue(reached(result, "<rl.impl." + name + ": rl.impl." + name + " create()>"), name);
            assertTrue(works(result, name), name);
        }
        assertFalse(inWorld("rl.impl.Unnamed"));
        assertEquals(Set.of(), leftOut(result));
    }

    /**
     * Beside the providers of ServiceLoader, which join the world the same
     * way.
     */
    @Test
    void theOptionWorksBesideTheServiceProviders() throws IOException {
        ServiceLoaderModel.setTestServices(Set.of());
        PointerAnalysisResult result = solve(
                compile(sources(), file("rl.impl.First"), file("rl.impl.Second")), ON + PROVIDERS);
        assertTrue(works(result, "First"));
        assertTrue(works(result, "Second"));
    }

    @Test
    void aNamedClassThatIsMissingIsReported() throws IOException {
        PointerAnalysisResult result = solve(
                compile(sources(), file("rl.impl.First", "rl.impl.Gone"), file()), ON);
        assertTrue(works(result, "First"));
        assertEquals(Set.of("rl.impl.Gone"), leftOut(result));
        assertFalse(inWorld("rl.impl.Gone"));
    }

    /**
     * Without the loading class in the world nothing joins.
     */
    @Test
    void theClassesJoinOnlyWithTheirLoader() throws IOException {
        Map<String, String> sources = sources();
        sources.put("rl/App", "package rl; public class App { public static void main(String[] args) { } }\n");
        solve(compile(sources, file("rl.impl.First"), file("rl.impl.Second")), ON);
        assertFalse(inWorld(REGISTRY));
        assertFalse(inWorld("rl.impl.First"));
    }

    /**
     * A file cut off in the middle, and one with more than it says: the
     * format stands down, no class of any file is given.
     */
    @Test
    void aFileThatCannotBeReadStandsDown() throws IOException {
        byte[] whole = file("rl.impl.First");
        for (byte[] broken : List.of(Arrays.copyOf(whole, whole.length - 1),
                Arrays.copyOf(whole, whole.length + 1))) {
            PointerAnalysisResult result = solve(compile(sources(), file("rl.impl.Second"), broken), ON);
            assertFalse(works(result, "First"));
            assertFalse(works(result, "Second"));
            assertNotNull(World.get().getClassHierarchy().getClass(REGISTRY));
            World.reset();
        }
    }

    /**
     * Two calls of loadClass in the loading method are not the shape known.
     */
    @Test
    void anotherShapeOfTheLoadingMethodStandsDown() throws IOException {
        Map<String, String> sources = sources();
        sources.computeIfPresent(REGISTRY.replace('.', '/'), (name, text) ->
                text.replace("Map<String, List<Class<?>>> all = new HashMap<>();",
                        "Map<String, List<Class<?>>> all = new HashMap<>();\n"
                                + "try { loader.loadClass(\"rl.Plugin\").getName(); }"
                                + " catch (ClassNotFoundException e) { return all; }"));
        PointerAnalysisResult result = solve(
                compile(sources, file("rl.impl.First"), file("rl.impl.Second")), ON);
        assertFalse(works(result, "First"));
    }
}
