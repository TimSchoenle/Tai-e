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
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.ConstantDynamic;
import org.objectweb.asm.Handle;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.ModuleVisitor;
import org.objectweb.asm.Opcodes;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.frontend.java.closedworld.ServiceProviders;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.util.collection.Maps;

import javax.tools.ToolProvider;
import java.io.File;
import java.io.IOException;
import java.lang.module.ModuleDescriptor;
import java.lang.module.ModuleFinder;
import java.lang.module.ModuleReference;
import java.nio.charset.StandardCharsets;
import java.nio.file.FileSystem;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.jar.JarEntry;
import java.util.jar.JarOutputStream;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code service-loader-providers} (lane s118 sl2): app.jar holds the
 * program (package {@code sv}), lib.jar the providers ({@code sv.impl}, no
 * class references them) and their {@code META-INF/services} files.
 */
class ServiceLoaderModelTest {

    private static final String HELLO = "sv.impl.Hello";

    private static final String BYE = "sv.impl.Bye";

    private static final String MAIN = "<sv.App: void main(java.lang.String[])>";

    private static final String ON = "service-loader-providers:true;";

    private static final String WORLD_SERVICES = "service-loader-world-services:true;";

    @TempDir
    Path dir;

    private int compiles;

    /**
     * Only the fixture's services give providers: with every service of the
     * analysed JDK given, a fixture reaches about 95k methods (lane sl2 t1).
     */
    @BeforeEach
    void onlyFixtureServices() {
        ServiceLoaderModel.setTestServices(Set.of("sv.Greeter", "sv.Other"));
    }

    @AfterEach
    void reset() {
        ServiceLoaderModel.setTestAnchors(null);
        ServiceLoaderModel.setTestServices(null);
        Probe.setup = null;
        World.reset();
    }

    private static Map<String, String> sources(String mainBody) {
        Map<String, String> s = Maps.newMap();
        s.put("sv/App", """
                package sv;
                import java.util.ServiceLoader;
                public class App {
                    public static void main(String[] args) throws Exception {
                        BODY
                    }
                }
                """.replace("BODY", mainBody));
        s.put("sv/Greeter", "package sv; public interface Greeter { void greet(); }\n");
        s.put("sv/Other", "package sv; public interface Other { void other(); }\n");
        s.put("sv/impl/Hello", """
                package sv.impl;
                public class Hello implements sv.Greeter {
                    public Hello() { }
                    public void greet() { }
                }
                """);
        s.put("sv/impl/Bye", """
                package sv.impl;
                public class Bye implements sv.Other {
                    public Bye() { }
                    public void other() { }
                }
                """);
        return s;
    }

    private static final String LOAD_GREETERS =
            "for (Greeter g : ServiceLoader.load(Greeter.class)) { g.greet(); }";

    private record Fixture(Path app, Path lib) {
    }

    /**
     * Compiles the sources into app.jar (package sv) and lib.jar (sv.impl
     * and the services files of Greeter and Other).
     */
    private Fixture compile(Map<String, String> sources) throws IOException {
        return compile(sources, Map.of());
    }

    /**
     * As {@link #compile(Map)}, then replaces the class files of
     * {@code classes} (internal name to class file) before the jars are made.
     */
    private Fixture compile(Map<String, String> sources, Map<String, byte[]> classes) throws IOException {
        Path root = dir.resolve("c" + compiles++);
        Path out = root.resolve("out");
        Files.createDirectories(out);
        List<String> args = new ArrayList<>(List.of("-d", out.toString(), "-nowarn",
                "--add-exports", "java.base/sun.reflect.misc=ALL-UNNAMED"));
        for (Map.Entry<String, String> e : sources.entrySet()) {
            Path file = root.resolve("src/" + e.getKey() + ".java");
            Files.createDirectories(file.getParent());
            Files.writeString(file, e.getValue());
            args.add(file.toString());
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                args.toArray(String[]::new)));
        for (Map.Entry<String, byte[]> e : classes.entrySet()) {
            Files.write(out.resolve(e.getKey() + ".class"), e.getValue());
        }
        Map<String, byte[]> services = Maps.newMap();
        services.put("META-INF/services/sv.Greeter", (HELLO + "\n").getBytes(StandardCharsets.UTF_8));
        services.put("META-INF/services/sv.Other",
                ("# the other one\n  " + BYE + "  # trailing\n\n").getBytes(StandardCharsets.UTF_8));
        Path app = jar(out, root.resolve("app.jar"), false, Map.of());
        Path lib = jar(out, root.resolve("lib.jar"), true, services);
        return new Fixture(app, lib);
    }

    private static Path jar(Path root, Path jar, boolean impl, Map<String, byte[]> extra) throws IOException {
        try (JarOutputStream out = new JarOutputStream(Files.newOutputStream(jar));
             Stream<Path> files = Files.walk(root)) {
            for (Path f : files.filter(p -> p.toString().endsWith(".class")).sorted().toList()) {
                String name = root.relativize(f).toString().replace('\\', '/');
                if (name.startsWith("sv/impl/") == impl) {
                    out.putNextEntry(new JarEntry(name));
                    out.write(Files.readAllBytes(f));
                    out.closeEntry();
                }
            }
            for (Map.Entry<String, byte[]> e : extra.entrySet()) {
                out.putNextEntry(new JarEntry(e.getKey()));
                out.write(e.getValue());
                out.closeEntry();
            }
        }
        return jar;
    }

    private static PointerAnalysisResult solve(Fixture f, String options) {
        Main.main("-cp", f.app() + File.pathSeparator + f.lib(), "-m", "sv.App", "-a",
                "pta=implicit-entries:false;only-app:false;"
                        + "reflection-inference:string-constant;reflection-members:true;" + options
                        + "plugins:[" + Probe.class.getName() + "];");
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return whether a variable of a reachable method whose signature starts
     * with {@code method} points to an object of {@code type} whose string
     * form contains {@code text}
     */
    private static boolean holds(PointerAnalysisResult result, String method, String type, String text) {
        return result.getCallGraph().reachableMethods()
                .filter(m -> m.toString().startsWith(method))
                .anyMatch(m -> m.getIR().getVars().stream().anyMatch(v ->
                        result.getPointsToSet(v).stream().anyMatch(o ->
                                o.getType().getName().equals(type) && o.toString().contains(text))));
    }

    /**
     * @return whether any variable points to an object of {@code type}
     */
    private static boolean anyHolds(PointerAnalysisResult result, String type) {
        return holds(result, "", type, "");
    }

    private static boolean edge(PointerAnalysisResult result, String caller, String callee) {
        return result.getCallGraph().edges().anyMatch(e ->
                e.getCallSite().getContainer().toString().equals(caller)
                        && e.getCallee().toString().equals(callee));
    }

    private static boolean inWorld(String name) {
        return World.get().getClassHierarchy().getClass(name) != null;
    }

    private static boolean classObjectAt(PointerAnalysisResult result, String anchor, String provider) {
        return holds(result, anchor, "java.lang.Class", provider);
    }

    /**
     * (i) Off: no provider class joins the world, no provider object.
     */
    @Test
    void offAddsNothing() throws IOException {
        Fixture f = compile(sources(LOAD_GREETERS));
        PointerAnalysisResult result = solve(f, "");
        assertFalse(World.get().hasResult(ServiceProviders.RESULT_KEY));
        assertNull(Probe.setup);
        assertFalse(inWorld(HELLO));
        assertFalse(anyHolds(result, HELLO));
        assertFalse(edge(result, MAIN, "<sv.impl.Hello: void greet()>"));
    }

    /**
     * (ii) On: the unreferenced provider of the loaded service is a root of
     * the world, its Class object reaches the class path loading call, its
     * object is made at the iteration and the call through the service
     * interface reaches it; the provider of the service never loaded gets no
     * object.
     */
    @Test
    void onMakesTheProviderOfTheLoadedService() throws IOException {
        Fixture f = compile(sources(LOAD_GREETERS));
        PointerAnalysisResult result = solve(f, ON);
        assertNotNull(Probe.setup);
        assertNull(Probe.setup.standDownReason());
        assertTrue(inWorld(HELLO));
        assertTrue(inWorld(BYE), "every provider is a root");
        assertTrue(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, HELLO));
        assertTrue(holds(result, MAIN, HELLO, ""));
        assertTrue(edge(result, MAIN, "<sv.impl.Hello: void greet()>"));
        assertFalse(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, BYE));
        assertFalse(anyHolds(result, BYE));
    }

    /**
     * (lane s120 fx89) Option {@code service-loader-world-services}: the
     * provider of the loaded service joins the world and is made as without
     * the option; the provider of a service that no class of the world
     * references or names stays out.
     */
    @Test
    void aProviderJoinsTheWorldWithItsService() throws IOException {
        Fixture f = compile(sources(LOAD_GREETERS));
        PointerAnalysisResult result = solve(f, ON + WORLD_SERVICES);
        assertNull(Probe.setup.standDownReason());
        assertTrue(inWorld(HELLO));
        assertTrue(edge(result, MAIN, "<sv.impl.Hello: void greet()>"));
        assertFalse(inWorld("sv.Other"));
        assertFalse(inWorld(BYE));
    }

    /**
     * (lane s120 sv1) A service of the JDK that only the generated module
     * descriptors of the image name brings no provider.
     */
    @Test
    void aServiceThatOnlyModuleDescriptorsNameBringsNoProvider() throws IOException {
        solve(compile(sources(LOAD_GREETERS)), ON + WORLD_SERVICES);
        assertFalse(inWorld("sun.jvmstat.perfdata.monitor.protocol.local.MonitoredHostLocalService"));
    }

    /**
     * (lane s120 fx89) A service that only a provider references joins with
     * that provider, and its own provider after it.
     */
    @Test
    void aServiceThatAProviderLoadsBringsItsProviders() throws IOException {
        Map<String, String> sources = sources(LOAD_GREETERS);
        sources.put("sv/impl/Hello", """
                package sv.impl;
                public class Hello implements sv.Greeter {
                    public Hello() { }
                    public void greet() {
                        for (sv.Other o : java.util.ServiceLoader.load(sv.Other.class)) { o.other(); }
                    }
                }
                """);
        PointerAnalysisResult result = solve(compile(sources), ON + WORLD_SERVICES);
        assertTrue(inWorld(BYE));
        assertTrue(edge(result, "<sv.impl.Hello: void greet()>", "<sv.impl.Bye: void other()>"));
    }

    /**
     * Option {@code class-start-exceptions}: ServiceLoader makes the provider
     * by its constructor object, so the errors of the provider's failed start
     * reach the handler there; the loop of the program gets them as the cause
     * of a {@code ServiceConfigurationError}.
     */
    @Test
    void theFailedStartOfAProviderReachesTheHandlerOfTheLoader() throws IOException {
        Map<String, String> sources = sources(LOAD_GREETERS);
        sources.put("sv/impl/Hello", """
                package sv.impl;
                public class Hello implements sv.Greeter {
                    static int zero;
                    static { if (zero == 0) { throw new IllegalStateException(); } }
                    public Hello() { }
                    public void greet() { }
                }
                """);
        Fixture fixture = compile(sources);
        String maker = "<java.util.ServiceLoader$ProviderImpl: java.lang.Object newInstance()>";
        for (boolean isOn : new boolean[]{true, false}) {
            PointerAnalysisResult result = solve(fixture, ON + "class-start-exceptions:" + isOn + ";");
            for (String error : List.of("java.lang.ExceptionInInitializerError",
                    "java.lang.NoClassDefFoundError")) {
                assertEquals(isOn, holds(result, maker, error, HELLO), error + " " + isOn);
            }
        }
    }

    /**
     * (lane s120 fx89) A service that only a constant string names is a
     * service of the world.
     */
    @Test
    void aServiceThatAConstantNamesBringsItsProviders() throws IOException {
        PointerAnalysisResult result = solve(compile(sources("""
                Class<?> c = Class.forName("sv.Other");
                for (Object o : ServiceLoader.load(c)) { o.hashCode(); }
                """)), ON + WORLD_SERVICES);
        assertTrue(inWorld(BYE));
        assertTrue(holds(result, MAIN, BYE, ""));
        assertFalse(inWorld(HELLO));
    }

    /**
     * (lane s120 fx89, review) A service whose constant name reaches
     * Class.forName through a parameter is an unknown class there, but its
     * providers are in the world and are given.
     */
    @Test
    void aConstantPassedToAnotherMethodBringsTheProviders() throws IOException {
        Map<String, String> sources = sources("for (Object o : ServiceLoader.load(Names.find(\"sv.Other\"))) { o.hashCode(); }");
        sources.put("sv/Names", """
                package sv;
                class Names {
                    static Class<?> find(String name) throws Exception { return Class.forName(name); }
                }
                """);
        PointerAnalysisResult result = solve(compile(sources), ON + WORLD_SERVICES);
        assertTrue(inWorld(BYE));
        assertTrue(holds(result, MAIN, BYE, ""));
        assertFalse(inWorld(HELLO));
    }

    /**
     * (lane s120 fx89, review) The limit of the option: a service whose name
     * is built at run time gives the providers in the world only.
     */
    @Test
    void aNameBuiltAtRunTimeGivesOnlyTheProvidersInTheWorld() throws IOException {
        String body = """
                System.out.println(Greeter.class);
                for (Object o : ServiceLoader.load(Class.forName("sv." + args[0]))) { o.hashCode(); }
                """;
        PointerAnalysisResult all = solve(compile(sources(body)), ON);
        assertTrue(holds(all, MAIN, BYE, ""));
        PointerAnalysisResult world = solve(compile(sources(body)), ON + WORLD_SERVICES);
        assertTrue(holds(world, MAIN, HELLO, ""));
        assertFalse(inWorld(BYE));
        assertEquals(Set.of(BYE), world.getResult(ServiceLoaderModel.LEFT_OUT_KEY));
    }

    /**
     * (lane s120 sv2) A service whose class file the class path lacks joins
     * no world, so its provider was missing for every unknown service; with
     * option {@code service-loader-caller-uses} or
     * {@code service-loader-site-contexts} the provider is a root.
     */
    @ParameterizedTest
    @ValueSource(strings = {
            "for (Object o : ServiceLoader.load(Class.forName(args[0]))) { o.hashCode(); }",
            "Class<?> c = Class.forName(args[0]); if (Greeter.class.isAssignableFrom(c)) {"
                    + " for (Object o : ServiceLoader.load(c)) { o.hashCode(); } }"})
    void theProviderOfAServiceWithoutAClassFileIsARoot(String load) throws IOException {
        Fixture f = compile(sources("System.out.println(Greeter.class);\n" + load));
        try (FileSystem app = FileSystems.newFileSystem(f.app())) {
            Files.delete(app.getPath("sv/Other.class"));
        }
        PointerAnalysisResult off = solve(f, ON + WORLD_SERVICES);
        assertFalse(inWorld(BYE));
        assertEquals(Set.of(BYE), off.getResult(ServiceLoaderModel.LEFT_OUT_KEY));
        for (String option : List.of("pfg-transfer-union:true;service-loader-caller-uses:true;", SITES)) {
            PointerAnalysisResult on = solve(f, ON + WORLD_SERVICES + option);
            assertTrue(holds(on, MAIN, HELLO, ""));
            assertTrue(holds(on, MAIN, BYE, ""));
            assertEquals(Set.of(), on.getResult(ServiceLoaderModel.LEFT_OUT_KEY));
        }
    }

    /**
     * (lane s120 sv1) No provider is reported when the world has those of
     * every service seen, though it lacks the provider of another service.
     */
    @Test
    void noProviderIsLeftOutOfTheServicesSeen() throws IOException {
        PointerAnalysisResult result = solve(compile(sources(LOAD_GREETERS)), ON + WORLD_SERVICES);
        assertTrue(holds(result, MAIN, HELLO, ""), "the loaded service was seen");
        assertFalse(inWorld(BYE));
        assertEquals(Set.of(), result.getResult(ServiceLoaderModel.LEFT_OUT_KEY));
    }

    /**
     * (iii) A service variable holding two Class objects gives the
     * providers of both.
     */
    @Test
    void twoServicesGiveTheUnionOfTheirProviders() throws IOException {
        Fixture f = compile(sources("""
                Class<?> c = args.length > 0 ? Greeter.class : Other.class;
                for (Object o : ServiceLoader.load(c)) { o.hashCode(); }
                """));
        PointerAnalysisResult result = solve(f, ON);
        assertTrue(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, HELLO));
        assertTrue(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, BYE));
        assertTrue(holds(result, MAIN, HELLO, ""));
        assertTrue(holds(result, MAIN, BYE, ""));
    }

    private static final String SITES = "service-loader-site-contexts:true;";

    /**
     * The end of the class App: one method that iterates over a loader and
     * two that make one, each with the code of the test.
     */
    private static String twoMakers(String main, String greeters, String others) {
        return main + """

                }
                static void ask(ServiceLoader<?> loader) {
                    for (Object o : loader) { o.hashCode(); }
                }
                static ServiceLoader<?> one;
                static ServiceLoader<?> two;
                static ServiceLoader<?> greeters() throws Exception {
                    GREETERS
                }
                static ServiceLoader<?> others() throws Exception {
                    OTHERS
                """.replace("GREETERS", greeters).replace("OTHERS", others);
    }

    private static final String MAKE_GREETERS = "return ServiceLoader.load(Greeter.class);";

    /**
     * @return the providers of the fixture that the class path's loading
     * call gets in the contexts that {@code place} is part of, or in the
     * empty context for {@code []}. Only the result of that call counts: the
     * iterator over the provider names is one for all places, so what its
     * {@code next()} returns there, before the cast to String, can be any
     * object (lane s120 sv10)
     */
    private static Set<String> providersAt(PointerAnalysisResult result, String place) {
        Set<String> names = new TreeSet<>();
        result.getCSVars().stream()
                .filter(v -> v.getVar().getMethod().toString().equals(ServiceLoaderModel.NEXT_PROVIDER_CLASS))
                .filter(v -> v.getVar().getMethod().getIR().invokes(false).anyMatch(call ->
                        call.getMethodRef().getName().equals("forName") && v.getVar().equals(call.getResult())))
                .filter(v -> place.equals("[]") ? v.getContext().toString().equals(place)
                        : v.getContext().toString().contains(place))
                .filter(v -> v.getPointsToSet() != null)
                .flatMap(v -> v.getPointsToSet().objects())
                .forEach(o -> Stream.of(HELLO, BYE).filter(o.toString()::contains).forEach(names::add));
        return names;
    }

    private static void assertApart(PointerAnalysisResult result) {
        assertEquals(Set.of(HELLO), providersAt(result, "greeters()"), "providers of greeters()");
        assertEquals(Set.of(BYE), providersAt(result, "others()"), "providers of others()");
    }

    /**
     * (lane s120 sv3) Without {@code service-loader-site-contexts} every
     * ServiceLoader object gets the providers of both services, with it
     * each gets those of its own.
     */
    @ParameterizedTest
    @ValueSource(strings = {"", "cs:1-obj;", "cs:1-call;"})
    void twoLoadersDoNotShareTheirProviders(String cs) throws IOException {
        Fixture f = compile(sources(twoMakers("ask(greeters()); ask(others());",
                MAKE_GREETERS, "return ServiceLoader.load(Other.class, App.class.getClassLoader());")));
        assertEquals(Set.of(HELLO, BYE), providersAt(solve(f, ON + cs), ""));
        PointerAnalysisResult on = solve(f, ON + SITES + cs);
        assertApart(on);
        assertTrue(holds(on, "<sv.App: void ask(", HELLO, ""));
        assertTrue(holds(on, "<sv.App: void ask(", BYE, ""));
    }

    /**
     * Option {@code privileged-bodies} wraps the selector of
     * {@code service-loader-site-contexts}: the model still finds it.
     */
    @Test
    void theContextsOfTheLoadersStayWithTheBodiesOfPrivilegedActions() throws IOException {
        assertApart(solve(compile(sources(twoMakers("ask(greeters()); ask(others());",
                MAKE_GREETERS, "return ServiceLoader.load(Other.class);"))),
                ON + SITES + "privileged-bodies:true;"));
    }

    /**
     * (lane s120 sv10) The objects of ServiceLoader and its nested classes
     * are made once per place, the collections and arrays that its code makes
     * only once: one that escapes takes nearly every object, and each place
     * held a copy of all of them. The loading call of each place still gets
     * the provider classes of its own services alone.
     */
    @ParameterizedTest
    @ValueSource(strings = {"", "cs:1-obj;", "cs:1-call;"})
    void theCollectionsOfALoaderAreNotCopiedPerPlace(String cs) throws IOException {
        PointerAnalysisResult result = solve(compile(sources(twoMakers("ask(greeters()); ask(others());",
                MAKE_GREETERS, "return ServiceLoader.load(Other.class);"))), ON + SITES + cs);
        assertApart(result);
        Map<String, Set<String>> contexts = new TreeMap<>();
        result.getCSVars().stream()
                .filter(v -> v.getContext().toString().startsWith("[java.util.ServiceLoader, ")
                        && v.getVar().getMethod().getDeclaringClass().getName().startsWith("java.util.ServiceLoader")
                        && v.getPointsToSet() != null)
                .flatMap(v -> v.getPointsToSet().objects())
                .filter(o -> o.getObject() instanceof NewObj && o.getObject().getContainerMethod()
                        .filter(m -> m.getDeclaringClass().getName().startsWith("java.util.ServiceLoader"))
                        .isPresent())
                .forEach(o -> contexts.computeIfAbsent(o.getObject().getType().getName(), t -> new TreeSet<>())
                        .add(o.getContext().toString()));
        assertTrue(contexts.containsKey("java.util.ArrayList"), contexts::toString);
        assertTrue(contexts.keySet().stream().anyMatch(type -> type.endsWith("[]")), contexts::toString);
        for (String maker : List.of("greeters()", "others()")) {
            assertEquals(1, contexts.get("java.util.ServiceLoader$LazyClassPathLookupIterator").stream()
                    .filter(place -> place.contains(maker)).count(), maker);
        }
        contexts.forEach((type, places) -> {
            if (type.startsWith("java.util.ServiceLoader")) {
                assertFalse(places.contains("[]"), () -> type + " " + places);
            } else {
                assertEquals(Set.of("[]"), places, type);
            }
        });
    }

    @Test
    void loadersPassedThroughFieldsStayApart() throws IOException {
        assertApart(solve(compile(sources(twoMakers("""
                        one = greeters();
                        two = others();
                        ask(one);
                        two.stream().forEach(p -> p.get().hashCode());
                """, MAKE_GREETERS, "return ServiceLoader.load(Other.class);"))), ON + SITES));
    }

    /**
     * Method.invoke of {@code load}: the loader is that of the reflective
     * call site. Constructor.newInstance: the constructor runs on the object
     * of the reflective call site.
     */
    @ParameterizedTest
    @ValueSource(strings = {"""
            return (ServiceLoader<?>) ServiceLoader.class.getMethod("load", Class.class).invoke(null, Other.class);
            """, """
            var c = ServiceLoader.class.getDeclaredConstructor(Class.class, Class.class, ClassLoader.class);
            c.setAccessible(true);
            return (ServiceLoader<?>) c.newInstance(App.class, Other.class, null);
            """})
    void aLoaderMadeByReflectionStaysApart(String others) throws IOException {
        assertApart(solve(compile(sources(twoMakers("ask(greeters()); ask(others());",
                MAKE_GREETERS, others))), ON + SITES));
    }

    /**
     * The registry of javax.imageio in small: the superclass holds the
     * services as the keys of a map, filled from a constant list. Keys of
     * other maps and elements of other lists are no service of it. A list
     * from {@code List.of} is kept apart by that call, but for the empty one
     * ({@link #aSharedEmptyCollectionHasNoContextOfItsOwn}).
     */
    @Test
    void theServicesOfARegistryAreItsOwnKeys() throws IOException {
        Fixture f = compile(registry("ALL"));
        assertEquals(Set.of(HELLO, BYE), providersAt(solve(f, ON), ""));
        PointerAnalysisResult on = solve(f, ON + SITES);
        assertEquals(Set.of(HELLO), providersAt(on, "loadAll()"));
        Set<String> elements = on.getCSVars().stream()
                .filter(v -> v.getContext().toString().contains("<sv.Spis: void <clinit>()>")
                        && v.getVar().getMethod().toString().startsWith("<java.util.List: java.util.List of(")
                        && v.getVar().getMethod().getIR().isParam(v.getVar()) && v.getPointsToSet() != null)
                .flatMap(v -> v.getPointsToSet().objects())
                .map(o -> o.toString().replaceAll(".*: ([\\w.]+)\\.class}.*", "$1")).collect(Collectors.toSet());
        assertEquals(Set.of("sv.Greeter", "java.lang.Runnable", "java.lang.Iterable"), elements);
    }

    /**
     * (lane s120 sv10) The empty list that every {@code List.of()} returns is
     * made by a static initializer of the collection code. It is one object
     * of the whole program: it has no context of the selector, also where a
     * registry iterates over it. Such a registry (that of javax.imageio is
     * one) then takes the elements of other lists as its services.
     */
    @Test
    void aSharedEmptyCollectionHasNoContextOfItsOwn() throws IOException {
        PointerAnalysisResult result = solve(
                compile(registry("(ALL.isEmpty() ? List.<Class<?>>of() : ALL)")), ON + SITES);
        Set<String> contexts = result.getCSVars().stream()
                .filter(v -> v.getVar().getMethod().toString().startsWith("<java.util.ImmutableCollections$")
                        && v.getVar().equals(v.getVar().getMethod().getIR().getThis()) && v.getPointsToSet() != null
                        && v.getPointsToSet().objects().anyMatch(o ->
                        o.getObject().toString().contains("<java.util.ImmutableCollections: void <clinit>()>")))
                .map(v -> v.getContext().toString()).collect(Collectors.toSet());
        assertEquals(Set.of("[]"), contexts);
        assertEquals(Set.of(HELLO, BYE), providersAt(result, "loadAll()"), "the accepted loss of precision");
    }

    /**
     * @param iterated the expression of the list whose elements the registry
     *                 takes as its keys
     */
    private static Map<String, String> registry(String iterated) {
        Map<String, String> sources = sources("""
                java.util.Map<Class<?>, Object> map = new java.util.HashMap<>();
                map.put(Other.class, args);
                map.keySet().iterator().next().hashCode();
                java.util.List.of(Other.class, App.class, String.class).iterator().next().hashCode();
                new Spis().loadAll();
                """);
        sources.put("sv/Registry", """
                package sv;
                import java.util.*;
                class Registry {
                    private final Map<Class<?>, Object> services = new HashMap<>();
                    Registry(Iterator<Class<?>> all) {
                        while (all.hasNext()) {
                            Class<?> service = all.next();
                            services.put(service, new Object());
                        }
                    }
                    Iterator<Class<?>> services() { return services.keySet().iterator(); }
                }
                """);
        sources.put("sv/Spis", """
                package sv;
                import java.util.*;
                class Spis extends Registry {
                    private static final List<Class<?>> ALL = new ArrayList<>();
                    static final List<Class<?>> MORE = List.of(Greeter.class, Runnable.class, Iterable.class);
                    static { ALL.add(Greeter.class); ALL.add(Runnable.class); ALL.add(Iterable.class); }
                    Spis() { super(ITERATED.iterator()); }
                    void loadAll() {
                        Iterator<Class<?>> all = services();
                        while (all.hasNext()) {
                            Class<?> service = all.next();
                            for (Object o : ServiceLoader.load(service)) { o.hashCode(); }
                        }
                    }
                }
                """.replace("ITERATED", iterated));
        return sources;
    }

    /**
     * A loader that is made and never asked for a provider gives none and
     * misses none, also for an unknown service; once it is asked, the
     * missing one is named.
     */
    @Test
    void aLoaderThatIsNeverAskedMissesNothing() throws IOException {
        String notAsked = """
                for (Object o : ServiceLoader.load(Greeter.class)) { o.hashCode(); }
                ServiceLoader<?> idle = ServiceLoader.load(Class.forName(args[0]));
                """;
        PointerAnalysisResult off = solve(compile(sources(notAsked)), ON + WORLD_SERVICES);
        assertEquals(Set.of(BYE), off.getResult(ServiceLoaderModel.LEFT_OUT_KEY));
        PointerAnalysisResult on = solve(compile(sources(notAsked)), ON + WORLD_SERVICES + SITES);
        assertTrue(holds(on, MAIN, HELLO, ""));
        assertEquals(Set.of(), on.getResult(ServiceLoaderModel.LEFT_OUT_KEY));
        PointerAnalysisResult asked = solve(compile(sources(notAsked + "idle.findFirst();")),
                ON + WORLD_SERVICES + SITES);
        assertEquals(Set.of(BYE), asked.getResult(ServiceLoaderModel.LEFT_OUT_KEY));
    }

    private static final String UTIL_SITES = "method-util-site-contexts:true;";

    /**
     * The code that makes a loader of {@code service} through
     * {@code MethodUtil.invoke}, whose trampoline makes the reflective call.
     */
    private static String makeByMethodUtil(String service) {
        return """
                return (ServiceLoader<?>) sun.reflect.misc.MethodUtil.invoke(
                        ServiceLoader.class.getMethod("load", Class.class), null, new Object[]{SERVICE});
                """.replace("SERVICE", service);
    }

    /**
     * (lane s120 sv7) The trampoline of MethodUtil is one call site for all
     * callers of {@code MethodUtil.invoke}; with
     * {@code method-util-site-contexts} their loaders stay apart.
     */
    @ParameterizedTest
    @ValueSource(strings = {"", "cs:1-obj;", "cs:1-call;"})
    void loadersOfTwoMethodUtilCallersStayApart(String cs) throws IOException {
        Fixture f = compile(sources(twoMakers("ask(greeters()); ask(others());",
                makeByMethodUtil("Greeter.class"), makeByMethodUtil("Other.class"))));
        assertEquals(Set.of(HELLO, BYE), providersAt(solve(f, ON + SITES + cs), "Trampoline"), "one place");
        assertApart(solve(f, ON + SITES + UTIL_SITES + cs));
    }

    /**
     * (lane s120 sv7) A MethodUtil caller that makes a loader of an unknown
     * service and drops it misses nothing, although another caller asks its
     * own loader; once the first one asks too, the missing provider is
     * named.
     */
    @Test
    void aMethodUtilCallerThatDropsItsLoaderMissesNothing() throws IOException {
        String unknown = makeByMethodUtil("Class.forName(\"sv.\" + System.nanoTime())");
        Fixture dropped = compile(sources(twoMakers("ask(greeters()); others();",
                makeByMethodUtil("Greeter.class"), unknown)));
        assertEquals(Set.of(BYE), solve(dropped, ON + WORLD_SERVICES + SITES)
                .getResult(ServiceLoaderModel.LEFT_OUT_KEY), "one place");
        PointerAnalysisResult apart = solve(dropped, ON + WORLD_SERVICES + SITES + UTIL_SITES);
        assertEquals(Set.of(HELLO), providersAt(apart, "greeters()"));
        assertEquals(Set.of(), providersAt(apart, "others()"), "never asked");
        assertTrue(apart.getCSVars().stream().anyMatch(v -> v.getContext().toString().contains("others()")
                && v.getVar().getMethod().toString().startsWith("<java.util.ServiceLoader: void <init>(")
                && v.getPointsToSet() != null
                && v.getPointsToSet().objects().anyMatch(o -> o.toString().contains(UNKNOWN))), "the unknown service");
        assertEquals(Set.of(), apart.getResult(ServiceLoaderModel.LEFT_OUT_KEY));
        PointerAnalysisResult asked = solve(compile(sources(twoMakers("ask(greeters()); ask(others());",
                makeByMethodUtil("Greeter.class"), unknown))), ON + WORLD_SERVICES + SITES + UTIL_SITES);
        assertEquals(Set.of(HELLO), providersAt(asked, "greeters()"));
        assertEquals(Set.of(HELLO), providersAt(asked, "others()"));
        assertEquals(Set.of(BYE), asked.getResult(ServiceLoaderModel.LEFT_OUT_KEY));
    }

    /**
     * (lane s120 sv7) A reflective call of {@code MethodUtil.invoke} has no
     * context of its own: its loaders have the place of the trampoline's
     * call alone, apart from those of a direct caller, also where the
     * wrapped selector gives the trampoline a context (cs:1-call).
     */
    @ParameterizedTest
    @ValueSource(strings = {"", "cs:1-call;"})
    void aLoaderOfAReflectiveMethodUtilCallHasThePlaceOfTheTrampoline(String cs) throws IOException {
        PointerAnalysisResult result = solve(compile(sources(twoMakers("ask(greeters()); ask(others());",
                makeByMethodUtil("Greeter.class"), """
                        return (ServiceLoader<?>) sun.reflect.misc.MethodUtil.class.getMethod("invoke",
                                java.lang.reflect.Method.class, Object.class, Object[].class).invoke(null,
                                ServiceLoader.class.getMethod("load", Class.class), null, new Object[]{Other.class});
                        """))), ON + SITES + UTIL_SITES + cs);
        assertEquals(Set.of(HELLO), providersAt(result, "greeters()"));
        assertEquals(Set.of(BYE), providersAt(result, "[java.util.ServiceLoader, <sun.reflect.misc.Trampoline:"));
    }

    /**
     * A method reference to {@code load} runs at the call of the functional
     * interface: that call is the place of the loader.
     */
    @Test
    void aLoaderOfAMethodReferenceHasThePlaceOfTheCall() throws IOException {
        PointerAnalysisResult result = solve(compile(sources(twoMakers("""
                        ask(greeters());
                        java.util.function.Function<Class<?>, ServiceLoader<?>> maker = ServiceLoader::load;
                        ask(maker.apply(Other.class));
                """, MAKE_GREETERS, "return null;"))), ON + SITES);
        assertEquals(Set.of(HELLO), providersAt(result, "greeters()"));
        assertEquals(Set.of(BYE), providersAt(result, ".apply("));
        assertEquals(Set.of(), providersAt(result, "[]"));
    }

    /**
     * An object of ServiceLoader whose constructor the analysis does not see
     * (Unsafe.allocateInstance) can load any service seen, as without the
     * option.
     */
    @Test
    void aLoaderOfNoKnownMakingGivesEveryServiceSeen() throws IOException {
        PointerAnalysisResult result = solve(compile(sources(twoMakers("""
                        ask(greeters());
                        others();
                        var f = sun.misc.Unsafe.class.getDeclaredField("theUnsafe");
                        f.setAccessible(true);
                        ask((ServiceLoader<?>) ((sun.misc.Unsafe) f.get(null)).allocateInstance(ServiceLoader.class));
                """, MAKE_GREETERS, "return ServiceLoader.load(Other.class);"))), ON + SITES);
        assertEquals(Set.of(HELLO), providersAt(result, "greeters()"));
        assertEquals(Set.of(), providersAt(result, "others()"), "never asked");
        assertEquals(Set.of(HELLO, BYE), providersAt(result, "[]"));
    }

    /**
     * (iii) A service Class object that names no class (Class.forName of a
     * name that is no constant, its result not checked) gives every
     * provider. (lane sl4: was an Unsafe.allocateInstance(Class.class)
     * object, which no model makes: the test was green only through the
     * analysed JDK's own unknown service, which A and B now narrow.)
     */
    @Test
    void anUnknownServiceGivesEveryProvider() throws IOException {
        Fixture f = compile(sources("""
                Class<?> k = Class.forName(args[0]);
                for (Object o : ServiceLoader.load(k)) { o.hashCode(); }
                """));
        PointerAnalysisResult result = solve(f, ON);
        assertTrue(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, HELLO));
        assertTrue(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, BYE));
    }

    private static final String BOUNDED = "alloc=unknown class <: sv.Greeter,";

    private static final String UNKNOWN = "alloc=unknown class,";

    /**
     * (sl4 B) A Class.forName result used only behind
     * {@code Greeter.class.isAssignableFrom} is the unknown class bounded by
     * Greeter: the loader gets the providers of Greeter, not those of Other.
     */
    @Test
    void aCheckedForNameGivesOnlyTheProvidersOfItsBound() throws IOException {
        Fixture f = compile(sources("""
                Class<?> c = Class.forName(args[0]);
                if (Greeter.class.isAssignableFrom(c)) {
                    for (Object o : ServiceLoader.load(c)) { o.hashCode(); }
                }
                """));
        PointerAnalysisResult result = solve(f, ON);
        assertTrue(holds(result, MAIN, "java.lang.Class", BOUNDED));
        assertTrue(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, HELLO));
        assertTrue(holds(result, MAIN, HELLO, ""));
        assertFalse(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, BYE));
        assertFalse(anyHolds(result, BYE));
    }

    /**
     * (sl4 B, added after the first run of the test above, whose second
     * assertion scans every variable of main and so also the merged result
     * of Iterator.next) The forName result of the checked call holds the
     * bounded unknown class and not the unknown class.
     */
    @Test
    void aCheckedForNameResultHoldsOnlyTheBoundedClass() throws IOException {
        Fixture f = compile(sources("""
                Class<?> c = Class.forName(args[0]);
                if (Greeter.class.isAssignableFrom(c)) {
                    for (Object o : ServiceLoader.load(c)) { o.hashCode(); }
                }
                """));
        PointerAnalysisResult result = solve(f, ON);
        List<String> held = result.getCallGraph().reachableMethods()
                .filter(m -> m.toString().equals(MAIN))
                .flatMap(m -> m.getIR().invokes(false))
                .filter(invoke -> invoke.getMethodRef().getName().equals("forName"))
                .flatMap(invoke -> result.getPointsToSet(invoke.getResult()).stream())
                .map(Object::toString).toList();
        assertEquals(1, held.size(), held::toString);
        assertTrue(held.get(0).contains(BOUNDED), held::toString);
    }

    /**
     * (sl4 B) A use of the result that the false branch reaches (a check of
     * another shape) keeps the unknown class: every provider.
     */
    @Test
    void aUseOutsideTheTrueBranchKeepsTheUnknownClass() throws IOException {
        Fixture f = compile(sources("""
                Class<?> c = Class.forName(args[0]);
                if (!Greeter.class.isAssignableFrom(c)) { System.out.println(); }
                for (Object o : ServiceLoader.load(c)) { o.hashCode(); }
                """));
        PointerAnalysisResult result = solve(f, ON);
        assertTrue(holds(result, MAIN, "java.lang.Class", UNKNOWN));
        assertFalse(holds(result, MAIN, "java.lang.Class", BOUNDED));
        assertTrue(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, HELLO));
        assertTrue(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, BYE));
    }

    /**
     * (sl4 B) A model other than ServiceLoaderModel takes the bounded
     * unknown class as the unknown class: getSuperclass of it gives the
     * unknown class.
     */
    @Test
    void anotherModelTakesTheBoundedClassAsTheUnknownClass() throws IOException {
        Fixture f = compile(sources("""
                Class<?> c = Class.forName(args[0]);
                if (Greeter.class.isAssignableFrom(c)) {
                    Class<?> s = c.getSuperclass();
                    s.hashCode();
                }
                """));
        PointerAnalysisResult result = solve(f, ON);
        assertTrue(holds(result, MAIN, "java.lang.Class", BOUNDED));
        assertTrue(holds(result, MAIN, "java.lang.Class", UNKNOWN));
    }

    /**
     * (sl4 B) Option off: the same checked call gives the unknown class, no
     * bounded one.
     */
    @Test
    void offKeepsTheUnknownClassOfACheckedForName() throws IOException {
        Fixture f = compile(sources("""
                Class<?> c = Class.forName(args[0]);
                if (Greeter.class.isAssignableFrom(c)) { c.hashCode(); }
                """));
        PointerAnalysisResult result = solve(f, "");
        assertTrue(holds(result, MAIN, "java.lang.Class", UNKNOWN));
        assertFalse(holds(result, MAIN, "java.lang.Class", "unknown class <:"));
    }

    /**
     * (sl4 A) The stored value of an identity call (static, returns its
     * parameter at every return, never assigns it) is read from the call's
     * argument; a call that assigns its parameter, returns different
     * parameters, or is virtual is no identity call.
     */
    @Test
    void anIdentityCallPassesItsArgumentThrough() throws IOException {
        Map<String, String> s = sources("""
                Ids i = new Ids();
                i.passes("a"); i.reassigns("a"); i.eitherOne("a", "b"); i.virtual("a");
                """);
        s.put("sv/Ids", """
                package sv;
                public class Ids {
                    String field;
                    static Object id(Object o) { if (o == null) { throw new NullPointerException(); } return o; }
                    static Object reassigned(Object o) { o = "x"; return o; }
                    static Object either(Object a, Object b) { if (a == null) { return b; } return a; }
                    Object inst(Object o) { return o; }
                    void passes(String x) { field = (String) id(x); }
                    void reassigns(String x) { field = (String) reassigned(x); }
                    void eitherOne(String x, String y) { field = (String) either(x, y); }
                    void virtual(String x) { field = (String) new Ids().inst(x); }
                }
                """);
        solve(compile(s), "");
        assertTrue(storedFrom("passes").passesThrough());
        assertFalse(storedFrom("reassigns").passesThrough());
        assertFalse(storedFrom("eitherOne").passesThrough());
        assertFalse(storedFrom("virtual").passesThrough());
    }

    private record Stored(IR ir, Var value) {

        /**
         * @return whether the source of the stored value is the first
         * parameter (not the stored variable itself)
         */
        boolean passesThrough() {
            Var source = ServiceLoaderModel.identitySource(ir, value);
            assertTrue(source == value || source == ir.getParam(0), source::toString);
            return source == ir.getParam(0);
        }
    }

    private static Stored storedFrom(String method) {
        IR ir = World.get().getClassHierarchy().getClass("sv.Ids")
                .getDeclaredMethod(method).getIR();
        Var value = ir.stmts()
                .filter(st -> st instanceof StoreField)
                .map(st -> ((StoreField) st).getRValue())
                .findFirst().orElseThrow();
        return new Stored(ir, value);
    }

    /**
     * (iv) A provides entry of a system module of the analysed JRE, taken
     * from its descriptor (the first exported public service of java.base
     * with a provider): read into the providers, a root of the world, and its
     * Class object reaches the module loading call when the program loads the
     * service.
     */
    @Test
    void aSystemModuleProviderReachesTheModuleLoadingCall() throws IOException, ClassNotFoundException {
        ModuleDescriptor base = ModuleFinder.ofSystem().find("java.base")
                .map(ModuleReference::descriptor).orElseThrow();
        Set<String> exported = base.exports().stream().filter(e -> !e.isQualified())
                .map(ModuleDescriptor.Exports::source).collect(Collectors.toSet());
        ModuleDescriptor.Provides provides = null;
        for (ModuleDescriptor.Provides p : base.provides().stream()
                .sorted(Comparator.comparing(ModuleDescriptor.Provides::service)).toList()) {
            String service = p.service();
            if (exported.contains(service.substring(0, service.lastIndexOf('.')))
                    && java.lang.reflect.Modifier.isPublic(Class.forName(service).getModifiers())) {
                provides = p;
                break;
            }
        }
        assertNotNull(provides, "java.base has an exported public service with a provider");
        String provider = provides.providers().get(0);
        Fixture f = compile(sources("for (Object p : ServiceLoader.load(" + provides.service()
                + ".class)) { p.hashCode(); }"));
        ServiceLoaderModel.setTestServices(Set.of(provides.service()));
        PointerAnalysisResult result = solve(f, ON);
        ServiceProviders read = World.get().getResult(ServiceProviders.RESULT_KEY);
        for (ModuleReference ref : ModuleFinder.ofSystem().findAll()) {
            for (ModuleDescriptor.Provides p : ref.descriptor().provides()) {
                assertTrue(read.providersOf(p.service()).containsAll(p.providers()),
                        () -> ref.descriptor().name() + " provides " + p);
            }
        }
        assertTrue(inWorld(provider));
        assertTrue(classObjectAt(result, ServiceLoaderModel.LOAD_PROVIDER, provider));
    }

    /**
     * (v) A missing anchor, or an anchor without its loading call, stands
     * the model down: no Class object, no provider object (the world still
     * has the provider).
     */
    @Test
    void anAnchorMissingOrOfAnotherShapeStandsDown() throws IOException {
        Fixture f = compile(sources(LOAD_GREETERS));
        String missing = "<java.util.ServiceLoader: void noSuchAnchor()>";
        ServiceLoaderModel.setTestAnchors(List.of(missing, ServiceLoaderModel.NEXT_PROVIDER_CLASS));
        PointerAnalysisResult result = solve(f, ON);
        assertEquals("anchor " + missing + " is missing", Probe.setup.standDownReason());
        assertTrue(inWorld(HELLO));
        assertFalse(anyHolds(result, HELLO));
        assertFalse(classObjectAt(result, ServiceLoaderModel.NEXT_PROVIDER_CLASS, HELLO));
        World.reset();
        String shape = "<java.util.ServiceLoader: java.lang.reflect.Constructor getConstructor(java.lang.Class)>";
        ServiceLoaderModel.setTestAnchors(List.of(ServiceLoaderModel.LOAD_PROVIDER, shape));
        result = solve(f, ON);
        assertEquals("anchor " + shape + " has not exactly one call of "
                + ServiceLoaderModel.FOR_NAME_OF_LOADER + " with a result", Probe.setup.standDownReason());
        assertFalse(anyHolds(result, HELLO));
    }

    /**
     * The world was built without the option (a plan file): the model
     * stands down.
     */
    @Test
    void noProvidersInTheWorldStandsDown() throws IOException {
        Fixture f = compile(sources(LOAD_GREETERS));
        solve(f, "");
        assertTrue(ServiceLoaderModel.setup(Probe.solver, new MetaObjHelper(Probe.solver))
                .standDownReason().startsWith("the world holds no service providers"));
    }

    @Test
    void readingParsesServicesFilesAndModuleDescriptors() throws IOException {
        Path jar = dir.resolve("m.jar");
        try (JarOutputStream out = new JarOutputStream(Files.newOutputStream(jar))) {
            out.putNextEntry(new JarEntry("META-INF/services/sv.Greeter"));
            out.write(" sv.impl.A # one\r\n#sv.impl.Commented\n\nsv.impl.B\n".getBytes(StandardCharsets.UTF_8));
            out.closeEntry();
            out.putNextEntry(new JarEntry("META-INF/services/nested/sv.Ignored"));
            out.write("sv.impl.N\n".getBytes(StandardCharsets.UTF_8));
            out.closeEntry();
            out.putNextEntry(new JarEntry("META-INF/versions/11/module-info.class"));
            out.write(moduleInfo("sv/Other", "sv/impl/M"));
            out.closeEntry();
        }
        Path classes = dir.resolve("classes");
        Files.createDirectories(classes.resolve("META-INF/services"));
        Files.writeString(classes.resolve("META-INF/services/sv.Greeter"), "sv.impl.D\n");
        ServiceProviders read = ServiceProviders.read(List.of(jar, classes, dir.resolve("absent.jar")),
                List.of(moduleInfo("sv/Greeter", "sv/impl/J")));
        assertFalse(read.isStandingDown(), read::standDownReason);
        assertEquals(List.of("sv.impl.A", "sv.impl.B", "sv.impl.D", "sv.impl.J"), read.providersOf("sv.Greeter"));
        assertEquals(List.of("sv.impl.M"), read.providersOf("sv.Other"));
        assertEquals(List.of("sv.Greeter", "sv.Other"), read.services());
        assertEquals(List.of("sv.impl.A", "sv.impl.B", "sv.impl.D", "sv.impl.J", "sv.impl.M"),
                read.allProviders());
    }

    @Test
    void readingStandsDownWithoutJreDescriptorsOrOnAnUnreadableEntry() throws IOException {
        ServiceProviders none = ServiceProviders.read(List.of(), List.of());
        assertTrue(none.isStandingDown());
        assertTrue(none.standDownReason().contains("no module descriptor"), none::standDownReason);
        assertEquals(List.of(), none.allProviders());
        Path broken = dir.resolve("broken.jar");
        Files.writeString(broken, "not a zip");
        ServiceProviders bad = ServiceProviders.read(List.of(broken), List.of(moduleInfo("sv/Greeter", "sv/impl/J")));
        assertTrue(bad.isStandingDown());
        assertTrue(bad.standDownReason().startsWith(broken + " cannot be read"), bad::standDownReason);
        assertEquals(List.of(), bad.providersOf("sv.Greeter"));
        ServiceProviders garbled = ServiceProviders.read(List.of(), List.of(new byte[]{1, 2, 3}));
        assertTrue(garbled.isStandingDown());
    }

    /**
     * A provider whose class file holds a dynamic constant (CONSTANT_Dynamic,
     * as jdk.jpackage of JDK 25 has; lane s118 sl6) in methods the program
     * never calls: the world is built (the class is read, not a phantom) and
     * the call through the service interface reaches the provider.
     */
    @Test
    void aProviderWithADynamicConstantJoinsTheWorld() throws IOException {
        Fixture f = compile(sources(LOAD_GREETERS),
                Map.of("sv/impl/Hello", helloWithDynamicConstant(false, false)));
        PointerAnalysisResult result = solve(f, ON);
        assertTrue(inWorld(HELLO));
        assertFalse(World.get().getClassHierarchy().getClass(HELLO).isPhantom());
        assertTrue(edge(result, MAIN, "<sv.impl.Hello: void greet()>"));
        assertFalse(result.getCallGraph().reachableMethods()
                .anyMatch(m -> m.getDeclaringClass().getName().equals(HELLO)
                        && m.getName().startsWith("unused")));
    }

    /**
     * A reached method that loads a dynamic constant, or passes one as a
     * bootstrap argument, stops the analysis with the method and the
     * constant named: its value is never dropped silently.
     */
    @Test
    void aReachedDynamicConstantStopsTheAnalysis() throws IOException {
        for (boolean asBootstrapArgument : new boolean[]{false, true}) {
            World.reset();
            Fixture f = compile(sources(LOAD_GREETERS),
                    Map.of("sv/impl/Hello", helloWithDynamicConstant(true, asBootstrapArgument)));
            Throwable thrown = assertThrows(Throwable.class,
                    () -> solve(f, ON));
            List<String> messages = new ArrayList<>();
            for (Throwable t = thrown; t != null; t = t.getCause()) {
                messages.add(String.valueOf(t.getMessage()));
            }
            assertTrue(messages.stream().anyMatch(m -> m.startsWith(
                            "Cannot build IR for method <sv.impl.Hello: void greet()>: dynamic constant k ")
                            && m.endsWith("(CONSTANT_Dynamic) is not modelled")),
                    () -> asBootstrapArgument + " " + messages);
        }
    }

    private static final String LOOKUP = "Ljava/lang/invoke/MethodHandles$Lookup;";

    /**
     * sv.impl.Hello (a provider of sv.Greeter) with a dynamic constant
     * (bootstrap ConstantBootstraps.nullConstant) loaded by {@code ldc} and
     * passed as the bootstrap argument of an {@code invokedynamic}, in
     * {@code greet()} or in static methods {@code unused*} nobody calls.
     */
    private static byte[] helloWithDynamicConstant(boolean inGreet, boolean asBootstrapArgument) {
        ClassWriter cw = new ClassWriter(ClassWriter.COMPUTE_MAXS);
        cw.visit(Opcodes.V11, Opcodes.ACC_PUBLIC | Opcodes.ACC_SUPER, "sv/impl/Hello", null,
                "java/lang/Object", new String[]{"sv/Greeter"});
        MethodVisitor init = cw.visitMethod(Opcodes.ACC_PUBLIC, "<init>", "()V", null, null);
        init.visitCode();
        init.visitVarInsn(Opcodes.ALOAD, 0);
        init.visitMethodInsn(Opcodes.INVOKESPECIAL, "java/lang/Object", "<init>", "()V", false);
        init.visitInsn(Opcodes.RETURN);
        init.visitMaxs(0, 0);
        init.visitEnd();
        MethodVisitor greet = cw.visitMethod(Opcodes.ACC_PUBLIC, "greet", "()V", null, null);
        greet.visitCode();
        if (inGreet) {
            useDynamicConstant(greet, asBootstrapArgument);
        }
        greet.visitInsn(Opcodes.RETURN);
        greet.visitMaxs(0, 0);
        greet.visitEnd();
        if (!inGreet) {
            for (boolean indy : new boolean[]{false, true}) {
                MethodVisitor unused = cw.visitMethod(Opcodes.ACC_PUBLIC | Opcodes.ACC_STATIC,
                        indy ? "unusedIndy" : "unusedLdc", "()V", null, null);
                unused.visitCode();
                useDynamicConstant(unused, indy);
                unused.visitInsn(Opcodes.RETURN);
                unused.visitMaxs(0, 0);
                unused.visitEnd();
            }
        }
        MethodVisitor bsm = cw.visitMethod(Opcodes.ACC_PUBLIC | Opcodes.ACC_STATIC, "bsm",
                "(" + LOOKUP + "Ljava/lang/String;Ljava/lang/invoke/MethodType;Ljava/lang/Object;)"
                        + "Ljava/lang/invoke/CallSite;", null, null);
        bsm.visitCode();
        bsm.visitInsn(Opcodes.ACONST_NULL);
        bsm.visitInsn(Opcodes.ARETURN);
        bsm.visitMaxs(0, 0);
        bsm.visitEnd();
        cw.visitEnd();
        return cw.toByteArray();
    }

    private static void useDynamicConstant(MethodVisitor mv, boolean asBootstrapArgument) {
        ConstantDynamic condy = new ConstantDynamic("k", "Ljava/lang/Object;",
                new Handle(Opcodes.H_INVOKESTATIC, "java/lang/invoke/ConstantBootstraps",
                        "nullConstant", "(" + LOOKUP + "Ljava/lang/String;Ljava/lang/Class;)Ljava/lang/Object;",
                        false));
        if (asBootstrapArgument) {
            mv.visitInvokeDynamicInsn("run", "()V", new Handle(Opcodes.H_INVOKESTATIC,
                    "sv/impl/Hello", "bsm", "(" + LOOKUP + "Ljava/lang/String;Ljava/lang/invoke/MethodType;"
                    + "Ljava/lang/Object;)Ljava/lang/invoke/CallSite;", false), condy);
        } else {
            mv.visitLdcInsn(condy);
            mv.visitInsn(Opcodes.POP);
        }
    }

    private static byte[] moduleInfo(String service, String provider) {
        ClassWriter cw = new ClassWriter(0);
        cw.visit(Opcodes.V9, Opcodes.ACC_MODULE, "module-info", null, null, null);
        ModuleVisitor mv = cw.visitModule("m", 0, null);
        mv.visitProvide(service, provider);
        mv.visitEnd();
        cw.visitEnd();
        return cw.toByteArray();
    }

    public static class Probe implements Plugin {

        static ServiceLoaderModel.Setup setup;

        static Solver solver;

        @Override
        public void setSolver(Solver solver) {
            Probe.solver = solver;
        }

        @Override
        public void onStart() {
            setup = solver.getOptions().getBoolean(ServiceProviders.OPTION)
                    ? ServiceLoaderModel.setup(solver, new MetaObjHelper(solver)) : null;
        }
    }
}
