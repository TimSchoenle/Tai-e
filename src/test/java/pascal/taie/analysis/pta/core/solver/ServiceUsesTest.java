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

package pascal.taie.analysis.pta.core.solver;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.frontend.java.JavaWorldBuilder;
import pascal.taie.frontend.java.closedworld.ModuleUses;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Sets;

import org.jspecify.annotations.Nullable;
import javax.imageio.spi.IIORegistry;
import javax.tools.ToolProvider;
import java.lang.module.ModuleDescriptor;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code service-loader-caller-uses} on fixture {@code ServiceUses}:
 * the services that reach {@code ServiceLoader} from {@code IIORegistry} of
 * module java.desktop, whose map gets the keys of every map.
 */
class ServiceUsesTest {

    private static final String MAIN = "ServiceUses";

    private static final String OPENED = MAIN + "Opened";

    private static final String LOADER_CONSTRUCTOR = "<java.util.ServiceLoader:"
            + " void <init>(java.lang.Class,java.lang.Class,java.lang.ClassLoader)>";

    private static final String UNKNOWN = "unknown";

    private static final String PATCH = "src/test/resources/pta/serviceuses/patch";

    private static final String CLASS_PATH_LOADER = "javax.imageio.spi.ClassPathLoader";

    /** A service module java.desktop uses that only the module of its provider names. */
    private static final String NO_WORLD_SERVICE = "sun.swing.InteropProvider";

    private static final String NO_WORLD_PROVIDER = "jdk.swing.interop.internal.InteropProviderImpl";

    private static final Set<String> IMAGE_SERVICES = Set.of(
            "javax.imageio.spi.ImageInputStreamSpi",
            "javax.imageio.spi.ImageOutputStreamSpi",
            "javax.imageio.spi.ImageReaderSpi",
            "javax.imageio.spi.ImageTranscoderSpi",
            "javax.imageio.spi.ImageWriterSpi");

    /** The classes of the JDK whose bodies are analysed. */
    private static final List<String> BODIES = List.of("javax.imageio.spi.IIORegistry",
            "javax.imageio.spi.ServiceRegistry", "java.util.HashMap", "java.util.ImmutableCollections",
            "java.util.List", "java.util.AbstractList", "java.util.Vector", "java.util.Objects",
            "java.util.ServiceLoader", "com.sun.tools.javac.file.JavacFileManager");

    /**
     * Analyses, of the JDK, only the bodies of {@link #BODIES}: not those of
     * {@code Class} and {@code Module}, as a run of reduced scope.
     */
    public static class FewBodiesPlugin implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            solver.getHierarchy().allClasses()
                    .filter(c -> !c.getName().startsWith(MAIN)
                            && !c.getName().startsWith(CLASS_PATH_LOADER)
                            && BODIES.stream().noneMatch(b -> c.getName().equals(b)
                            || c.getName().startsWith(b + "$")))
                    .forEach(c -> c.getDeclaredMethods().forEach(solver::addIgnoredMethod));
        }
    }

    /** Hands the solver to the test. */
    public static class LookingPlugin extends FewBodiesPlugin {

        private static @Nullable Solver solver;

        @Override
        public void setSolver(Solver solver) {
            super.setSolver(solver);
            LookingPlugin.solver = solver;
        }
    }

    /**
     * Passes what {@code ServiceLoader} gets on to a method of the fixture
     * that asks the Class objects for their members.
     */
    public static class AskingPlugin extends FewBodiesPlugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            super.setSolver(solver);
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            if (csMethod.getMethod().getSignature().equals(LOADER_CONSTRUCTOR)) {
                JMethod asking = Objects.requireNonNull(solver.getHierarchy()
                        .getClass(OPENED + "$ClassCalls")).getDeclaredMethod("members");
                solver.addPFGEdge(
                        solver.getCSManager().getCSVar(csMethod.getContext(),
                                csMethod.getMethod().getIR().getParam(1)),
                        solver.getCSManager().getCSVar(solver.getContextSelector().getEmptyContext(),
                                Objects.requireNonNull(asking).getIR().getParam(0)),
                        FlowKind.OTHER);
            }
        }
    }

    @TempDir
    private static Path classes;

    @BeforeAll
    static void compile() {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "--add-exports", "jdk.compiler/com.sun.tools.javac.file=ALL-UNNAMED",
                "--add-exports", "java.base/jdk.internal.module=ALL-UNNAMED",
                "-d", classes.toString(), "src/test/resources/pta/serviceuses/ServiceUses.java",
                "src/test/resources/pta/serviceuses/ServiceUsesAdded.java",
                "src/test/resources/pta/serviceuses/ServiceUsesOpened.java"));
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-d", classes.toString(), "--patch-module", "java.desktop=" + PATCH,
                PATCH + "/javax/imageio/spi/ClassPathLoader.java"));
    }

    @Test
    void withoutTheOptionEveryKeyIsAService() {
        Set<String> services = servicesOf("Literals", "ci", false);
        assertTrue(services.containsAll(IMAGE_SERVICES), services::toString);
        assertTrue(services.containsAll(Set.of(MAIN + "$NoService", MAIN + "$OwnService")), services::toString);
        services = servicesOf("Unknown", "ci", false);
        assertTrue(services.contains(UNKNOWN), services::toString);
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-call"})
    void aModuleLoadsOnlyTheServicesItUses(String cs) {
        Set<String> expected = Sets.newSet(IMAGE_SERVICES);
        // the class path may load any service
        expected.add(MAIN + "$OwnService");
        assertEquals(expected, servicesOf("Literals", cs, true));
    }

    /** {@code loadInstalled}, called by a class of java.desktop, is checked alike. */
    @Test
    void everyCallOfTheModuleIsBounded() {
        servicesOf("Literals", "ci", true);
        assertEquals(IMAGE_SERVICES, classesIn("<java.util.ServiceLoader: java.util.ServiceLoader"
                + " loadInstalled(java.lang.Class)>", 0));
        assertEquals(Sets.newSet(IMAGE_SERVICES), classesIn("<java.util.ServiceLoader: java.util.ServiceLoader"
                + " load(java.lang.Class,java.lang.ClassLoader)>", 0));
    }

    @Test
    void aClassOfTheClassPathIsNotBounded() {
        assertEquals(Set.of(CLASS_PATH_LOADER + "$PatchService"), solve(CLASS_PATH_LOADER, "ci", true, ""));
    }

    @Test
    void anUnknownServiceIsAnyDeclaredOne() {
        Set<String> declared = IIORegistry.class.getModule().getDescriptor().uses();
        assertTrue(declared.contains(NO_WORLD_SERVICE), declared::toString);
        assertEquals(declared, servicesOf("Unknown", "ci", true));
        // named, though no class of the world
        assertNull(World.get().getClassHierarchy().getClass(NO_WORLD_SERVICE));
    }

    /**
     * Without it {@code service-loader-world-services} leaves the provider of
     * an unknown service out where no class names the service.
     */
    @Test
    void aDeclaredServiceJoinsTheWorldWithItsLoader() {
        String world = ";service-loader-providers:true;service-loader-world-services:true";
        servicesOf("Unknown", "ci", false, world);
        assertNull(World.get().getClassHierarchy().getClass(NO_WORLD_SERVICE));
        assertNull(World.get().getClassHierarchy().getClass(NO_WORLD_PROVIDER));
        servicesOf("Unknown", "ci", true, world);
        assertNotNull(World.get().getClassHierarchy().getClass(NO_WORLD_SERVICE));
        assertNotNull(World.get().getClassHierarchy().getClass(NO_WORLD_PROVIDER));
        // a module with classes in the world, none of which loads services
        assertNull(World.get().getClassHierarchy().getClass("javax.tools.JavaCompiler"));
    }

    /**
     * {@code getClass().getModule().addUses(service)}: the analysis knows no
     * object of the module, whose field the VM sets.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-call"})
    void aServiceAddedAtRunTimeIsLoaded(String cs) {
        Set<String> services = solve(MAIN + "Added", cs, true, "");
        assertTrue(services.contains(MAIN + "Added$AddedService"), services::toString);
        assertFalse(services.contains(UNKNOWN), services::toString);
    }

    /**
     * The analysis does not see what service the call adds, or makes no call
     * edge for it at all.
     */
    @ParameterizedTest
    @CsvSource({"Handle,ci", "Reflective,ci", "ReflectiveStatic,ci", "Agent,ci", "Handle,1-call",
            "ReflectiveStatic,1-call"})
    void everyClassIsLoadedWhereServicesMayBeAdded(String main, String cs) {
        Set<String> services = solve(OPENED + "$" + main, cs, true, ";reflection-members:true");
        assertTrue(services.contains(OPENED + "$NoService"), services::toString);
    }

    @Test
    void aReflectiveCallAddsNoServiceToTheModuleOfAnother() {
        assertEquals(IMAGE_SERVICES, solve(OPENED + "$OwnModule", "ci", true, ";reflection-members:true"));
    }

    /** The flows of the rule have no statement; the option pfg-plugin-flows keeps them. */
    @ParameterizedTest
    @ValueSource(strings = {MAIN + "$Literals", MAIN + "Added", OPENED + "$Reflective",
            OPENED + "$MethodReference"})
    void theFlowsOfTheRuleAreKept(String main) {
        for (String hubs : List.of("false", "true")) {
            solve(main, "ci", true, ";reflection-members:true;pfg-plugin-flows:true;call-hubs:" + hubs,
                    LookingPlugin.class);
            FlowSearchTest.assertFoundWithout(PluginFlows.Rule.SERVICE_USE,
                    Objects.requireNonNull(LookingPlugin.solver), true);
        }
    }

    /** No call statement adds the service: the method reference calls the adding method. */
    @Test
    void aServiceAddedByAMethodReferenceIsLoaded() {
        Set<String> expected = Sets.newSet(IMAGE_SERVICES);
        expected.add(OPENED + "$Added");
        assertEquals(expected, solve(OPENED + "$MethodReference", "ci", true, ""));
    }

    @Test
    void aServiceWithoutAClassFileHasNoKnownMembers() {
        Set<String> services = solve(OPENED + "$ClassCalls", "ci", true, ";reflection-members:true",
                AskingPlugin.class);
        assertTrue(services.contains(NO_WORLD_SERVICE), services::toString);
        assertTrue(classesIn("<" + OPENED + "$ClassCalls: void members(java.lang.Class)>", 0)
                .contains(NO_WORLD_SERVICE));
    }

    @Test
    void javaBaseAndAutomaticModulesAreNotBounded() {
        ModuleUses uses = ModuleUses.of(List.of(
                ModuleDescriptor.newModule("java.base").packages(Set.of("base")).uses("a.S").build(),
                ModuleDescriptor.newAutomaticModule("auto").packages(Set.of("auto")).build(),
                ModuleDescriptor.newModule("named").packages(Set.of("named", "named.sub")).uses("a.S").build(),
                ModuleDescriptor.newModule("none").packages(Set.of("none")).build()));
        assertEquals(Set.of("a.S"), uses.usesOf("named.C"));
        assertEquals(Set.of("a.S"), uses.usesOf("named.sub.C"));
        assertEquals(Set.of(), uses.usesOf("none.C"));
        assertNull(uses.usesOf("base.C"));
        assertNull(uses.usesOf("auto.C"));
        assertNull(uses.usesOf("other.C"));
    }

    @Test
    void theRuleStandsDownForAnotherWorld() {
        servicesOf("Literals", "ci", false);
        assertNull(pascal.taie.analysis.pta.core.solver.ServiceUses.of(null, true,
                World.get().getClassHierarchy(), World.get().getTypeSystem(), l -> null, () -> null));
        assertNull(pascal.taie.analysis.pta.core.solver.ServiceUses.of(JavaWorldBuilder.class, false,
                World.get().getClassHierarchy(), World.get().getTypeSystem(), l -> null, () -> null));
    }

    /**
     * @return the classes whose objects reach the constructor of
     * {@code ServiceLoader} that the loaders call
     */
    private static Set<String> servicesOf(String main, String cs, boolean option) {
        return servicesOf(main, cs, option, "");
    }

    private static Set<String> servicesOf(String main, String cs, boolean option, String more) {
        return solve(MAIN + "$" + main, cs, option, more);
    }

    private static Set<String> solve(String main, String cs, boolean option, String more) {
        return solve(main, cs, option, more, FewBodiesPlugin.class);
    }

    private static Set<String> solve(String main, String cs, boolean option, String more,
                                     Class<? extends Plugin> plugin) {
        Main.main("-cp", classes.toString(), "-m", main, "-a", "pta=cs:" + cs
                + ";implicit-entries:false;only-app:false;distinguish-string-constants:all;"
                + "reflection-inference:string-constant;pfg-transfer-union:true"
                + ";service-loader-caller-uses:" + option + more
                + ";plugins:[" + plugin.getName() + "];");
        return classesIn(LOADER_CONSTRUCTOR, 1);
    }

    /**
     * @return the classes whose Class objects a parameter holds
     */
    private static Set<String> classesIn(String method, int index) {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Var service = Objects.requireNonNull(World.get().getClassHierarchy().getMethod(method))
                .getIR().getParam(index);
        Set<String> services = Sets.newSet();
        for (CSVar v : pta.getCSVars()) {
            if (v.getVar() == service && v.getPointsToSet() != null) {
                v.getPointsToSet().objects()
                        .map(o -> o.getObject().getAllocation() instanceof ClassLiteral literal
                                ? literal.getTypeValue().getName() : UNKNOWN)
                        .forEach(services::add);
            }
        }
        return services;
    }
}
