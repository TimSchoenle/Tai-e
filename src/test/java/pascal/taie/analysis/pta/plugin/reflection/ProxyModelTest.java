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
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;

import javax.tools.ToolProvider;
import java.lang.reflect.Method;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code proxy-classes} on fixture {@code Proxies}. Each program runs
 * on the JVM of the test as well, and notes what arrives at each of its
 * places.
 */
public class ProxyModelTest {

    private static final String MAIN = "Proxies";

    private static final String SOURCE = "src/test/resources/pta/proxies/Proxies.java";

    /**
     * The classes of the JDK whose bodies are analysed.
     */
    private static final Set<String> BODIES = Set.of("java.lang.reflect.Proxy",
            "java.lang.reflect.UndeclaredThrowableException", "java.lang.Throwable",
            "java.lang.Exception", "java.lang.RuntimeException", "java.lang.Long",
            "java.lang.Integer", "java.lang.Boolean");

    /**
     * What arrives in the analysis and in no run, by program: a handler has
     * one variable for the results of all methods and one array for all
     * arguments, two calls of one method have one parameter, and a catch
     * clause for all runtime exceptions gets the wrapped one, too.
     */
    private static final Map<String, Set<String>> MERGED = Map.of(
            "FunctionHandlers", Set.of("argument Proxies$A", "lambdaResult Proxies$A",
                    "lambdaResult Proxies$B"),
            "TwoInterfaces", Set.of("first Proxies$B"),
            "ObjectMethods", Set.of("compared Proxies$A", "given java.lang.Boolean",
                    "given java.lang.Integer", "given java.lang.String"),
            "Primitives", Set.of("argument java.lang.Long", "box Proxies$A"),
            "Exceptions", Set.of("cause java.lang.reflect.UndeclaredThrowableException"));

    /**
     * What of {@link #MERGED} does not arrive with contexts by receiver.
     */
    private static final Map<String, Set<String>> APART = Map.of(
            "FunctionHandlers", Set.of("lambdaResult Proxies$B"));

    @TempDir
    private static Path classes;

    /**
     * Analyses, of the JDK, only the bodies of {@link #BODIES}.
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
                            && !c.getName().startsWith(ProxyClasses.NAME_PREFIX)
                            && !BODIES.contains(c.getName()))
                    .forEach(c -> c.getDeclaredMethods().forEach(solver::addIgnoredMethod));
        }
    }

    @BeforeAll
    static void compile() {
        compile(classes);
    }

    public static void compile(Path classes) {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-d", classes.toString(), SOURCE));
    }

    @ParameterizedTest
    @ValueSource(strings = {"HandlerObject", "FunctionHandlers", "TwoInterfaces", "ObjectMethods",
            "Primitives", "Exceptions", "Reflective", "Delegating", "ByConstructor",
            "StartsTheInterface"})
    void whatArrivesInARunArrivesInTheAnalysis(String program) throws Exception {
        Set<String> run = run(program);
        for (String cs : List.of("ci", "1-obj")) {
            solve(program, cs, true);
            Set<String> expected = new TreeSet<>(run);
            expected.addAll(MERGED.getOrDefault(program, Set.of()));
            if (cs.equals("1-obj")) { // the two handlers are two receivers of invoke
                expected.removeAll(APART.getOrDefault(program, Set.of()));
            }
            assertEquals(expected, arrivals(program), cs);
            assertEquals(Set.of(), proxies().openPlaces());
        }
    }

    @ParameterizedTest
    @CsvSource({"HandlerObject", "ObjectMethods", "Exceptions"})
    void withoutTheOptionNothingArrives(String program) {
        solve(program, "ci", false);
        assertEquals(Set.of(), arrivals(program));
    }

    /**
     * The JVM makes no class for one of the three; the exception it throws
     * comes from its own code, which this test does not analyse.
     */
    @Test
    void aClassThatIsNoInterfaceIsRefused() throws Exception {
        solve("SeveralClasses", "ci", true);
        Set<String> expected = run("SeveralClasses");
        expected.removeIf(s -> s.startsWith("refused "));
        assertEquals(expected, arrivals("SeveralClasses"));
        assertEquals(List.of("Proxies$A is not an interface"), details(ProxyPlaces.Kind.REFUSED));
        assertEquals(List.of(), details(ProxyPlaces.Kind.OPEN));
    }

    /**
     * The handler and its proxy are only for the classes that the
     * constructor of the handler lets pass.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj"})
    void onlyTestedInterfacesGetAProxy(String cs) throws Exception {
        Set<String> run = run("TestedInterface");
        String options = options(cs, true) + ";reflection-members:true";
        Main.main(arguments(classes, "TestedInterface", options + ";" + ClassTests.OPTION + ":true"));
        assertEquals(run, arrivals("TestedInterface"));
        assertEquals(Set.of("[Proxies$TestedInterface$First]", "[Proxies$TestedInterface$Second]"),
                interfacesOfMade());
        assertEquals(Set.of(), proxies().openPlaces());
        assertEquals(List.of(), details(ProxyPlaces.Kind.REFUSED));

        Main.main(arguments(classes, "TestedInterface", options));
        assertTrue(arrivals("TestedInterface").containsAll(run));
        assertTrue(interfacesOfMade().contains("[Proxies$TestedInterface$Like]"));
    }

    /**
     * The test that stands before the call looks at another class than the
     * one in the array.
     */
    @Test
    void aTestOfAnAssignedParameterTellsNothingOfTheArray() throws Exception {
        Main.main(arguments(classes, "AssignedAfterTheArray", options("ci", true) + ";" + ClassTests.OPTION + ":true"));
        assertEquals(Set.of("made proxy of [Proxies$Shape]", "made proxy of [Proxies$AssignedAfterTheArray$Mark]"),
                run("AssignedAfterTheArray"));
        assertEquals(run("AssignedAfterTheArray"), arrivals("AssignedAfterTheArray"));
        assertEquals(Set.of(), proxies().openPlaces());
    }

    private static Set<String> interfacesOfMade() {
        return proxies().classes().stream().map(c -> c.type().getInterfaces().stream()
                .map(JClass::getName).toList().toString()).collect(Collectors.toSet());
    }

    @Test
    void anArrayWithoutAFixedShapeIsReported() {
        solve("OpenShape", "ci", true);
        assertEquals(Set.of(), arrivals("OpenShape"));
        assertEquals(List.of("the array of interfaces has no fixed shape"),
                details(ProxyPlaces.Kind.OPEN));
        assertEquals(1, proxies().openPlaces().size());
    }

    /**
     * The place that has a known interface and an unknown one stays open.
     */
    @Test
    void aPlaceMayBeOpenAndHaveObjects() {
        solve("KnownAndUnknown", "ci", true);
        assertEquals(Set.of("made proxy of [Proxies$Shape]"), arrivals("KnownAndUnknown"));
        assertEquals(List.of("an unknown class"), details(ProxyPlaces.Kind.OPEN));
    }

    @Test
    void theOtherWaysToAProxyAreReported() {
        solve("OtherWays", "ci", true);
        assertEquals(6, details(ProxyPlaces.Kind.OPEN).size(),
                () -> String.join("\n", details(ProxyPlaces.Kind.OPEN)));
    }

    /**
     * Which made classes there are depends on the order of the solve, so an
     * unknown class is none of them; it may be one, so the call is reported.
     */
    @Test
    void anUnknownClassIsNoMadeOne() {
        solve("BesideAnUnknownClass", "ci", true);
        Set<String> arrivals = arrivals("BesideAnUnknownClass");
        assertTrue(arrivals.remove("made proxy of [Proxies$Shape]"), arrivals::toString);
        assertTrue(arrivals.contains("unknown Proxies$Delegating$Target"), arrivals::toString);
        assertTrue(arrivals.contains("handled Proxies$BesideAnUnknownClass$Handled"), arrivals::toString);
        assertTrue(arrivals.stream().noneMatch(s -> s.contains("proxy")), arrivals::toString);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<Invoke> reported = pta.getResult(UnresolvedReflection.KEY);
        assertEquals(Set.of("forName", "getDeclaredConstructor"), reported.stream()
                .filter(i -> i.getContainer().getName().equals("main"))
                .map(i -> i.getMethodRef().getName()).collect(Collectors.toSet()));
    }

    /**
     * The model of {@code getPermittedSubclasses} answers every class that
     * implements the interface, but no made one.
     */
    /**
     * A tool that reads a finished result in a world built anew has only the
     * names of the made classes.
     */
    @Test
    void aMadeClassIsFoundByItsNameAlsoInANewWorld() {
        solve("TwoInterfaces", "ci", true);
        Map<String, Set<String>> members = madeClasses();
        assertEquals(1, members.size());
        for (String name : members.keySet()) {
            assertSame(World.get().getClassHierarchy().allClasses()
                    .filter(c -> c.getName().equals(name)).findFirst().orElseThrow(), byName(name));
        }
        solve("HandlerObject", "ci", false);
        assertEquals(Map.of(), madeClasses());
        members.forEach((name, methods) -> assertEquals(methods, methodsOf(byName(name))));
        assertEquals(members, madeClasses());
    }

    @Test
    void noOtherNameGivesAClass() {
        solve("HandlerObject", "ci", false);
        String prefix = ProxyClasses.NAME_PREFIX;
        for (String name : List.of(MAIN, "No$Such", prefix, prefix + "Proxies",
                prefix + "NoSuchClass_002c", prefix + "Proxies_0024A_002c",
                prefix + "Proxies_0024Shape_002", prefix + "Proxies_00zzNamed_002c",
                prefix + "Proxies_002c_002c", prefix + "_0050roxies_0024Shape_002c")) {
            assertNull(byName(name), name);
        }
        assertEquals(Map.of(), madeClasses());
    }

    private static JClass byName(String name) {
        return ProxyClasses.byName(World.get().getClassHierarchy(), World.get().getTypeSystem(), name);
    }

    private static Map<String, Set<String>> madeClasses() {
        return World.get().getClassHierarchy().allClasses().filter(ProxyClasses::isMade)
                .collect(Collectors.toMap(JClass::getName, ProxyModelTest::methodsOf));
    }

    private static Set<String> methodsOf(JClass made) {
        return made.getDeclaredMethods().stream()
                .map(m -> m + " " + m.getIR().getStmts()).collect(Collectors.toSet());
    }

    @Test
    void aMadeClassIsNoPermittedOne() {
        solve("ClassesBelow", "ci", true);
        Set<String> arrivals = arrivals("ClassesBelow");
        assertTrue(arrivals.contains("permitted Proxies$BesideAnUnknownClass$Handled"), arrivals::toString);
        assertTrue(arrivals.stream().noneMatch(s -> s.contains("permitted proxy")), arrivals::toString);
    }

    @Test
    void solarTakesNoMadeClassForACast() {
        Main.main(arguments(classes, "ClassesBelow", options("ci", true)
                .replace("reflection-inference:string-constant", "reflection-inference:solar")
                .replace("reflection-unresolved-cast-instances:64;", "")));
        Set<String> arrivals = arrivals("ClassesBelow");
        assertTrue(arrivals.contains("cast Proxies$BesideAnUnknownClass$Handled"), arrivals::toString);
        assertTrue(arrivals.stream().noneMatch(s -> s.contains("cast proxy")), arrivals::toString);
    }

    private static Set<String> run(String program) throws Exception {
        try (URLClassLoader loader = new URLClassLoader(new URL[]{classes.toUri().toURL()},
                ClassLoader.getPlatformClassLoader())) {
            Method main = loader.loadClass(MAIN + "$" + program)
                    .getDeclaredMethod("main", String[].class);
            main.setAccessible(true);
            main.invoke(null, (Object) new String[0]);
            var seen = loader.loadClass(MAIN).getDeclaredField("SEEN");
            seen.setAccessible(true);
            return ((Set<?>) seen.get(null)).stream().map(String.class::cast)
                    .collect(Collectors.toCollection(TreeSet::new));
        }
    }

    public static String options(String cs, boolean option) {
        return "cs:" + cs + ";implicit-entries:false;only-app:false;"
                + "distinguish-string-constants:all;reflection-inference:string-constant;"
                + "pfg-transfer-union:true;reflection-unresolved-cast-instances:64;"
                + "initialize-default-superinterfaces:true;" + ProxyModel.OPTION + ":" + option
                + ";plugins:[" + FewBodiesPlugin.class.getName() + "]";
    }

    public static String[] arguments(Path classes, String program, String options) {
        return new String[]{"-cp", classes.toString(), "-m", MAIN + "$" + program,
                "-a", PointerAnalysis.ID + "=" + options + ";"};
    }

    private static void solve(String program, String cs, boolean option) {
        Main.main(arguments(classes, program, options(cs, option)));
    }

    /**
     * @return for every noting method of the program, the types of the
     * objects that its parameter holds
     */
    private static Set<String> arrivals(String program) {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JClass main = Objects.requireNonNull(
                World.get().getClassHierarchy().getClass(MAIN + "$" + program));
        Set<String> arrivals = new TreeSet<>();
        for (JMethod method : main.getDeclaredMethods()) {
            if (method.isStatic() && method.getParamCount() == 1
                    && method.getParamType(0).getName().equals("java.lang.Object")) {
                Var value = method.getIR().getParam(0);
                pta.getPointsToSet(value).forEach(o ->
                        arrivals.add(method.getName() + " " + nameOf(o.getType())));
            }
        }
        return arrivals;
    }

    private static String nameOf(Type type) {
        if (type instanceof ClassType c
                && c.getName().startsWith(ProxyClasses.NAME_PREFIX)) {
            return "proxy of " + c.getJClass().getInterfaces().stream()
                    .map(JClass::getName).toList();
        }
        return type.getName().equals("java.lang.Object[]") ? "[Ljava.lang.Object;" : type.getName();
    }

    private static ProxyPlaces proxies() {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        ProxyPlaces places = pta.getResult(ProxyPlaces.KEY);
        assertTrue(places.classes().stream()
                .allMatch(c -> c.type().getName().startsWith(ProxyClasses.NAME_PREFIX)));
        return places;
    }

    private static List<String> details(ProxyPlaces.Kind kind) {
        return proxies().rows().stream().filter(r -> r.kind() == kind)
                .map(ProxyPlaces.Row::detail).toList();
    }
}
