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

import org.apache.logging.log4j.Level;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.core.Appender;
import org.apache.logging.log4j.core.LogEvent;
import org.apache.logging.log4j.core.LoggerContext;
import org.apache.logging.log4j.core.appender.AbstractAppender;
import org.apache.logging.log4j.core.config.Property;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.lang.reflect.Method;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.util.ArrayList;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-annotations} on fixture {@code Annotated}. Each
 * program runs on the JVM of the test as well and notes what arrives at each
 * of its places; the analysis must have all of it, and nothing more where the
 * element and the type are known.
 */
class AnnotationProxyModelTest {

    private static final String MAIN = "Annotated";

    private static final Path SOURCES = Path.of("src/test/resources/pta/annotated");

    /**
     * What arrives in the analysis and in no run, by program: both results of
     * a test on a value that the analysis does not compute.
     */
    private static final Map<String, Set<String>> MORE = Map.of(
            "ObjectMethods", Set.of("equal Annotated$First", "hash Annotated$First"),
            // a Parameter stands for all: javac writes the annotation of a
            // record component to the constructor's parameter, too
            "Elements", Set.of("ofParameter text on the component"),
            // Throwable.cause starts as the exception itself, and getCause
            // compares the two; the parser's own body makes an exception
            // whose text the solver does not know
            // the variable of the body holds what makes it throw, too; the
            // text as in Missing
            "IndirectDefaults", Set.of("missing sun.reflect.annotation.TypeNotPresentExceptionProxy",
                    "typeName text [unknown]"),
            "Missing", Set.of("cause java.lang.TypeNotPresentException", "typeName text [unknown]"));

    @TempDir
    private static Path classes;

    /**
     * Analyses, of the JDK, only the bodies that annotations need.
     */
    public static class AnnotationBodiesPlugin implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        /**
         * @return whether the bodies of the class are analysed, too
         */
        protected boolean isNeeded(JClass type) {
            return false;
        }

        @Override
        public void onStart() {
            solver.getHierarchy().allClasses()
                    .filter(c -> !isNeeded(c))
                    .filter(c -> !c.getName().startsWith(MAIN) && !c.getName().startsWith("annotated.")
                            && !c.getName().startsWith(ProxyClasses.NAME_PREFIX)
                            && !c.getName().matches("java\\.lang\\.(Integer|String|StringLatin1|StringBuilder"
                            + "|AbstractStringBuilder|ClassLoader|NamedPackage)")
                            && !c.getName().matches("jdk\\.internal\\.loader\\.(BootLoader|ClassLoaders"
                            + "|BuiltinClassLoader)(\\$.*)?")
                            && !c.getName().matches("java\\.util\\.concurrent\\.ConcurrentHashMap(\\$.*)?")
                            && !c.getName().startsWith("sun.reflect.annotation.")
                            && !c.getName().matches("java\\.util\\.(\\w*(Map|List|Collection|Set)|Collections|Arrays"
                            + "|Objects|Optional|Spliterators)(\\$.*)?")
                            && !c.getName().matches("java\\.util\\.(stream|function)\\..*")
                            && !c.getName().matches("java\\.lang\\.(Class|Object|Package|Enum|Throwable|Exception"
                            + "|RuntimeException|TypeNotPresentException)(\\$.*)?")
                            && !c.getName().matches("java\\.lang\\.reflect\\.(Proxy|Method|Field|Constructor"
                            + "|Executable|Parameter|RecordComponent|AccessibleObject|AnnotatedElement)(\\$.*)?"))
                    .forEach(c -> c.getDeclaredMethods().forEach(solver::addIgnoredMethod));
        }
    }

    /**
     * Analyses the bodies that type annotations and type variables need, too.
     */
    public static class TypeBodiesPlugin extends AnnotationBodiesPlugin {

        @Override
        protected boolean isNeeded(JClass type) {
            return type.getName().startsWith("sun.reflect.generics.")
                    || type.getName().startsWith("java.lang.reflect.");
        }
    }

    /**
     * Compares, after the solve, what each call edge returns with the result
     * of its call.
     */
    public static class HeldReturnsPlugin implements Plugin {

        private static int held;

        private static int lackingAndHeld;

        private static final List<String> lackingAndNotHeld = new ArrayList<>();

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onFinish() {
            held = 0;
            lackingAndHeld = 0;
            lackingAndNotHeld.clear();
            CSManager manager = solver.getCSManager();
            solver.getCallGraph().edges().filter(e -> e.getKind() != CallKind.OTHER).forEach(edge -> {
                CSCallSite site = edge.getCallSite();
                JMethod callee = edge.getCallee().getMethod();
                Var result = site.getCallSite().getResult();
                if (result == null || callee.isAbstract() || callee.isNative()) {
                    return;
                }
                Set<Obj> there = objects(manager.getCSVar(site.getContext(), result));
                boolean lacks = callee.getIR().getReturnVars().stream().anyMatch(returned ->
                        !there.containsAll(objects(manager.getCSVar(edge.getCallee().getContext(), returned))));
                if (solver.holdsReturn(site, callee)) {
                    held++;
                    lackingAndHeld += lacks ? 1 : 0;
                } else if (lacks) {
                    lackingAndNotHeld.add(site + " of " + callee);
                }
            });
        }

        private Set<Obj> objects(CSVar var) {
            return solver.getPointsToSetOf(var).objects().map(CSObj::getObject).collect(Collectors.toSet());
        }
    }

    @BeforeAll
    static void compile() throws IOException {
        List<String> arguments = new ArrayList<>(List.of("-nowarn", "-d", classes.toString()));
        try (Stream<Path> sources = Files.walk(SOURCES)) {
            sources.filter(Files::isRegularFile).map(Path::toString).forEach(arguments::add);
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                arguments.toArray(String[]::new)));
        Files.delete(classes.resolve("Annotated$Gone.class"));
        Files.delete(classes.resolve("annotated/OnlyMissing.class"));
        Files.delete(classes.resolve("Annotated$GoneType.class"));
    }

    private static String options(String cs, String mode) {
        return "cs:" + cs + ";implicit-entries:false;only-app:false;"
                + "distinguish-string-constants:all;reflection-inference:string-constant;reflection-members:true;"
                + "pfg-transfer-union:true;reflection-unresolved-cast-instances:64;"
                + "initialize-default-superinterfaces:true;" + ProxyModel.OPTION + ":true;"
                + AnnotationProxyModel.OPTION + ":" + mode
                + ";plugins:[" + AnnotationBodiesPlugin.class.getName() + "]";
    }

    private static void solve(String program, String options) {
        Main.main(new String[]{"-cp", classes.toString(), "-m", MAIN + "$" + program,
                "-a", PointerAnalysis.ID + "=" + options + ";"});
    }

    @ParameterizedTest
    @CsvSource({"Values", "Elements", "Ways", "Defaults", "Missing", "ObjectMethods", "Adapter", "OwnHandler",
            "OnlyNamed", "IndirectDefaults", "OwnElement"})
    void whatArrivesInARunArrivesInTheAnalysisAndNoMore(String program) throws Exception {
        Set<String> expected = run(program);
        assertFalse(expected.isEmpty());
        expected.addAll(MORE.getOrDefault(program, Set.of()));
        solve(program, options("1-obj", "apart"));
        assertEquals(expected, arrivals(program));
    }

    @ParameterizedTest
    @CsvSource({"Values,ci,apart", "Values,1-obj,merged", "Values,ci,merged", "Elements,ci,apart",
            "Elements,1-obj,merged", "Ways,ci,apart", "Ways,1-obj,merged", "Defaults,ci,merged",
            "Missing,ci,merged", "ObjectMethods,ci,merged", "Adapter,ci,apart", "Adapter,1-obj,merged",
            "OwnHandler,ci,merged", "Unknown,ci,merged", "Unknown,1-obj,apart",
            "OnlyNamed,ci,merged", "IndirectDefaults,ci,merged", "OwnElement,ci,merged"})
    void nothingOfARunIsMissing(String program, String cs, String mode) throws Exception {
        Set<String> expected = run(program);
        solve(program, options(cs, mode));
        Set<String> missing = new TreeSet<>(expected);
        missing.removeAll(arrivals(program));
        assertEquals(Set.of(), missing);
    }

    /**
     * The solver says of each call whether its result is without what the
     * body returns, so that a writer of results can tell a rule from a loss.
     */
    @Test
    void theCallsWithoutTheReturnOfTheirBodyAreTold() {
        solve("Values", options("ci", "merged").replace("plugins:[",
                "plugins:[" + HeldReturnsPlugin.class.getName() + ","));
        assertEquals(List.of(), HeldReturnsPlugin.lackingAndNotHeld);
        assertTrue(HeldReturnsPlugin.held >= HeldReturnsPlugin.lackingAndHeld);
        assertTrue(HeldReturnsPlugin.lackingAndHeld > 0, "no return was held back");
    }

    /**
     * Merged objects mix texts, never classes: only the adapter of the class
     * that is asked is made.
     */
    @Test
    void mergedObjectsKeepTheClassesApart() throws Exception {
        solve("Adapter", options("1-obj", "merged"));
        assertEquals(run("Adapter"), arrivals("Adapter"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"Values", "Elements", "Ways", "Defaults", "Missing", "ObjectMethods",
            "Unknown", "OnlyNamed", "IndirectDefaults", "OwnElement"})
    void withoutTheOptionSomethingIsMissing(String program) throws Exception {
        solve(program, options("ci", "none"));
        assertFalse(arrivals(program).containsAll(run(program)), () -> arrivals(program).toString());
    }

    /**
     * The world has a class that only a default value, the annotation of a
     * record component or no name at all (a package's) tells, but not
     * without the option.
     */
    @Test
    void theWorldHasTheClassesThatOnlyAnnotationsName() {
        List<String> names = List.of("annotated.OnlyByDefault", "annotated.OnlyInArray",
                "annotated.OnlyByComponent", "annotated.package-info");
        solve("OnlyNamed", options("ci", "none"));
        assertEquals(List.of(), names.stream().filter(AnnotationProxyModelTest::isInTheWorld).toList());
        solve("OnlyNamed", options("ci", "merged"));
        assertEquals(names, names.stream().filter(AnnotationProxyModelTest::isInTheWorld).toList());
        assertFalse(isInTheWorld("annotated.OnlyMissing"), "no phantom class for a missing one");
    }

    private static boolean isInTheWorld(String name) {
        return World.get().getClassHierarchy().getClass(name) != null;
    }

    /**
     * An element with methods of its own is analysed like any other code:
     * no row says that something is open there.
     */
    @Test
    void anOwnElementIsNotOpen() {
        assertEquals(List.of(), openRows("OwnElement", options("ci", "merged")));
    }

    private static String withTypes(String options) {
        return options.replace(";plugins:", ";" + AnnotationProxyModel.TYPES_OPTION + ":true;plugins:")
                .replace(AnnotationBodiesPlugin.class.getName(), TypeBodiesPlugin.class.getName());
    }

    /**
     * Without the option nothing of a run arrives; with it all of it,
     * no annotation that the JVM leaves out, and no row says that something
     * is open.
     */
    @ParameterizedTest
    @CsvSource({"ci,merged", "ci,apart", "1-obj,merged"})
    void typeAnnotationsArrive(String cs, String mode) throws Exception {
        Set<String> expected = run("OnTypes");
        assertEquals(6, expected.size(), expected::toString);
        String options = options(cs, mode);
        solve("OnTypes", options.replace(AnnotationBodiesPlugin.class.getName(), TypeBodiesPlugin.class.getName()));
        assertTrue(arrivals("OnTypes").stream().noneMatch(expected::contains), arrivals("OnTypes")::toString);
        assertEquals(List.of(), openRows("OnTypes", withTypes(options)));
        Set<String> missing = new TreeSet<>(expected);
        missing.removeAll(arrivals("OnTypes"));
        assertEquals(Set.of(), missing);
        assertTrue(arrivals("OnTypes").stream().noneMatch(there -> there.contains("InTheFile")));
    }

    @Test
    void typeAnnotationsNeedTheModel() {
        Throwable thrown = assertThrows(Throwable.class, () -> solve("OnTypes", withTypes(options("ci", "none"))));
        while (thrown.getCause() != null) {
            thrown = thrown.getCause();
        }
        assertEquals("reflection-type-annotations needs reflection-annotations", thrown.getMessage());
    }

    @Test
    void elementsWithoutARuleAreNamed() {
        List<String> rows = openRows("LeftOpen", options("ci", "merged"));
        for (String type : List.of("AnnotatedTypeBaseImpl", "TypeAnnotationParser")) {
            assertTrue(rows.stream().anyMatch(row -> row.contains(type)), () -> type + " in " + rows);
        }
    }

    /**
     * A type whose class the world does not have: a row tells it, and the
     * other classes that arrive keep their annotations.
     */
    @Test
    void aTypeWithoutAClassIsNamed() throws Exception {
        List<String> rows = openRows("Absent", options("1-obj", "apart")
                .replace("plugins:[", "plugins:[" + AbsentClassPlugin.class.getName() + ","));
        assertEquals(1, rows.stream().filter(row -> row.contains("not.in.the.World")).count(), rows::toString);
        assertEquals(run("Absent"), arrivals("Absent"));
    }

    /**
     * Gives {@code Annotated.Absent.ask} the class object of a type without
     * a class.
     */
    public static class AbsentClassPlugin implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            JMethod method = csMethod.getMethod();
            if (method.getName().equals("ask")) {
                Obj type = solver.getHeapModel().getConstantObj(
                        ClassLiteral.get(solver.getTypeSystem().getClassType("not.in.the.World")));
                solver.addVarPointsTo(csMethod.getContext(), method.getIR().getParam(0), type);
            }
        }
    }

    private static List<String> openRows(String program, String options) {
        return logged(program, options, "[annotation OPEN]");
    }

    /**
     * @return the messages of a solve that begin with a text
     */
    private static List<String> logged(String program, String options, String begin) {
        List<String> rows = new ArrayList<>();
        Appender appender = new AbstractAppender("AnnotationRows", null, null, true, Property.EMPTY_ARRAY) {
            @Override
            public void append(LogEvent event) {
                String message = event.getMessage().getFormattedMessage();
                if (message.startsWith(begin)) {
                    rows.add(message);
                }
            }
        };
        appender.start();
        LoggerContext context = (LoggerContext) LogManager.getContext(false);
        context.getConfiguration().getRootLogger().addAppender(appender, Level.INFO, null);
        context.updateLoggers();
        try {
            solve(program, options);
        } finally {
            context.getConfiguration().getRootLogger().removeAppender("AnnotationRows");
            context.updateLoggers();
            appender.stop();
        }
        return rows;
    }

    @Test
    void theOptionNeedsProxyClasses() {
        Throwable thrown = assertThrows(Throwable.class, () -> solve("Adapter",
                options("ci", "merged").replace(ProxyModel.OPTION + ":true", ProxyModel.OPTION + ":false")));
        while (thrown.getCause() != null) {
            thrown = thrown.getCause();
        }
        assertEquals(ConfigException.class, thrown.getClass());
        assertEquals("reflection-annotations needs proxy-classes", thrown.getMessage());
    }

    @Test
    void theRowsAreWritten() throws Exception {
        List<String> end = logged("Values", options("ci", "merged"), "reflection-annotations: ");
        Path written = World.get().getOptions().getOutputDir().toPath()
                .resolve(AnnotationProxyModel.FILE);
        String file = Files.readString(written);
        String digest = HexFormat.of().formatHex(
                MessageDigest.getInstance("SHA-256").digest(Files.readAllBytes(written)));
        assertEquals(1, end.size(), end::toString);
        assertTrue(end.get(0).endsWith(" " + file.lines().count() + " rows with SHA-256 " + digest
                + " in " + written), end::toString);
        assertFalse(file.contains("\r"));
        assertTrue(file.endsWith("\n"));
        List<String> rows = file.lines().toList();
        assertTrue(rows.stream().anyMatch(row -> row.startsWith("class\tAnnotated$Values$Written\t-\t-\tAnnotated$All\tgiven\t")
                && row.contains("text=\"written\"") && row.contains("type=c:LAnnotated$Third;")), rows::toString);
        assertTrue(rows.stream().anyMatch(row -> row.startsWith("default\tAnnotated$All\ttexts\t")
                && row.endsWith("[\"first\", \"second\"]")));
        assertTrue(rows.stream().anyMatch(row -> row.contains("\tAnnotated$GoneType\tno class\t")));
        assertTrue(rows.stream().noneMatch(row -> row.contains(ProxyClasses.NAME_PREFIX)));
    }

    private static Set<String> run(String program) throws Exception {
        try (URLClassLoader loader = new URLClassLoader(new URL[]{classes.toUri().toURL()},
                ClassLoader.getPlatformClassLoader())) {
            Method main = loader.loadClass(MAIN + "$" + program).getDeclaredMethod("main", String[].class);
            main.setAccessible(true);
            main.invoke(null, (Object) new String[0]);
            var seen = loader.loadClass(MAIN).getDeclaredField("SEEN");
            seen.setAccessible(true);
            return ((Set<?>) seen.get(null)).stream().map(String.class::cast)
                    .collect(Collectors.toCollection(TreeSet::new));
        }
    }

    /**
     * @return for every noting method of the program, what its parameter holds
     */
    private static Set<String> arrivals(String program) {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN + "$" + program));
        Set<String> arrivals = new TreeSet<>();
        for (JMethod method : main.getDeclaredMethods()) {
            if (method.isStatic() && method.getParamCount() == 1
                    && method.getParamType(0).getName().equals("java.lang.Object")) {
                pta.getPointsToSet(method.getIR().getParam(0)).forEach(o ->
                        arrivals.add(method.getName() + " " + nameOf(o)));
            }
        }
        return arrivals;
    }

    private static String nameOf(Obj object) {
        if (object.getAllocation() instanceof StringLiteral text) {
            return "text " + text.getString();
        } else if (object.getAllocation() instanceof ClassLiteral type) {
            return "class " + type.getTypeValue().getName();
        } else if (object.getType() instanceof ClassType c && c.getName().startsWith(ProxyClasses.NAME_PREFIX)) {
            return "proxy of " + c.getJClass().getInterfaces().stream().map(JClass::getName).toList();
        }
        return switch (object.getType().getName()) {
            case "int[]" -> "[I";
            case "java.lang.String" -> "text of unknown content";
            default -> object.getType().getName();
        };
    }
}
