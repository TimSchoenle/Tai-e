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

package pascal.taie.analysis.pta;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.pta.core.heap.MergedObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.plugin.assertion.AssertionChecker;
import pascal.taie.analysis.pta.plugin.reflection.ClassObjModel;
import pascal.taie.analysis.pta.plugin.reflection.UnresolvedReflection;
import pascal.taie.config.LoggerConfigs;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Reflections;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Soundness of the string-constant reflection model: every target a
 * reflective call can run is a call edge (px/s115). The fixtures carry
 * their own PTAAssert checks; no expected result file is compared.
 */
public class ReflectionSoundnessTest {

    private static final String DIR = "reflsound";

    private static final String MEMBERS = "reflection-members:true";

    private static final String LOG_MANAGER = "java.util.logging.LogManager";

    private static final String LOGGING = "java.util.logging.Logging";

    private static final String LOGGING_MX_BEAN = "java.util.logging.LoggingMXBean";

    @Test
    void neitherTheResultCastNorTheStaticArgumentTypeRulesOutATarget() {
        Tests.testPTA(false, DIR, "TypeMatch");
    }

    @Test
    void argumentTypesRuleOutOnlyTargetsTheJvmRefuses() {
        Tests.testPTA(false, DIR, "ArgTypes");
    }

    @Test
    void getMethodFindsTheMethodsOfTheSuperinterfaces() {
        Tests.testPTA(false, DIR, "GetMethodIface");
    }

    @Test
    void memberArraysAndFieldLookupsReachTheMembers() {
        Tests.testPTA(false, DIR, "MemberArrays", MEMBERS);
    }

    @Test
    void withoutTheMembersOptionTheMembersAreNotModelled() {
        AssertionError error = assertThrows(AssertionError.class,
                () -> Tests.testPTA(false, DIR, "MemberArrays"));
        assertTrue(error.getMessage().contains("MaListed: void listed()"),
                error.getMessage());
    }

    @Test
    void reflectiveStaticUseInitializesTheClass() {
        Tests.testPTA(false, DIR, "ClassInit", MEMBERS);
    }

    @ParameterizedTest
    @ValueSource(strings = {"string-constant", "solar"})
    void forNameOfAModuleFindsTheNamedClass(String inference) {
        Tests.testPTA(false, DIR, "ForNameModule", "reflection-inference:" + inference);
        assertEquals(1, answersOf("ForNameModule", "absentName").size());
    }

    @Test
    void forNameOfAModuleAndAnUnknownNameAnswersTheUnknownClass() {
        Tests.testPTA(false, DIR, "ForNameModuleUnknown");
        assertUnreached("<FmUnknown: void <clinit>()>");
        assertTrue(unresolvedForNames().contains(forNameOf(
                method("<ForNameModuleUnknown: void main(java.lang.String[])>"))));
    }

    @Test
    void forNameOfAModuleAndTheNameOfAClassIsResolved() {
        Tests.testPTA(false, DIR, "ForNameModule");
        // the only name of no class
        assertEquals(Set.of(siteIn("ForNameModule", "absentName")), unresolvedForNames());
    }

    /**
     * A constant that is only the name of a method of the world, and one of
     * a class outside of it, can name a class that exists at run time.
     */
    @Test
    void forNameOfAModuleAndANameOutsideTheWorldIsReported() {
        Tests.testPTA(false, DIR, "ForNameModuleOutside",
                "distinguish-string-constants:reflection");
        assertEquals(Set.of(siteIn("ForNameModuleOutside", "memberName"),
                siteIn("ForNameModuleOutside", "outside")), unresolvedForNames());
        assertEquals(1, answersOf("ForNameModuleOutside", "memberName").size());
        assertEquals(1, answersOf("ForNameModuleOutside", "outside").size());
        assertEquals(1, answersOf("ForNameModuleOutside", "known").size());
        // the first is a constant of its own, the second the merged one
        assertFalse(nameOf("ForNameModuleOutside", "memberName") instanceof MergedObj);
        assertTrue(nameOf("ForNameModuleOutside", "outside") instanceof MergedObj);
    }

    /**
     * A class that the program refers to and that is not on the class path
     * is phantom: it is found, but nothing is known of it.
     */
    @Test
    void forNameOfAModuleAndTheNameOfAPhantomClassIsReported(@TempDir Path classes) throws IOException {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "--release", "17", "-d", classes.toString(),
                "src/test/resources/pta/" + DIR + "/phantom/ForNameModulePhantom.java"));
        Files.delete(classes.resolve("FmPhantom.class"));
        analyseCompiled(classes, "ForNameModulePhantom", "string-constant");
        JClass phantom = World.get().getClassHierarchy().getClass("FmPhantom");
        assertNotNull(phantom);
        assertTrue(phantom.isPhantom());
        assertEquals(Set.of(siteIn("ForNameModulePhantom", "missing")), unresolvedForNames());
        // the phantom class and the unknown class
        assertEquals(2, answersOf("ForNameModulePhantom", "missing").size());
        assertEquals(1, answersOf("ForNameModulePhantom", "present").size());
    }

    /**
     * The overloads of forName without a module, and loadClass.
     */
    @Test
    void classLookupsOfANameOutsideTheWorldAreReported() {
        Tests.testPTA(false, DIR, "ForNameOutside",
                "distinguish-string-constants:reflection");
        assertEquals(Set.of("memberByName", "memberByLoader", "memberByLoadClass"),
                reportedMethods("ForNameOutside"));
        for (String overload : CLASS_LOOKUPS) {
            assertEquals(1, resultOf("ForNameOutside", "member" + overload).size(), overload);
            assertEquals(1, resultOf("ForNameOutside", "known" + overload).size(), overload);
        }
    }

    /** Solar does not model loadClass. */
    @Test
    void solarTakesForNameOfANameOutsideTheWorldAsAnUnknownClass() {
        Tests.testPTA(false, DIR, "ForNameOutside",
                "reflection-inference:solar",
                "distinguish-string-constants:reflection");
        for (String overload : List.of("ByName", "ByLoader")) {
            assertEquals(1, resultOf("ForNameOutside", "member" + overload).size(), overload);
            assertEquals(1, resultOf("ForNameOutside", "known" + overload).size(), overload);
        }
    }

    /**
     * The lookups that would find a phantom class, and the lookups that find
     * nothing of one; the same ones of a present class, and those that need
     * no member, are not reported.
     */
    @Test
    void lookupsOfAndOnAPhantomClassAreReported(@TempDir Path classes) throws IOException {
        analyseForNamePhantom(classes, "string-constant");
        assertEquals(Set.of("missingByName", "missingByLoader", "missingByLoadClass",
                        "phantomMethods", "phantomMethod", "phantomFields", "phantomField",
                        "phantomConstructor", "phantomConstructors", "phantomNewInstance",
                        "phantomAllocate"),
                reportedMethods("ForNamePhantom"));
        for (String overload : CLASS_LOOKUPS) {
            // the phantom class and the unknown class
            assertEquals(2, resultOf("ForNamePhantom", "missing" + overload).size(), overload);
            assertEquals(1, resultOf("ForNamePhantom", "present" + overload).size(), overload);
        }
        // a phantom class gives no object of Unsafe.allocateInstance, a present one its object
        assertEquals(Set.of(), resultOf("ForNamePhantom", "phantomAllocate"));
        assertEquals(Set.of("FnPresent"), allocatedTypes());
        assertEquals(allocatedObjs(), resultOf("ForNamePhantom", "presentAllocate"));
    }

    /**
     * Unsafe.allocateInstance gives one object of each class it allocates
     * (T1, T3-T5, T7: the fixture's own checks), one for all calls and
     * contexts, and reports the call on an unknown class (T6).
     */
    @Test
    void allocateInstanceGivesOneObjectPerAllocatableClass() {
        Tests.testPTA(false, DIR, "AllocateInstance", "cs:1-call");
        assertEquals(Set.of("AiFoo", "AiOne", "AiFirst", "AiSecond"), allocatedTypes());
        assertEquals(4, pta().getCSObjects().stream()
                .filter(csObj -> ClassObjModel.isAllocated(csObj.getObject()))
                .count());
        Set<Invoke> reported = pta().getResult(UnresolvedReflection.KEY);
        assertEquals(Set.of("unknown"), reported.stream()
                .filter(invoke -> invoke.getMethodRef().getName().equals("allocateInstance"))
                .map(invoke -> invoke.getContainer().getName())
                .collect(Collectors.toSet()));
    }

    /**
     * jdk.internal.misc.Unsafe.allocateInstance gives the object too (T2).
     */
    @Test
    void allocateInstanceOfTheInternalUnsafeGivesAnObject(@TempDir Path classes) throws IOException {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "-source", "17", "-target", "17",
                "--add-exports", "java.base/jdk.internal.misc=ALL-UNNAMED",
                "-d", classes.toString(),
                "src/test/resources/pta/" + DIR + "/internal/AllocateInstanceInternal.java"));
        analyseCompiled(classes, "AllocateInstanceInternal", "string-constant");
        assertEquals(Set.of("AiiFoo"), allocatedTypes());
        assertEquals(allocatedObjs(), resultOf("AllocateInstanceInternal", "made"));
        assertTrue(pta().getCallGraph().contains(method("<AiiFoo: void m()>")));
    }

    /**
     * The names of the types of the objects Unsafe.allocateInstance gave.
     */
    private static Set<String> allocatedTypes() {
        return allocatedObjs().stream()
                .map(obj -> obj.getType().getName())
                .collect(Collectors.toSet());
    }

    private static Set<Obj> allocatedObjs() {
        return pta().getObjects().stream()
                .filter(ClassObjModel::isAllocated)
                .collect(Collectors.toSet());
    }

    @Test
    void solarTakesAPhantomClassAsAnUnknownClass(@TempDir Path classes) throws IOException {
        analyseForNamePhantom(classes, "solar");
        for (String overload : List.of("ByName", "ByLoader")) {
            assertEquals(2, resultOf("ForNamePhantom", "missing" + overload).size(), overload);
            assertEquals(1, resultOf("ForNamePhantom", "present" + overload).size(), overload);
        }
        // an unknown method, which a getMethod on the present class does not give
        assertEquals(1, resultOf("ForNamePhantom", "phantomMethod").size());
        assertFalse(resultOf("ForNamePhantom", "phantomMethod").iterator().next()
                .getAllocation() instanceof JMethod);
        assertEquals(1, resultOf("ForNamePhantom", "presentMethod").size());
        assertTrue(resultOf("ForNamePhantom", "presentMethod").iterator().next()
                .getAllocation() instanceof JMethod);
        // an unknown object
        assertEquals(1, resultOf("ForNamePhantom", "phantomNewInstance").size());
        List<String> log = Files.readAllLines(
                World.get().getOptions().getOutputDir().toPath().resolve("tai-e.log"));
        assertTrue(log.stream().anyMatch(line -> line.contains("[Method.invoke]")
                && line.contains(" phantomInvoke(")), log.toString());
        // a method that getMethod gives for the phantom class has no known class either
        assertTrue(log.stream().anyMatch(line -> line.contains("[Method.invoke]")
                && line.contains(" phantomMethodInvoke(")), log.toString());
    }

    private static final List<String> CLASS_LOOKUPS = List.of("ByName", "ByLoader", "ByLoadClass");

    private static void analyseForNamePhantom(Path classes, String inference) throws IOException {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "17", "-d", classes.toString(),
                "src/test/resources/pta/" + DIR + "/phantom/ForNamePhantom.java"));
        Files.delete(classes.resolve("FnPhantom.class"));
        analyseCompiled(classes, "ForNamePhantom", inference);
        JClass phantom = World.get().getClassHierarchy().getClass("FnPhantom");
        assertNotNull(phantom);
        assertTrue(phantom.isPhantom());
    }

    private static void analyseCompiled(Path classes, String main, String inference) {
        Main.main("-cp", classes.toString(), "-m", main,
                "-a", PointerAnalysis.ID + "=implicit-entries:false;only-app:true;"
                        + "distinguish-string-constants:reflection;"
                        + "reflection-inference:" + inference);
    }

    /**
     * The names of the methods of class {@code main} that contain a call
     * reported as one on an unknown class.
     */
    private static Set<String> reportedMethods(String main) {
        Set<Invoke> calls = pta().getResult(UnresolvedReflection.KEY);
        return calls.stream()
                .map(Invoke::getContainer)
                .filter(method -> method.getDeclaringClass().getName().equals(main))
                .map(JMethod::getName)
                .collect(Collectors.toSet());
    }

    /**
     * What the one returned variable of the method holds.
     */
    private static Set<Obj> resultOf(String main, String name) {
        JMethod method = World.get().getClassHierarchy().getClass(main).getDeclaredMethods().stream()
                .filter(declared -> declared.getName().equals(name))
                .findFirst().orElseThrow();
        assertEquals(1, method.getIR().getReturnVars().size());
        return pta().getPointsToSet(method.getIR().getReturnVars().get(0));
    }

    private static Invoke siteIn(String main, String name) {
        return forNameOf(method("<" + main + ": void " + name + "()>"));
    }

    private static Set<Obj> answersOf(String main, String name) {
        Var result = siteIn(main, name).getResult();
        assertNotNull(result);
        return pta().getPointsToSet(result);
    }

    private static Obj nameOf(String main, String name) {
        return pta().getPointsToSet(siteIn(main, name).getInvokeExp().getArg(1)).iterator().next();
    }

    @Test
    void solarTakesForNameOfAModuleAndAnUnknownNameAsAnUnknownClass() {
        Tests.testPTA(false, DIR, "ForNameModuleLazy", "reflection-inference:solar");
    }

    @ParameterizedTest
    @ValueSource(strings = {"string-constant", "solar"})
    void forNameOfAModuleInTheReflectionLogIsNotInferred(String inference) {
        Tests.testPTA(false, DIR, "ForNameModuleLogged",
                "reflection-inference:" + inference,
                "reflection-log:src/test/resources/pta/reflsound/ForNameModuleLogged.log");
        assertUnreached("<FmNotLogged: void <init>()>");
    }

    /**
     * A logged call takes its target from the log, also for a name of no
     * class: it is not reported as a call on an unknown class.
     */
    @Test
    void forNameOfAModuleInTheReflectionLogIsNotReported() {
        Tests.testPTA(false, DIR, "ForNameModuleLogged",
                "reflection-log:src/test/resources/pta/reflsound/ForNameModuleLogged.log");
        assertEquals(Set.of(), unresolvedForNames());
    }

    /**
     * The Class.forName calls reported as calls on unknown classes.
     */
    private static Set<Invoke> unresolvedForNames() {
        Set<Invoke> calls = pta().getResult(UnresolvedReflection.KEY);
        return calls.stream()
                .filter(ReflectionSoundnessTest::isForName)
                .collect(Collectors.toSet());
    }

    private static void assertUnreached(String signature) {
        assertFalse(pta().getCallGraph().contains(method(signature)), signature);
    }

    @ParameterizedTest
    @ValueSource(strings = {"string-constant", "solar"})
    void forNameOfAModuleLogsTheTargetsPerSite(String inference, @TempDir Path outputDir)
            throws IOException {
        List<String> counts = logOf("ForNameModule", outputDir, inference, "ci").stream()
                .filter(line -> line.startsWith("[Class.forName(Module,String)]"))
                .toList();
        // the largest first, then in the order of the code (the program calls the methods in another)
        assertEquals(List.of("flowingName 2", "lookup 2", "constantName 1",
                "flowingThroughField 1", "foreignModule 1", "unusedResult 1"), counts.stream()
                .map(ReflectionSoundnessTest::methodAndCount)
                .toList(), counts.toString());
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-call"})
    void forNameOfAModuleLogsASiteOnceWhenItReachesACount(String cs, @TempDir Path outputDir)
            throws IOException {
        List<String> log;
        System.setProperty("px.forname.report", "2");
        try {
            log = logOf("ForNameModule", outputDir, "string-constant", cs);
        } finally {
            System.clearProperty("px.forname.report");
        }
        List<String> reached = log.stream()
                .filter(line -> line.startsWith("[Class.forName(Module,String) reached]"))
                .toList();
        // the only sites with two targets, and no site without a module
        assertEquals(2, reached.size(), reached.toString());
        assertTrue(reached.stream().allMatch(line -> line.endsWith("#targets: 2")),
                reached.toString());
        assertTrue(reached.stream().anyMatch(line -> line.contains("flowingName")),
                reached.toString());
        assertTrue(reached.stream().anyMatch(line -> line.contains("lookup")),
                reached.toString());
    }

    @Test
    void forNameOfAModuleLogsEveryCountBelowTenFromOneOn(@TempDir Path outputDir) throws IOException {
        assertEquals(List.of("nine 1", "nine 2", "nine 3", "nine 4", "nine 5", "nine 6", "nine 7",
                "nine 8", "nine 9", "ten 1", "ten 10", "ten 2", "ten 3", "ten 4", "ten 5", "ten 6",
                "ten 7", "ten 8", "ten 9", "two 1", "two 2"), reachedCounts("1", outputDir));
    }

    @Test
    void forNameOfAModuleLogsACountOfTenByDefault(@TempDir Path outputDir) throws IOException {
        assertEquals(List.of("ten 10"), reachedCounts(null, outputDir));
    }

    @ParameterizedTest
    @ValueSource(strings = {"0", "-1", "-10"})
    void forNameOfAModuleLogsNoCountWhenTheFirstIsNotPositive(String first, @TempDir Path outputDir)
            throws IOException {
        assertEquals(List.of(), reachedCounts(first, outputDir));
    }

    /**
     * The method and the count of each line that says that a site of
     * ForNameModuleReport reached a count, sorted.
     */
    private static List<String> reachedCounts(@Nullable String first, Path outputDir)
            throws IOException {
        List<String> log;
        if (first != null) {
            System.setProperty("px.forname.report", first);
        }
        try {
            log = logOf("ForNameModuleReport", outputDir, "string-constant", "ci");
        } finally {
            System.clearProperty("px.forname.report");
        }
        // the lines at the end do not depend on the property
        assertEquals(3, log.stream()
                .filter(line -> line.startsWith("[Class.forName(Module,String)]"))
                .count(), log.toString());
        return log.stream()
                .filter(line -> line.startsWith("[Class.forName(Module,String) reached]"))
                .map(ReflectionSoundnessTest::methodAndCount)
                .sorted()
                .toList();
    }

    private static String methodAndCount(String line) {
        return line.replaceFirst(".*?: \\S+ (\\w+)\\(.* ", "$1 ");
    }

    /**
     * Solves a program with an output directory of its own. The default
     * one is shared by the test JVMs that run at the same time, and each of
     * them overwrites its tai-e.log. The logger is reconfigured before the run
     * because a run that threw leaves its log file attached, which would take
     * the place of the new one, and after it to close the file on every path.
     */
    private static List<String> logOf(
            String main, Path outputDir, String inference, String cs) throws IOException {
        LoggerConfigs.reconfigure();
        try {
            Main.main("--output-dir", outputDir.toString(),
                    "-cp", "src/test/resources/pta",
                    "-cp", "src/test/resources/pta/" + DIR,
                    "-m", main,
                    "-a", PointerAnalysis.ID + "=implicit-entries:false;only-app:true;"
                            + "distinguish-string-constants:all;"
                            + "reflection-inference:" + inference + ";"
                            + "cs:" + cs + ";"
                            + "plugins:[" + AssertionChecker.class.getName() + "]");
        } finally {
            LoggerConfigs.reconfigure();
        }
        return Files.readAllLines(outputDir.resolve("tai-e.log"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"string-constant", "solar"})
    void forNameOfAModuleAndAMergedStringAnswersTheUnknownClass(String inference) {
        Tests.testPTA(false, DIR, "ForNameModuleMerged",
                "reflection-inference:" + inference,
                "distinguish-string-constants:reflection");
        Invoke forName = forNameOf(method("<ForNameModuleMerged: void merged()>"));
        Obj merged = pta().getPointsToSet(forName.getInvokeExp().getArg(1)).iterator().next();
        assertTrue(merged instanceof MergedObj, merged.toString());
        assertEquals(1, pta().getPointsToSet(forName.getResult()).size());
    }

    /**
     * LoggingMXBeanAccess#loadLoggingClass has two constant names for one
     * parameter, so its one forName answers both classes to both callers.
     */
    @Test
    void forNameOfAModuleInTheJdkFindsTheLoggingClasses() {
        runLoggingMXBeanAccess("string-constant");
        assertEquals(Set.of(LOG_MANAGER, LOGGING_MX_BEAN), loadedLoggingClasses());
        CallGraph<Invoke, JMethod> callGraph = pta().getCallGraph();
        // LoggingMXBean has no class initializer
        assertTrue(callGraph.contains(method("<" + LOG_MANAGER + ": void <clinit>()>")));
        Invoke reflective = method(LoggingMXBeanAccessPlugin.GET_IMPLEMENTATION)
                .getIR().invokes(false)
                .filter(invoke -> invoke.getMethodRef().getName().equals("invoke"))
                .findFirst().orElseThrow();
        assertTrue(callGraph.getCalleesOf(reflective).contains(method(
                "<" + LOG_MANAGER + ": java.util.logging.LoggingMXBean getLoggingMXBean()>")));
        // methodsMap takes the methods of both classes
        Var value = method("<java.util.HashMap: java.lang.Object putIfAbsent"
                + "(java.lang.Object,java.lang.Object)>").getIR().getParam(1);
        Set<String> declaring = pta().getPointsToSet(value).stream()
                .map(Obj::getAllocation)
                .filter(JMethod.class::isInstance)
                .map(member -> ((JMethod) member).getDeclaringClass().getName())
                .collect(Collectors.toSet());
        assertTrue(declaring.containsAll(Set.of(LOG_MANAGER, LOGGING_MX_BEAN)),
                declaring.toString());
    }

    /**
     * The implementation object of LoggingMXBeanAccess comes from the model
     * of Class.forName(Module, String), and its reflective call reaches the
     * implementation of every method of LoggingMXBean. The bodies that could
     * bring other objects (of Class, Method and most of the JDK) are not
     * analysed here.
     */
    @Test
    void forNameOfAModuleInTheJdkBringsTheLoggingImplementationToItsCall() {
        Tests.testPTA(false, DIR, "ForNameModuleJdk", "only-app:false", MEMBERS,
                "reflection-inference:string-constant",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                "reflection-empty-arrays:true",
                "reflection-exact-params:true",
                "reflection-tested-constructors:true",
                "plugins:[" + LoggingMXBeanAccessPlugin.class.getName() + "]");
        JMethod access = method("<" + LoggingMXBeanAccessPlugin.ACCESS
                + ": java.lang.Object invoke(java.lang.String,java.lang.Object[])>");
        Invoke reflective = access.getIR().invokes(false)
                .filter(invoke -> invoke.getMethodRef().getDeclaringClass().getName()
                        .equals(ClassNames.METHOD))
                .findFirst().orElseThrow();
        Set<String> receivers = pta().getPointsToSet(reflective.getInvokeExp().getArg(0)).stream()
                .map(obj -> obj.getType().getName())
                .collect(Collectors.toSet());
        assertTrue(receivers.contains(LOGGING), receivers.toString());
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        JClass logging = hierarchy.getClass(LOGGING);
        JClass bean = hierarchy.getClass(LOGGING_MX_BEAN);
        assertNotNull(logging);
        assertNotNull(bean);
        Set<JMethod> implementations = Reflections.getMethods(bean)
                .filter(method -> method.getDeclaringClass() == bean)
                .map(method -> hierarchy.dispatch(logging, method.getRef()))
                .collect(Collectors.toSet());
        assertFalse(implementations.isEmpty());
        Set<JMethod> callees = pta().getCallGraph().getCalleesOf(reflective);
        assertTrue(callees.containsAll(implementations), callees.toString());
    }

    @Test
    void solarIgnoresForNameOfAModuleInLibraryCode() {
        runLoggingMXBeanAccess("solar");
        assertEquals(Set.of(), loadedLoggingClasses());
        assertUnreached("<" + LOG_MANAGER + ": void <clinit>()>");
    }

    private static void runLoggingMXBeanAccess(String inference) {
        Tests.testPTA(false, DIR, "ForNameModuleJdk", "only-app:false",
                "reflection-inference:" + inference, MEMBERS,
                "plugins:[" + LoggingMXBeanAccessPlugin.class.getName() + "]");
    }

    /**
     * The classes the forName call of LoggingMXBeanAccess answers; both
     * names must reach the call.
     */
    private static Set<String> loadedLoggingClasses() {
        Invoke forName = pta().getCallGraph().reachableMethods()
                .filter(method -> method.getDeclaringClass().getName()
                        .startsWith(LoggingMXBeanAccessPlugin.ACCESS))
                .flatMap(method -> method.getIR().invokes(false))
                .filter(ReflectionSoundnessTest::isForName)
                .findFirst().orElseThrow();
        assertEquals(2, pta().getPointsToSet(forName.getInvokeExp().getArg(1)).size());
        Var result = forName.getResult();
        assertNotNull(result);
        return pta().getPointsToSet(result).stream()
                .map(obj -> ((ClassLiteral) obj.getAllocation()).getTypeValue().getName())
                .collect(Collectors.toSet());
    }

    private static Invoke forNameOf(JMethod method) {
        return method.getIR().invokes(false)
                .filter(ReflectionSoundnessTest::isForName)
                .findFirst().orElseThrow();
    }

    private static boolean isForName(Invoke invoke) {
        return invoke.getMethodRef().getName().equals("forName");
    }

    private static PointerAnalysisResult pta() {
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static JMethod method(String signature) {
        JMethod method = World.get().getClassHierarchy().getMethod(signature);
        assertNotNull(method, signature);
        return method;
    }
}
