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

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Collection;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The class objects that lead to other classes, with fixture
 * {@code pta/classobj/ClassObjs.java}, which javac compiles and the JVM runs:
 * the analysis reaches each method that the run reaches, or reports the call
 * that asked an unknown class for it.
 */
class ClassObjTest {

    private static final Path SOURCES = Path.of("src/test/resources/pta/classobj");

    /**
     * The reflective options of the production profile.
     */
    private static final String OPTIONS = "implicit-entries:false;reflection-inference:string-constant;"
            + "reflection-members:true;reflection-members-unify:true;";

    /**
     * The names that the run records and the analysis need not reach; each
     * is the name of the method whose reflective call is reported.
     */
    private static final Set<String> REPORTED = Set.of(
            "unknownName", "unknownSuper", "reference", "reflected", "arrayType",
            "memberReference", "memberName");

    @TempDir
    static Path classes;

    private static final Set<String> RAN = new TreeSet<>();

    @BeforeAll
    static void runClassObjs() throws Exception {
        RAN.addAll(compileAndRun("ClassObjs"));
    }

    private static Set<String> compileAndRun(String name) throws Exception {
        Set<String> ran = new TreeSet<>();
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "17", "-d", classes.toString(), SOURCES.resolve(name + ".java").toString()));
        try (URLClassLoader loader = new URLClassLoader(new URL[]{classes.toUri().toURL()},
                ClassLoader.getPlatformClassLoader())) {
            Class<?> main = loader.loadClass(name);
            main.getMethod("main", String[].class).invoke(null, (Object) new String[0]);
            for (Object seen : (Collection<?>) main.getField("SEEN").get(null)) {
                ran.add(seen.toString());
            }
        }
        return ran;
    }

    private static Set<String> analyse(String main, String options) {
        Main.main("-cp", classes.toString(), "-m", main, "-a", "pta=" + OPTIONS + options);
        PointerAnalysisResult result = World.get().getResult(PointerAnalysis.ID);
        Set<String> names = new TreeSet<>();
        result.getCallGraph().reachableMethods()
                .filter(m -> m.getDeclaringClass().isApplication() && !m.isAbstract())
                .map(JMethod::getIR)
                .forEach(ir -> ir.invokes(true)
                        .filter(i -> i.isStatic() && i.getMethodRef().getName().equals("hit"))
                        .forEach(i -> names.add(((StringLiteral) i.getInvokeExp().getArg(0)
                                .getConstValue()).getString())));
        return names;
    }

    /**
     * @return the methods of the fixture with a reported call.
     */
    private static Set<String> reported(String main) throws IOException {
        Pattern line = Pattern.compile("\\[unknown class] \\S+ <" + main + ": \\S+ (\\w+)\\(.*");
        Set<String> methods = new TreeSet<>();
        for (String text : Files.readAllLines(
                World.get().getOptions().getOutputDir().toPath().resolve("tai-e.log"))) {
            Matcher matcher = line.matcher(text);
            if (matcher.find()) {
                methods.add(matcher.group(1));
            }
        }
        return methods;
    }

    @ParameterizedTest
    @ValueSource(strings = {
            "cs:ci;",
            "cs:ci;lambda-shared-edges:true;lambda-own-args-direct:true;lambda-site-sources:true;lambda-deterministic-order:true;"
                    + "lambda-shared-captured-passes:true;share-points-to-sets:true;call-hubs:true;"})
    void whatRunsIsReachedOrReported(String options) throws IOException {
        Set<String> expected = new TreeSet<>(RAN);
        assertTrue(expected.removeAll(REPORTED));
        Set<String> reached = analyse("ClassObjs", options);
        Set<String> missing = new TreeSet<>(expected);
        missing.removeAll(reached);
        assertEquals(Set.of(), missing);
        assertTrue(reported("ClassObjs").containsAll(REPORTED), reported("ClassObjs").toString());
        assertTrue(reached.stream().noneMatch(name -> name.startsWith("never")), reached.toString());
    }

    @Test
    void classesWithoutOtherSources() throws Exception {
        assertEquals(Set.of("genericSuper", "genericInterface", "inner", "nestHost", "nestMembers", "asked", "askedElement"), compileAndRun("Alone"));
        Set<String> reached = analyse("Alone", "cs:ci;only-app:true;");
        assertTrue(reached.containsAll(Set.of("genericSuper", "genericInterface", "inner", "nestHost", "nestMembers")), reached.toString());
        assertTrue(reported("Alone").containsAll(Set.of("asked", "askedElement")), reported("Alone").toString());
        assertTrue(reached.stream().noneMatch(name -> name.startsWith("never")), reached.toString());
    }

    @Test
    void elementsOfReflectArrays() throws Exception {
        assertEquals(Set.of("got", "put", "box", "refused", "indirect"), compileAndRun("ReflectArrays"));
        Set<String> reached = analyse("ReflectArrays", "cs:ci;");
        assertTrue(reached.containsAll(Set.of("got", "put", "box")), reached.toString());
        assertTrue(reported("ReflectArrays").containsAll(Set.of("indirect")), reported("ReflectArrays").toString());
        assertTrue(reached.stream().noneMatch(name -> name.startsWith("never")), reached.toString());
    }

    @Test
    void componentsOfRecords() throws Exception {
        assertEquals(Set.of("accessor", "type", "genericType", "declaringRecord", "reference"), compileAndRun("Records"));
        Set<String> reached = analyse("Records", "cs:ci;");
        assertTrue(reached.containsAll(Set.of("accessor", "type", "genericType", "declaringRecord")), reached.toString());
        assertTrue(reported("Records").containsAll(Set.of("reference")), reported("Records").toString());
        assertTrue(reached.stream().noneMatch(name -> name.startsWith("never")), reached.toString());
    }

    /**
     * Whether the found member runs, and which one, is asked of the edges:
     * the fixture calls each method around a class itself, too. The test of
     * the name in the fixture keeps inLambda from running, not from being
     * found.
     */
    @Test
    void theMethodAroundAClass() throws Exception {
        assertEquals(Set.of("anonymous", "behindLocal", "constructor", "local", "own", "reference"),
                compileAndRun("Enclosed"));
        analyse("Enclosed", "cs:ci;");
        PointerAnalysisResult result = World.get().getResult(PointerAnalysis.ID);
        Set<String> found = new TreeSet<>();
        result.getCallGraph().edges()
                .filter(edge -> edge.getCallSite().getContainer().getDeclaringClass().getName().equals("Enclosed")
                        && edge.getCallSite().getContainer().getName().startsWith("ask")
                        && Set.of("invoke", "newInstance").contains(edge.getCallSite().getMethodRef().getName())
                        && edge.getCallee().isApplication())
                .forEach(edge -> found.add(edge.getCallSite().getContainer().getName() + " " + edge.getCallee()));
        assertEquals(Set.of(
                "askMethod <Enclosed: java.lang.Class aroundLocal(boolean,long)>",
                "askMethod <Enclosed: java.lang.Class aroundAnonymous(boolean)>",
                "askMethod <Enclosed: java.lang.Class aroundOwn(boolean)>",
                "askMethod <Enclosed: java.lang.Class inLambda()>",
                "askConstructor <Enclosed$Built: void <init>(java.lang.String)>"), found);
        // a call through a method reference is not modelled, but reported
        assertTrue(reported("Enclosed").contains("asked"), reported("Enclosed").toString());
    }

    @Test
    void anInvokeDynamicSiteIsReported() throws Exception {
        assertEquals(Set.of("record"), compileAndRun("Dynamic"));
        analyse("Dynamic", "cs:ci;plugins:[" + CallFromDynamic.class.getName() + "];");
        Set<String> sites = new TreeSet<>();
        for (String text : Files.readAllLines(
                World.get().getOptions().getOutputDir().toPath().resolve("tai-e.log"))) {
            int at = text.indexOf("[unknown class] invokedynamic ");
            if (at >= 0) {
                sites.add(text.substring(at));
            }
        }
        assertTrue(sites.stream().anyMatch(site -> site.contains("<Dynamic$Value: ")), sites.toString());
    }

    /**
     * Adds a call of Class.getSuperclass to the invokedynamic sites of the
     * fixture, as the analysis of method handles may.
     */
    public static class CallFromDynamic implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            JMethod method = csMethod.getMethod();
            if (!method.getDeclaringClass().getName().startsWith("Dynamic") || method.isAbstract()) {
                return;
            }
            JMethod target = solver.getHierarchy().getMethod("<java.lang.Class: java.lang.Class getSuperclass()>");
            method.getIR().invokes(true).filter(Invoke::isDynamic).forEach(site ->
                    solver.addCallEdge(new Edge<>(CallKind.OTHER,
                            solver.getCSManager().getCSCallSite(csMethod.getContext(), site),
                            solver.getCSManager().getCSMethod(solver.getContextSelector().getEmptyContext(), target))));
        }
    }

    @Test
    void theRunRecordsEveryCase() {
        assertEquals(List.of("arrayElement", "arrayType", "component", "declared", "declaring", "enclosing",
                "genericInterface", "genericSuper", "inner", "interfaces", "memberName", "memberReference", "nestHost", "nestMembers",
                "permitted", "reference", "reflected", "super", "superOfSuper", "typeDescriptor",
                "unknownName", "unknownSuper"), List.copyOf(RAN));
    }
}
