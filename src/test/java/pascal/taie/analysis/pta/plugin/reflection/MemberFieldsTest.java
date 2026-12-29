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
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.lang.reflect.Method;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-member-fields} on fixture {@code MemberFields}:
 * each program but one runs on the JVM of the test as well.
 */
class MemberFieldsTest {

    private static final String MAIN = "MemberFields";

    @TempDir
    private static Path classes;

    /**
     * Analyses, of the JDK, only the bodies of the member classes and of {@code Object}.
     */
    public static class MemberBodiesPlugin implements Plugin {

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            solver.getHierarchy().allClasses()
                    .filter(c -> !c.getName().startsWith(MAIN) && !c.getName().equals("java.lang.Object")
                            && !c.getName().matches("java\\.lang\\.reflect\\."
                            + "(Method|Field|Constructor|Executable|Parameter|RecordComponent)(\\$.*)?"))
                    .forEach(c -> c.getDeclaredMethods().forEach(solver::addIgnoredMethod));
        }
    }

    @BeforeAll
    static void compile() throws IOException {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-parameters", "-d", classes.toString(),
                "src/test/resources/pta/reflection/" + MAIN + ".java"));
        Files.delete(classes.resolve(MAIN + "$Gone.class"));
        Files.delete(classes.resolve(MAIN + "Gone.class"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"OfMethod", "OfConstructor", "OfField", "OfParameter", "OfComponent",
            "Indirect", "Used", "Apart", "Handed", "Stored"})
    void aGetterGivesWhatTheJvmGives(String program) throws Exception {
        solve(program, true);
        assertEquals(run(program), arrivals(program));
    }

    /**
     * As a library of native methods does: without the option the call gives nothing.
     */
    @ParameterizedTest
    @ValueSource(booleans = {true, false})
    void theHandlerOfAProxyMakesTheReturnType(boolean option) throws Exception {
        solve("ByProxy", option, "proxy-classes:true;");
        assertEquals(option ? run("ByProxy") : Set.of(), arrivals("ByProxy"));
    }

    @Test
    void aCopyGivesWhatItsOwnFieldsHold() {
        solve("OfCopy", true);
        assertEquals(Set.of("returnType class MemberFields$Made", "parameterType class MemberFields$Given",
                "parameterType class MemberFields$Second[]"), arrivals("OfCopy"));
    }

    /**
     * The analysis does not know the class, nor an array of it: the unknown
     * class arrives, as for a class that the code looks up by such a name.
     */
    @Test
    void aTypeWithoutClassFileIsTheUnknownClass() {
        solve("OfGone", true);
        assertEquals(Set.of("returnType java.lang.Class", "parameterType java.lang.Class",
                "parameterType class MemberFields$Second[]", "fieldType java.lang.Class"), arrivals("OfGone"));
    }

    @ParameterizedTest
    @ValueSource(booleans = {true, false})
    void aRecordComponentWithoutClassFileIsTheUnknownClass(boolean option) {
        solve("OfGoneComponent", option);
        assertEquals(Set.of("type java.lang.Class"), arrivals("OfGoneComponent"));
    }

    /**
     * Two options hold returns here, each those of its own getters.
     */
    @Test
    void besideTheHoldOfTheMemberLookups() throws Exception {
        solve("Apart", true, "reflection-getters-model-return:true;");
        assertEquals(run("Apart"), arrivals("Apart"));
    }

    /**
     * The bodies of the getters hold the values of all receivers.
     */
    @Test
    void eachCallGetsItsOwnWithoutInlinedGetters() throws Exception {
        solve("Apart", true, "getter-inlining:false;");
        assertEquals(run("Apart"), arrivals("Apart"));
    }

    @Test
    void withoutTheOptionOnlyTheDeclaringClassArrives() {
        solve("OfMethod", false);
        assertEquals(Set.of("declaringClass class MemberFields$Sample"), arrivals("OfMethod"));
    }

    @Test
    void refusedWithLazyMembers() {
        ConfigException e = assertThrows(ConfigException.class, () -> solve("OfMethod", true, "reflection-members-lazy:0;"));
        assertTrue(e.getMessage().contains("no reflection-members-lazy"), e.getMessage());
    }

    private static void solve(String program, boolean option, String... more) {
        Main.main(new String[] {"-cp", classes.toString(), "-m", MAIN + "$" + program, "-a",
                PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:false;"
                        + "distinguish-string-constants:all;reflection-inference:string-constant;"
                        + "reflection-members:true;reflection-members-unify:true;"
                        + (List.of(more).contains("getter-inlining:false;") ? "" : "getter-inlining:all-lambda;")
                        + "copies-per-call-site:true;pfg-transfer-union:true;"
                        + "reflection-member-fields:" + option + ";"
                        + "plugins:[" + MemberBodiesPlugin.class.getName() + "];" + String.join("", more)});
    }

    private static Set<String> run(String program) throws Exception {
        try (URLClassLoader loader = new URLClassLoader(new URL[] {classes.toUri().toURL()},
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

    private static Set<String> arrivals(String program) {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JClass main = Objects.requireNonNull(
                World.get().getClassHierarchy().getClass(MAIN + "$" + program));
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

    private static String nameOf(Obj obj) {
        Object allocation = obj.getAllocation();
        return allocation instanceof ClassLiteral literal ? "class " + literal.getTypeValue()
                : allocation instanceof StringLiteral literal ? "text " + literal.getString()
                : allocation instanceof ClassMember member ? "member " + member.getName()
                : obj.getType().getName();
    }
}
