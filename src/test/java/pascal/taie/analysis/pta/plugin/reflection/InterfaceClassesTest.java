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
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.lang.reflect.Method;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Path;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The public methods of the class of an object that is known only by an
 * interface, on fixture {@code InterfaceClasses}: each program runs on the
 * JVM of the test as well.
 */
class InterfaceClassesTest {

    private static final String MAIN = "InterfaceClasses";

    @TempDir
    private static Path classes;

    @BeforeAll
    static void compile() {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-d", classes.toString(),
                "src/test/resources/pta/reflection/" + MAIN + ".java"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"OfLambda", "OfReference", "OfAnnotation", "OfConstant", "Joined"})
    void everyMethodTheJvmGivesArrives(String program) throws Exception {
        solve(program);
        Set<String> run = run(program);
        Set<String> arrivals = arrivals(program);
        assertTrue(arrivals.containsAll(run), () -> "JVM " + run + ", analysis " + arrivals);
    }

    @Test
    void theConstantOfAnInterfaceHasNoMethodOfObject() throws Exception {
        solve("OfConstant");
        assertEquals(run("OfConstant"), arrivals("OfConstant"));
    }

    @Test
    void theMethodOfObjectIsCalled() {
        solve("OfReference");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JMethod hashCode = World.get().getClassHierarchy().getMethod("<java.lang.Object: int hashCode()>");
        JMethod main = Objects.requireNonNull(World.get().getClassHierarchy()
                .getClass(MAIN + "$OfReference")).getDeclaredMethod("main");
        assertTrue(pta.getCallGraph().getCalleesOfM(main).contains(hashCode));
    }

    private static void solve(String program) {
        Main.main(new String[] {"-cp", classes.toString(), "-m", MAIN + "$" + program, "-a",
                PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:true;"
                        + "distinguish-string-constants:all;reflection-inference:string-constant;"
                        + "reflection-members:true"});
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
                        arrivals.add(method.getName() + " " + nameOf(o.getAllocation())));
            }
        }
        return arrivals;
    }

    private static String nameOf(Object method) {
        JMethod m = (JMethod) method;
        return (m.getDeclaringClass().getName().equals(ClassNames.OBJECT) ? "Object#" : "") + m.getName();
    }
}
