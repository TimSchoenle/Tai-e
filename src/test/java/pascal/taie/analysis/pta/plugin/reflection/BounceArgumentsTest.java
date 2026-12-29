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
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.Map;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-bounce-arguments} on fixture
 * {@code BounceArguments}: the targets that the trampoline of
 * {@code MethodUtil.invoke} calls for each call site, against those the JVM
 * runs there.
 */
class BounceArgumentsTest {

    private static final String MAIN = "BounceArguments";

    private static final Set<String> ALL = Set.of("none", "self", "any", "text", "number", "two");

    /** The sites whose array the code of the call does not tell. */
    private static final Set<String> UNKNOWN_SITES = Set.of(
            "siteParameter", "siteList", "siteField", "siteEither", "siteReflective");

    /**
     * Analyses, of the JDK, only the bodies of package
     * {@code sun.reflect.misc} and of {@code AccessController}.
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
                    .filter(c -> !c.getName().startsWith(MAIN) && !c.getName().startsWith("sun.reflect.misc.")
                            && !c.getName().equals("java.security.AccessController"))
                    .forEach(c -> c.getDeclaredMethods().forEach(solver::addIgnoredMethod));
        }
    }

    @TempDir
    private static Path classes;

    private static Map<String, Set<String>> jvm;

    @BeforeAll
    static void compileAndRun() throws IOException, InterruptedException {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "--add-exports", "java.base/sun.reflect.misc=ALL-UNNAMED", "-d", classes.toString(),
                "src/test/resources/pta/methodutil/BounceArguments.java"));
        Process process = new ProcessBuilder(
                Path.of(System.getProperty("java.home"), "bin", "java").toString(),
                "--add-exports", "java.base/sun.reflect.misc=ALL-UNNAMED", "-cp", classes.toString(), MAIN)
                .redirectErrorStream(true).start();
        String output = new String(process.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
        assertEquals(0, process.waitFor(), output);
        jvm = Maps.newOrderedMap();
        output.lines().map(line -> line.split(" ")).forEach(row -> {
            assertEquals(2, row.length, output);
            jvm.computeIfAbsent(row[0], k -> Sets.newOrderedSet()).add(row[1]);
        });
    }

    @Test
    void withoutTheOptionEveryMethodRunsAtEverySite() {
        Map<String, Set<String>> off = solve("ci", true, false);
        assertEquals(jvm.keySet(), off.keySet());
        off.forEach((site, targets) -> assertEquals(ALL, targets, site));
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-obj", "1-call"})
    void withTheOptionTheArrayOfTheCallDecides(String cs) {
        Map<String, Set<String>> on = solve(cs, true, true);
        assertEquals(jvm.keySet(), on.keySet());
        jvm.forEach((site, targets) -> assertTrue(on.get(site).containsAll(targets),
                () -> site + " runs " + targets + ", analysed " + on.get(site)));
        for (String site : jvm.keySet()) {
            // exact where the code tells the array, everything elsewhere
            assertEquals(UNKNOWN_SITES.contains(site) ? ALL : jvm.get(site), on.get(site), site);
        }
    }

    @Test
    void theJvmRunsWhatTheTestSays() {
        assertEquals(Set.of("none", "self"), jvm.get("siteNull"));
        assertEquals(Set.of("none", "self"), jvm.get("siteCastNull"));
        assertEquals(Set.of("none", "self"), jvm.get("siteEmpty"));
        assertEquals(Set.of("any", "text"), jvm.get("siteText"));
        assertEquals(Set.of("any", "text"), jvm.get("siteNullElement"));
        assertEquals(Set.of("two"), jvm.get("siteTwo"));
        assertEquals(Set.of("none", "self", "any", "number", "two"), jvm.get("siteList"));
    }

    @Test
    void theOptionNeedsTheCallSiteContexts() {
        assertThrows(ConfigException.class, () -> solve("ci", false, true));
    }

    /**
     * @return the targets of the trampoline's call by the method that
     * called {@code MethodUtil.invoke}
     */
    private static Map<String, Set<String>> solve(String cs, boolean contexts, boolean option) {
        Main.main("-cp", classes.toString(), "-m", MAIN, "-a", "pta=cs:" + cs
                + ";implicit-entries:false;only-app:false;distinguish-string-constants:all;"
                + "reflection-inference:string-constant"
                + ";method-util-site-contexts:" + contexts
                + ";reflection-bounce-arguments:" + option
                + ";plugins:[" + FewBodiesPlugin.class.getName() + "];");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> targets = Maps.newOrderedMap();
        pta.getCSCallGraph().edges()
                .filter(e -> e.getCallSite().getCallSite().getContainer().getDeclaringClass()
                        .getName().equals("sun.reflect.misc.Trampoline"))
                .filter(e -> e.getCallee().getMethod().getDeclaringClass().getName().equals(MAIN))
                .forEach(e -> targets.computeIfAbsent(siteOf(e.getCallSite().getContext()),
                        k -> Sets.newOrderedSet()).add(e.getCallee().getMethod().getName()));
        return targets;
    }

    private static String siteOf(Context context) {
        // entered by reflection, the trampoline has no context or, with
        // call-site contexts, that of the call in MethodUtil
        return context.getLength() == 1 && context.getElementAt(0) instanceof Invoke call
                && call.getContainer().getDeclaringClass().getName().equals(MAIN)
                ? call.getContainer().getName() : "siteReflective";
    }
}
