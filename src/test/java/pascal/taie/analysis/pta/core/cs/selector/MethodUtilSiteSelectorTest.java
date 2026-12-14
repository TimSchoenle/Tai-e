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

package pascal.taie.analysis.pta.core.cs.selector;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import javax.tools.ToolProvider;
import java.nio.file.Path;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code method-util-site-contexts} on fixture
 * {@code MethodUtilSites}, compiled with package {@code sun.reflect.misc}
 * exported: without the option the methods of two direct calls of
 * {@code MethodUtil.invoke} get each other's arguments and results; with it
 * each gets those of its own call, the reflective call keeps its argument,
 * the targets keep their contexts and no context-insensitive fact is new.
 */
class MethodUtilSiteSelectorTest {

    private static final String MAIN = "MethodUtilSites";

    private static final String UTIL = "sun.reflect.misc.MethodUtil";

    private static final String TRAMPOLINE = "sun.reflect.misc.Trampoline";

    /**
     * Analyses, of the JDK, only the bodies of package
     * {@code sun.reflect.misc} and of {@code AccessController}, which makes
     * the trampoline.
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

    /**
     * @param args     the classes of the fixture in parameter 0 of each of
     *                 its methods
     * @param contexts the contexts of each method of the fixture, MethodUtil
     *                 and the trampoline
     */
    private record Facts(Map<String, Set<String>> args, Map<String, Set<String>> contexts,
                         Set<String> methods, Set<String> edges) {
    }

    @BeforeAll
    static void compile() {
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "--add-exports", "java.base/sun.reflect.misc=ALL-UNNAMED", "-d", classes.toString(),
                "src/test/resources/pta/methodutil/MethodUtilSites.java"));
    }

    @Test
    void withoutTheOptionTheCallsShareTheirArguments() {
        Facts off = solve("ci", false, false);
        assertTrue(off.args().get("first").containsAll(Set.of("FirstArg", "SecondArg")), off.args()::toString);
        assertTrue(off.args().get("sinkFirst").containsAll(Set.of("FirstArg", "SecondArg")), off.args()::toString);
    }

    @ParameterizedTest
    @CsvSource({"ci,false", "ci,true", "1-obj,false", "1-call,true"})
    void withTheOptionEachMethodGetsTheArgumentsOfItsCall(String cs, boolean positional) {
        Facts on = solve(cs, true, positional);
        assertEquals(Set.of("FirstArg"), on.args().get("first"), "first");
        assertEquals(Set.of("FirstArg"), on.args().get("sinkFirst"), "result of the first call");
        assertEquals(Set.of("SecondArg"), on.args().get("second"), "second");
        assertEquals(Set.of("SecondArg"), on.args().get("sinkSecond"), "result of the second call");
        assertEquals(Set.of("ThirdArg"), on.args().get("third"), "third");
        assertTrue(on.args().get("reflective").contains("ReflArg"), "reflective " + on.args());
    }

    /**
     * Object sensitivity hands the caller's context to a static method; the
     * trampoline's is its own, not one for its targets.
     */
    @Test
    void theTargetsOfTheTrampolineKeepTheirContexts() {
        Facts off = solve("1-obj", false, false);
        Facts on = solve("1-obj", true, false);
        for (String method : Set.of("first", "second", "third", "reflective")) {
            assertEquals(off.contexts().get(method), on.contexts().get(method), method);
        }
        assertEquals(on.contexts().get(UTIL), on.contexts().get(TRAMPOLINE), "entered by MethodUtil");
        assertTrue(on.contexts().get(UTIL).size() == 4 && on.contexts().get(UTIL).contains("[]"),
                "three direct calls and the reflective one: "
                        + on.contexts().get(UTIL));
    }

    @Test
    void theOptionOnlyRemovesContextInsensitiveFacts() {
        Facts off = solve("ci", false, false);
        Facts on = solve("ci", true, false);
        assertSubset("methods", off.methods(), on.methods());
        assertSubset("edges", off.edges(), on.edges());
        on.args().forEach((method, args) -> assertSubset(method, off.args().get(method), args));
        assertEquals(off.args().keySet(), on.args().keySet(), "reached methods of the fixture");
    }

    private static void assertSubset(String what, Set<String> off, Set<String> on) {
        Set<String> gained = Sets.newOrderedSet();
        gained.addAll(on);
        gained.removeAll(off);
        assertEquals(Set.of(), gained, "gained " + what);
    }

    private static Facts solve(String cs, boolean option, boolean positional) {
        Main.main("-cp", classes.toString(), "-m", MAIN, "-a", "pta=cs:" + cs
                + ";implicit-entries:false;only-app:false;distinguish-string-constants:all;"
                + "reflection-inference:string-constant;reflection-args-positional:" + positional
                + ";method-util-site-contexts:" + option
                + ";plugins:[" + FewBodiesPlugin.class.getName() + "];");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> args = Maps.newOrderedMap();
        for (CSVar v : pta.getCSVars()) {
            JMethod method = v.getVar().getMethod();
            if (!method.getDeclaringClass().getName().startsWith(MAIN) || method.getParamCount() != 1
                    || v.getVar() != method.getIR().getParam(0)) {
                continue;
            }
            Set<String> types = args.computeIfAbsent(method.getName(), k -> Sets.newOrderedSet());
            PointsToSet pts = v.getPointsToSet();
            if (pts != null) {
                pts.objects().map(o -> o.getObject().getType().getName())
                        .filter(type -> type.startsWith(MAIN + "$"))
                        .forEach(type -> types.add(type.substring(MAIN.length() + 1)));
            }
        }
        Map<String, Set<String>> contexts = Maps.newOrderedMap();
        pta.getCSCallGraph().reachableMethods().forEach(m -> {
            String name = m.getMethod().getDeclaringClass().getName();
            if (name.startsWith(MAIN)
                    || m.getMethod().getName().equals("invoke") && (name.equals(UTIL) || name.equals(TRAMPOLINE))) {
                contexts.computeIfAbsent(name.startsWith(MAIN) ? m.getMethod().getName() : name,
                        k -> Sets.newOrderedSet()).add(m.getContext().toString());
            }
        });
        Set<String> methods = pta.getCallGraph().reachableMethods()
                .map(JMethod::getSignature)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        Set<String> edges = pta.getCallGraph().edges()
                .map(e -> e.getKind() + " " + e.getCallSite() + " -> " + e.getCallee())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        return new Facts(args, contexts, methods, edges);
    }
}
