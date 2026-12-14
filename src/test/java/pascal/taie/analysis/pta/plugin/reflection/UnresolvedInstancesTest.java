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

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-unresolved-cast-instances}
 * ({@link UnresolvedInstances}); fixture {@code reflsound/CastInstances}, with
 * {@code reflection-encapsulated-methods} {@code reflsound/CastHeld} and
 * {@code reflsound/CastOpened}.
 */
class UnresolvedInstancesTest {

    private static final String MAIN = "CastInstances";

    private static final String FIRST = init("First", "");

    private static final String SECOND = init("Second", "");

    private static final String NAMED = init("Named", "java.lang.String");

    private static final String COLLECTIONS_INIT = "<java.util.Collections: void <init>()>";

    private static final String ENCAPSULATED = "cs:ci;reflection-encapsulated-methods:jdk-rules";

    private static final Set<String> WIDE = Set.of(init("Wide1", ""), init("Wide2", ""), init("Wide3", ""));

    private static final Map<String, Set<String>> OFF = Map.of("knownName", Set.of(FIRST),
            "twoLookups", Set.of(FIRST), "either", Set.of(FIRST));

    private static final Map<String, Set<String>> LIMIT_2 = Map.of(
            "knownName", Set.of(FIRST),
            "twoLookups", Set.of(FIRST),
            "either", Set.of(FIRST, SECOND),
            "twoCalls", Set.of(FIRST, SECOND),
            "viaConstructor", Set.of(FIRST, SECOND),
            "withLocals", Set.of(FIRST, SECOND),
            "viaClass", Set.of(FIRST, SECOND),
            "openArguments", Set.of(FIRST, SECOND),
            "publicConstructor", Set.of(SECOND),
            "withArgument", Set.of(NAMED));

    @Test
    void offConstructsOnlyTheKnownClass() {
        PointerAnalysisResult pta = run(0);
        assertEquals(OFF, constructed(pta));
        assertFalse(reaches(pta, "secondInitialized"));
    }

    @Test
    void onConstructsTheSubtypesOfTheCastType() {
        PointerAnalysisResult pta = run(2);
        assertEquals(LIMIT_2, constructed(pta));
        assertTrue(reaches(pta, "secondInitialized"));
    }

    @Test
    void aCallOfTheLogIsTheLogs() {
        PointerAnalysisResult pta = run(2, "string-constant",
                "cs:ci;reflection-log:src/test/resources/pta/reflsound/CastInstances.log");
        assertEquals(Set.of(FIRST), constructed(pta).get("returned"));
        assertEquals(Set.of(FIRST), constructed(pta).get("viaConstructor"));
        assertFalse(reported(pta).contains("returned newInstance"));
    }

    @Test
    void contextsChangeNoTarget() {
        PointerAnalysisResult pta = run(2, "string-constant", "cs:1-call");
        assertEquals(LIMIT_2, constructed(pta));
        // main calls viaConstructor twice: the objects reach both contexts
        assertEquals(runs(run(2)), runs(pta));
    }

    @Test
    void theObjectsGoThroughTheCast() {
        Map<String, Set<String>> runs = runs(run(2));
        assertEquals(Set.of(MAIN + "$First", MAIN + "$Second", MAIN + "$Named"), runs.keySet());
        assertEquals(8, runs.get(MAIN + "$Second").size() + runs.get(MAIN + "$Named").size(), runs::toString);
    }

    @Test
    void aSiteOverTheLimitConstructsNothing() {
        Map<String, Set<String>> limit3 = Maps.newMap();
        limit3.putAll(LIMIT_2);
        limit3.put("wide", WIDE);
        assertEquals(limit3, constructed(run(3)));
        assertEquals(Map.of("knownName", Set.of(FIRST), "twoLookups", Set.of(FIRST), "either", Set.of(FIRST),
                "publicConstructor", Set.of(SECOND), "withArgument", Set.of(NAMED)), constructed(run(1)));
    }

    @Test
    void everyCallOnTheUnknownClassStaysReported() {
        PointerAnalysisResult offResult = run(0);
        Set<String> off = reported(offResult);
        Set<String> allOff = allReported(offResult);
        PointerAnalysisResult onResult = run(2);
        Set<String> on = reported(onResult);
        assertTrue(allReported(onResult).containsAll(allOff));
        assertTrue(on.containsAll(off), on::toString);
        Set<String> added = Sets.newOrderedSet();
        added.addAll(on);
        added.removeAll(off);
        assertEquals(Set.of("returned newInstance", "twoTypes newInstance", "tested newInstance",
                "wide newInstance", "discarded newInstance", "twoCalls newInstance", "arrayCast newInstance"), added);
        assertTrue(off.containsAll(Set.of("unknown forName", "viaConstructor getDeclaredConstructor",
                "viaClass newInstance", "wide getDeclaredConstructor")), off::toString);
    }

    @Test
    void onOnlyAddsEdges() {
        Set<String> off = edges(run(0));
        Set<String> on = edges(run(2));
        assertTrue(on.containsAll(off));
    }

    /**
     * The private constructor of Collections, opened in another method: the
     * call does not run it, so the call itself is reported.
     */
    @Test
    void aCallWhoseConstructorWaitsForItsOpeningIsReported() {
        PointerAnalysisResult unchecked = run("CastHeld", 2, "string-constant", "cs:ci");
        assertEquals(Set.of("openedElsewhere"), callersOfCollectionsInit(unchecked));
        assertEquals(Set.of("unknown forName", "openedElsewhere getDeclaredConstructor"),
                reportedIn(unchecked, "CastHeld", "sun.emrfix.CastOpener"));
        PointerAnalysisResult checked = run("CastHeld", 2, "string-constant", ENCAPSULATED);
        assertEquals(Set.of(), callersOfCollectionsInit(checked));
        assertEquals(Set.of("unknown forName", "openedElsewhere getDeclaredConstructor",
                "openedElsewhere newInstance"), reportedIn(checked, "CastHeld", "sun.emrfix.CastOpener"));
    }

    /**
     * The setAccessible call in a method of the JDK opens the constructor for
     * the call there and for the one that waits.
     */
    @Test
    void anOpeningInTheMethodOfTheCallRunsEveryWaitingCall() {
        PointerAnalysisResult pta = run("CastOpened", 2, "string-constant", ENCAPSULATED);
        assertEquals(Set.of("openedElsewhere", "openedByTheJdk"), callersOfCollectionsInit(pta));
        assertEquals(Set.of("unknown forName", "openedElsewhere getDeclaredConstructor",
                        "openedByTheJdk getDeclaredConstructor"),
                reportedIn(pta, "CastHeld", "sun.emrfix.CastOpener"));
    }

    @Test
    void theOptionNeedsStringConstantInferenceAndNoNegativeLimit() {
        assertThrows(ConfigException.class, () -> run(2, "solar"));
        assertThrows(ConfigException.class, () -> run(-1));
    }

    /**
     * A whole analysis in Android mode needs an Android program.
     */
    @Test
    void androidModeIsRefused() {
        assertEquals(0, ReflectionAnalysis.castInstances(0, "string-constant", true));
        assertEquals(2, ReflectionAnalysis.castInstances(2, "string-constant", false));
        ConfigException thrown = assertThrows(ConfigException.class,
                () -> ReflectionAnalysis.castInstances(2, "string-constant", true));
        assertTrue(thrown.getMessage().contains("Android mode"), thrown::getMessage);
    }

    private static String init(String nested, String params) {
        return "<" + MAIN + "$" + nested + ": void <init>(" + params + ")>";
    }

    private static PointerAnalysisResult run(int limit) {
        return run(limit, "string-constant");
    }

    private static PointerAnalysisResult run(int limit, String inference) {
        return run(limit, inference, "cs:ci");
    }

    private static PointerAnalysisResult run(int limit, String inference, String contexts) {
        return run(MAIN, limit, inference, contexts);
    }

    private static PointerAnalysisResult run(String main, int limit, String inference, String contexts) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false", contexts,
                "distinguish-string-constants:all",
                "reflection-inference:" + inference,
                "reflection-members:true",
                "reflection-exact-params:" + "string-constant".equals(inference),
                UnresolvedInstances.OPTION + ":" + limit);
        Main.main(new String[]{"-cp", "src/test/resources/pta/reflsound", "-m", main,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return the constructors of the fixture that the {@code newInstance}
     * calls of each fixture method run
     */
    private static Map<String, Set<String>> constructed(PointerAnalysisResult pta) {
        Map<String, Set<String>> result = Maps.newMap();
        pta.getCallGraph().edges()
                .filter(e -> isFixture(e.getCallSite().getContainer())
                        && e.getCallSite().getMethodRef().getName().equals("newInstance")
                        && e.getCallee().isConstructor() && isFixture(e.getCallee()))
                .forEach(e -> result.computeIfAbsent(e.getCallSite().getContainer().getName(),
                        k -> Sets.newSet()).add(e.getCallee().getSignature()));
        return result;
    }

    private static boolean isFixture(JMethod method) {
        return method.getDeclaringClass().getName().startsWith(MAIN);
    }

    private static boolean reaches(PointerAnalysisResult pta, String name) {
        return pta.getCallGraph().reachableMethods()
                .anyMatch(m -> isFixture(m) && m.getName().equals(name));
    }

    /**
     * @return the methods whose {@code newInstance} calls run the constructor
     * of Collections
     */
    private static Set<String> callersOfCollectionsInit(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .filter(e -> e.getCallee().getSignature().equals(COLLECTIONS_INIT))
                .map(e -> e.getCallSite().getContainer().getName())
                .collect(Collectors.toSet());
    }

    private static Set<String> reported(PointerAnalysisResult pta) {
        return reported(pta, UnresolvedInstancesTest::isFixture);
    }

    private static Set<String> reportedIn(PointerAnalysisResult pta, String... classes) {
        return reported(pta, method -> List.of(classes).contains(method.getDeclaringClass().getName()));
    }

    private static Set<String> reported(PointerAnalysisResult pta, Predicate<JMethod> containers) {
        Set<Invoke> calls = pta.getResult(UnresolvedReflection.KEY);
        return calls.stream()
                .filter(call -> containers.test(call.getContainer()))
                .map(call -> call.getContainer().getName() + " " + call.getMethodRef().getName())
                .collect(Collectors.toSet());
    }

    /**
     * @return the reported calls of every method, those of the JDK included
     */
    private static Set<String> allReported(PointerAnalysisResult pta) {
        Set<Invoke> calls = pta.getResult(UnresolvedReflection.KEY);
        return calls.stream()
                .map(call -> call.getContainer() + " " + call.getIndex())
                .collect(Collectors.toSet());
    }

    /**
     * @return the calls of {@code run} in {@code main}, per class whose
     * {@code run} they call
     */
    private static Map<String, Set<String>> runs(PointerAnalysisResult pta) {
        Map<String, Set<String>> runs = Maps.newMap();
        pta.getCallGraph().edges()
                .filter(e -> e.getCallee().getName().equals("run"))
                .filter(e -> e.getCallSite().getContainer().getName().equals("main"))
                .forEach(e -> runs.computeIfAbsent(e.getCallee().getDeclaringClass().getName(),
                        k -> Sets.newSet()).add(e.getCallSite().toString()));
        return runs;
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(e -> e.getCallSite().getContainer() + " " + e.getCallSite().getIndex()
                        + " -> " + e.getCallee())
                .collect(Collectors.toSet());
    }
}
