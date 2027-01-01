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

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.MergedArrayObjs;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.config.ConfigException;
import pascal.taie.analysis.pta.plugin.NullHandler;
import pascal.taie.language.classes.JMethod;

import java.time.Duration;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTimeoutPreemptively;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code array-returns-by-argument}: a call gets back arrays of the
 * types of its argument, a copy into a constant type is an array of that
 * type, and a body that may return something else is left alone. Fixture
 * {@code pta/arrayreturns/ArrayReturns}.
 */
class ArrayReturnTypesTest {

    private static final String MAIN = "ArrayReturns";

    private static final String OPEN = "OpenArguments";

    private static final String CIRCLED = "CircledClasses";

    private static final String OPTIONS = "cs:ci;implicit-entries:false;only-app:false;"
            + "copies-per-call-site:true;reflection-inference:string-constant;";

    private static final String TRIAL_OPTIONS = "cast-operand-filter:true;"
            + "array-store-incremental-filter:true;array-index-edge-fingerprints:true;"
            + "share-points-to-sets:true;pfg-transfer-union:true;pfg-cycle-collapse:true;"
            + "call-hubs:true;identity-call-passthrough:lambda;"
            + "reflective-array-merge:2048;reflective-array-merge-alone:true;worklist-order:";

    /** What a run of the fixture may give, by sink. */
    private static final Map<String, Set<String>> EXACT = new TreeMap<>(Map.ofEntries(
            Map.entry("useGrownA", Set.of("A[]")),
            Map.entry("useGrownB", Set.of("B[]")),
            Map.entry("useSameA", Set.of("A[]")),
            Map.entry("useSameB", Set.of("B[]")),
            Map.entry("useTwiceA", Set.of("A[]")),
            Map.entry("useTwiceB", Set.of("B[]")),
            Map.entry("useLate", Set.of("A[]", "C[]")),
            Map.entry("useLateFresh", Set.of("A[]", "C[]")),
            Map.entry("useOrNull", Set.of("A[]")),
            Map.entry("useNullOnly", Set.of()),
            Map.entry("useUnknown", Set.of("A[]")),
            Map.entry("useRound", Set.of("B[]")),
            Map.entry("useSetNull", Set.of("A[]")),
            Map.entry("useSetNullOnly", Set.of()),
            Map.entry("useOtherSetNull", Set.of("B[]")),
            Map.entry("useClonedA", Set.of("A[]")),
            Map.entry("useClonedB", Set.of("B[]")),
            Map.entry("useWide", Set.of("A[]", "B[]")),
            Map.entry("useMade", Set.of("A[]", "B[]")),
            Map.entry("useEither", Set.of("A[]", "B[]")),
            Map.entry("useKept", Set.of("A[]", "B[]")),
            Map.entry("useFresh", Set.of("A[]", "java.lang.Object[]")),
            Map.entry("useAsObjects", Set.of("java.lang.Object[]")),
            Map.entry("useAsA", Set.of("A[]")),
            Map.entry("useElementAsA", Set.of("A")),
            Map.entry("useAsB", Set.of("B[]"))));

    @Test
    void offACallGetsTheArraysOfEveryCall() {
        Map<String, Set<String>> off = sinks(OPTIONS);
        assertTrue(off.get("useGrownA").contains("B[]"), off::toString);
        assertTrue(off.get("useSameA").contains("B[]"), off::toString);
        assertTrue(off.get("useAsObjects").contains("A[]"), off::toString);
        EXACT.forEach((sink, types) -> assertTrue(off.get(sink).containsAll(types),
                () -> sink + " in " + off));
    }

    @Test
    void onACallGetsTheTypesOfItsArgument() {
        assertExact(sinks(OPTIONS + "array-returns-by-argument:true;"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"fifo", "topo", "lrf"})
    void onUnderTheTrialOptionsAndEveryOrder(String order) {
        assertExact(sinks(OPTIONS + TRIAL_OPTIONS + order + ";array-returns-by-argument:true;"));
    }

    /**
     * A merged array as argument stands for arrays of many types: each
     * returned array passes, the merged one too.
     */
    @Test
    void aMergedArgumentLetsEveryReturnedArrayPass() {
        Map<String, Set<String>> on = sinks(OPTIONS + "array-returns-by-argument:true;"
                + "reflective-array-merge:0;reflective-array-merge-alone:true;");
        assertTrue(on.get("useWide").containsAll(Set.of("merged", "A[]", "B[]", "C[]")), on::toString);
        // no merged array stands for an Object[]
        assertEquals(Set.of("java.lang.Object[]"), on.get("useAsObjects"), on::toString);
        assertEquals(Set.of("A[]"), on.get("useAsA"), on::toString);
    }

    /**
     * With null as an object ({@link NullHandler}): it comes back whatever the
     * argument holds, and as an argument it lets no array pass.
     */
    @Test
    void aReturnedNullPassesAlways() {
        Map<String, Set<String>> on = sinks(OPTIONS + "array-returns-by-argument:true;"
                + "plugins:[" + NullHandler.class.getName() + "];");
        assertEquals(Set.of("A[]", "null-type"), on.get("useSetNull"), on::toString);
        assertEquals(Set.of("B[]", "null-type"), on.get("useOtherSetNull"), on::toString);
        assertEquals(Set.of("null-type"), on.get("useSetNullOnly"), on::toString);
    }

    /**
     * An argument that holds an A[] and may get an array the analysis does not
     * know lets the B[] of another call pass, and its decision says so; one
     * that is known in full does not.
     */
    @Test
    void anArgumentThatIsNotKnownInFullLetsEveryReturnedArrayPass() {
        assertOpenArguments(OPTIONS);
    }

    @ParameterizedTest
    @ValueSource(strings = {"fifo", "topo", "lrf"})
    void soItDoesUnderTheTrialOptionsAndEveryOrder(String order) {
        assertOpenArguments(OPTIONS + TRIAL_OPTIONS + order + ";");
    }

    @Test
    void aClassOutOfALoopEndsTheWalk() {
        assertTimeoutPreemptively(Duration.ofMinutes(1),
                () -> assertOpenArguments(CIRCLED, OPTIONS, 4));
    }

    private static void assertOpenArguments(String options) {
        // one for each sink useOpen..., for the parameter at the body that hands it on and at its call
        assertOpenArguments(OPEN, options, 9);
    }

    private static void assertOpenArguments(String main, String options, long open) {
        Map<String, Set<String>> on = sinks(main, options + "array-returns-by-argument:true;");
        on.forEach((sink, types) -> {
            if (sink.startsWith("useOpen")) {
                assertTrue(types.containsAll(Set.of("A[]", "B[]")), () -> sink + " in " + on);
            } else if (sink.startsWith("useKnown")) {
                assertEquals(Set.of("A[]"), types, () -> sink + " in " + on);
            }
        });
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<Decisions.Decision> told = pta.getResult(Decisions.KEY);
        long any = told.stream()
                .filter(one -> one.place() != null
                        && one.place().getContainer().getDeclaringClass().getName().equals(main)
                        && one.answer().startsWith("any by argument 0 of <" + main + ": "))
                .count();
        assertEquals(open, any);
    }

    @Test
    void mergedArraysThatMayStandForObjectArraysAreRefused() {
        assertThrows(ConfigException.class, () -> sinks(OPTIONS
                + "array-returns-by-argument:true;reflective-array-merge:2048;"));
    }

    private static void assertExact(Map<String, Set<String>> on) {
        EXACT.forEach((sink, types) -> assertEquals(types, on.get(sink), () -> sink + " in " + on));
        // the element of a grown A[]: only what an A[] holds
        assertEquals(Set.of("A"), on.get("useElementA"), on::toString);
        // the class is no constant: the body answers, as before
        assertTrue(on.get("useAsked").containsAll(Set.of("A[]", "B[]")), on::toString);
    }

    /**
     * @return by sink method of the fixture, the classes of the objects its
     * parameter points to, without the name of the fixture
     */
    private static Map<String, Set<String>> sinks(String options) {
        return sinks(MAIN, options);
    }

    private static Map<String, Set<String>> sinks(String main, String options) {
        Main.main("-cp", "src/test/resources/pta/arrayreturns", "-m", main,
                "-a", PointerAnalysis.ID + "=" + options);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> sinks = new TreeMap<>();
        for (JMethod m : Objects.requireNonNull(World.get().getClassHierarchy().getClass(main))
                .getDeclaredMethods()) {
            if (m.getName().startsWith("use")) {
                sinks.put(m.getName(), pta.getPointsToSet(m.getIR().getParam(0)).stream()
                        .map(o -> MergedArrayObjs.isMerged(o) ? "merged"
                                : o.getType().getName().replace(main + "$", ""))
                        .collect(Collectors.toCollection(TreeSet::new)));
            }
        }
        return sinks;
    }
}
