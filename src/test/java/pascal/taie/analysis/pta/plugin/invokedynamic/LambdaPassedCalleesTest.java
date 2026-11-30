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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.TestCallSites;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.util.collection.HybridHashSet;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.lang.reflect.Field;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link LambdaAnalysis#addPassedCallee} against the map of hybrid sets it
 * replaces: the same answers, orders and draws of identity hash codes, with
 * a single callee held without a set.
 */
class LambdaPassedCalleesTest {

    @TempDir
    Path dir;

    @AfterEach
    void reset() {
        World.reset();
        Probe.solver = null;
    }

    /** A context with an identity hash code. */
    private static final class IdentityContext implements Context {
        @Override
        public int getLength() {
            return 0;
        }

        @Override
        public Object getElementAt(int i) {
            throw new IndexOutOfBoundsException(i);
        }
    }

    private interface Passed {
        boolean add(LambdaSource source, CSMethod callee);
    }

    private static Passed now(Map<LambdaSource, Object> map) {
        return (source, callee) -> LambdaAnalysis.addPassedCallee(map, source, callee);
    }

    private static Passed old(Map<LambdaSource, Set<CSMethod>> map) {
        return (source, callee) ->
                map.computeIfAbsent(source, s -> Sets.newHybridSet()).add(callee);
    }

    private static LambdaSource source() {
        return new LambdaSource(
                new InvokeDynamic(null, null, "m", null, List.of(), List.of()),
                new IdentityContext());
    }

    private static List<CSMethod> callees(int count) {
        Context context = new IdentityContext();
        List<CSMethod> callees = new ArrayList<>();
        for (int i = 0; i < count; ++i) {
            callees.add(TestCallSites.detachedMethod(context));
        }
        return callees;
    }

    @Test
    void theFirstCalleeIsItsOwnValue() {
        Map<LambdaSource, Object> map = new HashMap<>();
        Passed passed = now(map);
        LambdaSource source = source();
        List<CSMethod> callees = callees(2);
        assertTrue(passed.add(source, callees.get(0)));
        assertSame(callees.get(0), map.get(source));
        assertFalse(passed.add(source, callees.get(0)));
        assertSame(callees.get(0), map.get(source), "a repeated callee makes no set");
        assertTrue(passed.add(source, callees.get(1)));
        HybridHashSet<?> set = assertInstanceOf(HybridHashSet.class, map.get(source));
        assertEquals(callees, new ArrayList<>(set), "both, in order");
        assertFalse(passed.add(source, callees.get(0)));
        assertFalse(passed.add(source, callees.get(1)));
        assertSame(set, map.get(source), "one set");
        assertEquals(1, map.size());
    }

    @Test
    void answersAndOrdersAsTheMapOfSets() {
        Random random = new Random(31);
        List<LambdaSource> sources = new ArrayList<>();
        for (int i = 0; i < 300; ++i) {
            sources.add(source());
        }
        List<CSMethod> callees = callees(14);
        Map<LambdaSource, Set<CSMethod>> oldMap = new HashMap<>();
        Map<LambdaSource, Object> map = new HashMap<>();
        Passed old = old(oldMap);
        Passed now = now(map);
        for (int step = 0; step < 6000; ++step) {
            int s = random.nextInt(sources.size());
            // sources of one callee up to sources of all
            CSMethod callee = callees.get(random.nextInt(1 + s % callees.size()));
            assertEquals(old.add(sources.get(s), callee), now.add(sources.get(s), callee),
                    "step " + step);
        }
        assertEquals(new ArrayList<>(oldMap.keySet()), new ArrayList<>(map.keySet()),
                "order of the map");
        int singles = 0;
        int large = 0;
        for (Map.Entry<LambdaSource, Set<CSMethod>> e : oldMap.entrySet()) {
            List<CSMethod> expected = new ArrayList<>(e.getValue());
            Object value = map.get(e.getKey());
            if (expected.size() == 1) {
                ++singles;
                assertSame(expected.get(0), value);
            } else {
                large += expected.size() > 8 ? 1 : 0;
                assertEquals(expected, new ArrayList<>((Set<?>) value), "order of the set");
            }
        }
        assertTrue(singles > 0, "sources of one callee");
        assertTrue(large > 0, "sources of nine callees");
    }

    /**
     * The positions of all draws of nine callees: the source's parts at the
     * first; none at the callees two to eight; the nine callees at the ninth.
     */
    @Test
    void drawsWhereTheMapOfSetsDraws() {
        // the first calls load classes, which draws codes
        draws(old(new HashMap<>()), 9);
        draws(now(new HashMap<>()), 9);
        List<Long> reference = draws(old(new HashMap<>()), 9);
        List<Long> consecutive = new ArrayList<>();
        // two of the source, a mark after each of eight callees, nine of the
        // callees, and the mark after the ninth
        for (long i = 0; i < 2 + 8 + 9 + 1; ++i) {
            consecutive.add(IdentityHashSequence.PREFIX + i);
        }
        assertEquals(consecutive, reference, "draws of the map of sets");
        assertEquals(reference, draws(now(new HashMap<>()), 9));
    }

    /**
     * At eight callees, the add of a present one already makes the hashed
     * form, which draws the codes of the eight.
     */
    @Test
    void aRepeatedCalleeAtTheLimitDrawsAsTheMapOfSets() {
        draws(old(new HashMap<>()), 8);
        draws(now(new HashMap<>()), 8);
        List<Long> reference = draws(old(new HashMap<>()), 8);
        List<Long> consecutive = new ArrayList<>();
        for (long i = 0; i < 2 + 8 + 8 + 1; ++i) {
            consecutive.add(IdentityHashSequence.PREFIX + i);
        }
        assertEquals(consecutive, reference, "draws of the map of sets");
        assertEquals(reference, draws(now(new HashMap<>()), 8));
    }

    /**
     * Adds {@code count} callees to a new source, drawing a code (a mark)
     * after each, and then, for a count below nine, a ninth time the first
     * callee.
     *
     * @return the positions of the codes of the source's invokedynamic and
     * context, of the marks and of the callees, in the order expected
     */
    private static List<Long> draws(Passed passed, int count) {
        LambdaSource source = source();
        List<CSMethod> callees = callees(count);
        List<CSMethod> adds = new ArrayList<>(callees);
        if (count < 9) {
            adds.add(callees.get(0));
        }
        int[] marks = new int[adds.size()];
        // a source of the same maps first, for what its first use draws
        passed.add(source(), callees(1).get(0));
        List<Integer> codes = new ArrayList<>();
        for (int i = 0; i < IdentityHashSequence.PREFIX; ++i) {
            codes.add(System.identityHashCode(new Object()));
        }
        for (int i = 0; i < adds.size(); ++i) {
            passed.add(source, adds.get(i));
            marks[i] = System.identityHashCode(new Object());
        }
        assertFalse(IdentityHashes.isDrawn(source), "the source itself has no code");
        codes.add(System.identityHashCode(source.getIndy()));
        codes.add(System.identityHashCode(source.getContext()));
        for (int i = 0; i < adds.size() - 1; ++i) {
            codes.add(marks[i]);
        }
        for (CSMethod callee : callees) {
            codes.add(System.identityHashCode(callee));
        }
        codes.add(marks[adds.size() - 1]);
        return IdentityHashSequence.positions(codes);
    }

    /**
     * A context with a given hash code and identity equality.
     */
    private static final class FixedHashContext implements Context {

        private final int hash;

        private FixedHashContext(int hash) {
            this.hash = hash;
        }

        @Override
        public int getLength() {
            return 0;
        }

        @Override
        public Object getElementAt(int i) {
            throw new IndexOutOfBoundsException(i);
        }

        @Override
        public int hashCode() {
            return hash;
        }

        @Override
        public boolean equals(Object o) {
            return this == o;
        }
    }

    /**
     * The invokedynamic of all sources of {@link #treeDraws}, so that their
     * hash codes are the same in each call.
     */
    private static final InvokeDynamic SHARED_INDY =
            new InvokeDynamic(null, null, "m", null, List.of(), List.of());

    /** More than the 48 entries that grow a map to 128 buckets. */
    private static final int FILLERS = 60;

    private static final int COLLIDING = 12;

    /**
     * What {@link #treeDraws} observes: the answer of each add, the position
     * of the code drawn after each add, and per source whether the adds drew
     * its code and the code's position (-1 if they did not).
     */
    private record TreeDraws(List<Boolean> answers, List<Long> marks,
                             List<Boolean> drawn, List<Long> sources) {
    }

    /**
     * In a bin of sources with one hash code, which becomes a tree bin whose
     * ties draw the sources' identity hash codes, each draw is at the same
     * add as with the map of sets, and each callee goes to its own source.
     */
    @Test
    void drawsTheSourcesOfATreeBinAsTheMapOfSets() {
        // the first calls load classes, which draws codes
        oldTreeDraws();
        newTreeDraws();
        TreeDraws reference = oldTreeDraws();
        assertTrue(reference.drawn().contains(true), "no source was drawn: no tree bin");
        assertEquals(reference, oldTreeDraws(), "the reference repeats");
        assertEquals(reference, newTreeDraws());
    }

    private static TreeDraws oldTreeDraws() {
        Map<LambdaSource, Set<CSMethod>> map = new HashMap<>();
        return treeDraws(old(map), map);
    }

    private static TreeDraws newTreeDraws() {
        Map<LambdaSource, Object> map = new HashMap<>();
        return treeDraws(now(map), map);
    }

    private static TreeDraws treeDraws(Passed passed, Map<LambdaSource, ?> map) {
        // drawn before the prefix
        System.identityHashCode(SHARED_INDY);
        CSMethod fillerCallee = callees(1).get(0);
        for (int i = 1; i <= FILLERS; ++i) {
            passed.add(new LambdaSource(SHARED_INDY, new FixedHashContext(i)), fillerCallee);
        }
        List<LambdaSource> sources = new ArrayList<>();
        for (int i = 0; i < COLLIDING; ++i) {
            sources.add(new LambdaSource(SHARED_INDY, new FixedHashContext(0)));
        }
        List<CSMethod> first = callees(COLLIDING);
        List<CSMethod> second = callees(COLLIDING);
        // per source: three adds as the bin grows, three on the tree bin
        int adds = 6 * COLLIDING;
        boolean[] answers = new boolean[adds];
        int[] marks = new int[adds];
        int[] prefix = new int[IdentityHashSequence.PREFIX];
        for (int i = 0; i < prefix.length; ++i) {
            prefix[i] = System.identityHashCode(new Object());
        }
        int n = 0;
        for (int i = 0; i < COLLIDING; ++i) {
            // every other source gets its second callee in the tree bin only
            for (CSMethod callee : new CSMethod[]{first.get(i), first.get(i),
                    (i % 2 == 0 ? second : first).get(i)}) {
                answers[n] = passed.add(sources.get(i), callee);
                marks[n++] = System.identityHashCode(new Object());
            }
        }
        for (int i = 0; i < COLLIDING; ++i) {
            for (CSMethod callee : new CSMethod[]{first.get(i), second.get(i),
                    second.get(i)}) {
                answers[n] = passed.add(sources.get(i), callee);
                marks[n++] = System.identityHashCode(new Object());
            }
        }
        List<Boolean> drawn = new ArrayList<>();
        for (LambdaSource source : sources) {
            drawn.add(IdentityHashes.isDrawn(source));
        }
        List<Integer> codes = new ArrayList<>();
        for (int code : prefix) {
            codes.add(code);
        }
        List<Long> sourcePositions = new ArrayList<>();
        for (int i = 0; i < COLLIDING; ++i) {
            if (drawn.get(i)) {
                // alone, as the order of the sources' draws is not given
                List<Integer> one = new ArrayList<>(codes);
                one.add(System.identityHashCode(sources.get(i)));
                sourcePositions.addAll(IdentityHashSequence.positions(one));
            } else {
                sourcePositions.add(-1L);
            }
        }
        List<Boolean> answerList = new ArrayList<>();
        for (int i = 0; i < adds; ++i) {
            answerList.add(answers[i]);
            codes.add(marks[i]);
        }
        assertEquals(FILLERS + COLLIDING, map.size());
        for (int i = 0; i < COLLIDING; ++i) {
            assertEquals(List.of(first.get(i), second.get(i)),
                    new ArrayList<>((Set<?>) map.get(sources.get(i))),
                    "callees of source " + i);
        }
        return new TreeDraws(answerList, IdentityHashSequence.positions(codes),
                drawn, sourcePositions);
    }

    /**
     * A null callee fails after the map call, as the set's add did.
     */
    @Test
    void aNullCalleeFailsAndTheNextCalleeIsTheFirst() {
        Map<LambdaSource, Object> map = new HashMap<>();
        LambdaSource source = source();
        assertThrows(NullPointerException.class,
                () -> LambdaAnalysis.addPassedCallee(map, source, null));
        assertTrue(map.containsKey(source), "the map call came first");
        CSMethod callee = callees(1).get(0);
        assertTrue(LambdaAnalysis.addPassedCallee(map, source, callee));
        assertSame(callee, map.get(source));
        assertThrows(NullPointerException.class,
                () -> LambdaAnalysis.addPassedCallee(map, source, null));
        assertSame(callee, map.get(source));
    }

    /**
     * The map of a solve holds a single callee without a set.
     */
    @Test
    void aSolveHoldsASingleCalleeWithoutASet() throws IOException {
        Files.writeString(dir.resolve("Random1.java"),
                RandomLambdaProgram.source("Random1", 1));
        Main.main("-cp", dir.toString(), "-m", "Random1", "-a", "pta=cs:1-obj;"
                + "implicit-entries:false;only-app:true;handle-invokedynamic:true;"
                + "lambda-shared-edges:true;plugins:[" + Probe.class.getName() + "];");
        Map<?, ?> passed = (Map<?, ?>) field(lambdaAnalysis(), "capturedArgsPassed");
        int singles = 0;
        for (Object value : passed.values()) {
            if (value instanceof CSMethod) {
                ++singles;
            } else {
                assertTrue(assertInstanceOf(HybridHashSet.class, value).size() > 1,
                        "a set of one callee");
            }
        }
        assertTrue(singles > 0, "no source with a single callee: " + passed.size());
    }

    private static LambdaAnalysis lambdaAnalysis() {
        for (Object plugin : (List<?>) field(field(Probe.solver, "plugin"), "allPlugins")) {
            if (plugin instanceof LambdaAnalysis lambda) {
                return lambda;
            }
        }
        throw new AssertionError("no LambdaAnalysis");
    }

    private static Object field(Object owner, String name) {
        for (Class<?> c = owner.getClass(); c != null; c = c.getSuperclass()) {
            try {
                Field f = c.getDeclaredField(name);
                f.setAccessible(true);
                return f.get(owner);
            } catch (NoSuchFieldException e) {
                // declared in a superclass
            } catch (IllegalAccessException e) {
                throw new AssertionError("cannot read " + name, e);
            }
        }
        throw new AssertionError("no field " + name);
    }

    /**
     * Keeps the solver of the last run.
     */
    public static class Probe implements Plugin {

        static Solver solver;

        @Override
        public void setSolver(Solver solver) {
            Probe.solver = solver;
        }
    }
}
