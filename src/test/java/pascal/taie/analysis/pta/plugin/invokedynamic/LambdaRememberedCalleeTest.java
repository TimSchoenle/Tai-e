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
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.selector.KCountingSelector;
import pascal.taie.analysis.pta.core.cs.selector.KMixedSelector;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.util.Indexer;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.function.Consumer;
import java.util.function.LongUnaryOperator;
import java.util.stream.LongStream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertIterableEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * A grouping of {@link LambdaAnalysis} that remembers the last receiver's
 * callee adds the same facts in the same order, and draws the same identity
 * hash codes, as one that looks up the callee of each receiver.
 */
class LambdaRememberedCalleeTest {

    private static final String VERIFY = "spd.lambda.verify";

    /** The options of the client run. */
    private static final String CLIENT = "lambda-shared-edges:true;"
            + "lambda-skip-repeated-call:true;share-points-to-sets:true;"
            + "lambda-shared-receiver-groups:true;";

    /** The methods of the program of {@link #directed} that make receivers. */
    private static final int MAKERS = 12;

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        System.clearProperty(VERIFY);
        KCountingSelector.callSiteFree = false;
        KMixedSelector.lying = false;
        KMixedSelector.callSiteFree = false;
        Probe.check = null;
        Probe.OBJECTS.clear();
        Probe.marking = false;
    }

    private record Run(List<String> events, LambdaCounters counters) {

        long inGroup() {
            long pairs = 0;
            for (int path = 0; path <= LambdaCounters.PATH_SHARED; ++path) {
                pairs += counters.calleeInGroup(path);
            }
            return pairs;
        }

        long inGroupSame() {
            long same = 0;
            for (int path = 0; path <= LambdaCounters.PATH_SHARED; ++path) {
                same += counters.calleeInGroupSame(path);
            }
            return same;
        }

        long acrossGroups() {
            long pairs = 0;
            for (int path = 0; path <= LambdaCounters.PATH_SHARED; ++path) {
                pairs += counters.calleeAcrossGroups(path);
            }
            return pairs;
        }

        long acrossGroupsSame() {
            long same = 0;
            for (int path = 0; path <= LambdaCounters.PATH_SHARED; ++path) {
                same += counters.calleeAcrossGroupsSame(path);
            }
            return same;
        }

        @Override
        public String toString() {
            return "in group " + inGroupSame() + "/" + inGroup()
                    + ", across groups " + acrossGroupsSame() + "/" + acrossGroups();
        }
    }

    private void solveQuietly(String main, String options, boolean remember, boolean census) {
        Probe.remember = remember;
        Probe.counters = null;
        Main.main("-cp", dir.toString(), "-m", main, "-a", "pta=implicit-entries:false;"
                + "only-app:true;handle-invokedynamic:true;lambda-deterministic-order:true;"
                + "census:" + census + ";" + options
                + "plugins:[" + Probe.class.getName() + "];");
        assertEquals(census, Probe.counters != null, "the counters are kept with census only");
    }

    private Run solve(String main, String options, boolean remember) {
        solveQuietly(main, options, remember, true);
        LambdaCounters counters = Probe.counters;
        assertNotNull(counters);
        return new Run(List.copyOf(Probe.EVENTS), counters);
    }

    /**
     * @return the run that remembers, which equals the one that does not
     */
    private Run compare(String main, String options) {
        String label = main + " " + options;
        Run old = solve(main, options, false);
        assertFalse(old.events().isEmpty(), label);
        assertEquals(0, old.inGroupSame() + old.acrossGroupsSame(), label);
        Run now = solve(main, options, true);
        assertIterableEquals(old.events(), now.events(), label);
        LambdaCounters o = old.counters();
        LambdaCounters n = now.counters();
        assertEquals(o.edgesOffered(), n.edgesOffered(), label);
        assertEquals(o.edgesNew(), n.edgesNew(), label);
        assertEquals(o.thisUpdates(), n.thisUpdates(), label);
        System.out.println("[remembered-callee] " + label + ": " + now);
        return now;
    }

    private void compile(String name, String source) throws IOException {
        Path file = dir.resolve(name + ".java");
        Files.writeString(file, source);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "-g:source,lines", "--release", "8",
                "-d", dir.toString(), file.toString()));
    }

    /**
     * Receivers of three types, two of which have one callee: classes in turn
     * make two receivers each of the first type, so that under type contexts
     * its callee changes and returns; as many receivers of the third type,
     * with a callee of its own; and a few of the second.
     */
    private static String directed(String name) {
        StringBuilder s = new StringBuilder("import java.util.function.*;\n");
        s.append("public class ").append(name).append(" { static Object h;\n");
        s.append("static Object site(Function f, Object a) { return f.apply(a); }\n");
        s.append("public static void main(String[] args) {\n");
        for (int i = 0; i < MAKERS; ++i) {
            s.append(i % 2 == 0 ? "A" : "B").append(".make").append(i).append("();\n");
        }
        s.append("h = new Q(); Object a = h;\n");
        s.append("site((Function) (Function<P, Object>) P::m, a);\n");
        s.append("site((Function) (Function<P, Object>) P::n, a);\n");
        s.append("} }\n");
        s.append("class P { Object m() { return this; } Object n() { ").append(name)
                .append(".h = new R(); return this; } }\n");
        s.append("class Q extends P { }\n");
        s.append("class R extends P { Object m() { return new P(); } }\n");
        for (String maker : List.of("A", "B")) {
            s.append("class ").append(maker).append(" {\n");
            for (int i = 0; i < MAKERS; ++i) {
                if ((i % 2 == 0) == maker.equals("A")) {
                    s.append("static void make").append(i).append("() { ").append(name)
                            .append(".h = new P(); ").append(name).append(".h = new P(); ")
                            .append(name).append(".h = new R(); }\n");
                }
            }
            s.append("}\n");
        }
        return s.toString();
    }

    @ParameterizedTest
    @ValueSource(strings = {
            "cs:ci;", "cs:ci;" + CLIENT, "cs:1-type;", "cs:1-type;" + CLIENT,
            "cs:2-type;", "cs:1-obj;" + CLIENT, "cs:2-obj;", "cs:1-call;" + CLIENT})
    void theDirectedProgramKeepsFactsAndOrder(String options) throws IOException {
        compile("Directed", directed("Directed"));
        Run now = compare("Directed", options);
        String label = options + " " + now;
        assertTrue(now.inGroup() > 0 && now.acrossGroups() > 0, label);
        if (options.contains("-type")) {
            // the callees of one type alternate by the class that made it
            assertTrue(now.inGroupSame() > 0 && now.inGroupSame() < now.inGroup(), label);
        } else if (options.contains("-obj")) {
            // a callee per receiver
            assertEquals(0, now.inGroupSame() + now.acrossGroupsSame(), label);
        } else {
            // a callee per type, or one for two types
            assertEquals(now.inGroup(), now.inGroupSame(), label);
            assertTrue(now.acrossGroupsSame() > 0, label);
            assertTrue(now.acrossGroupsSame() < now.acrossGroups(), label);
        }
    }

    @ParameterizedTest
    @ValueSource(strings = {
            "cs:ci;" + CLIENT, "cs:1-type;" + CLIENT, "cs:1-obj;", "cs:2-obj;" + CLIENT,
            "cs:1-call;", "cs:ci;lambda-shared-receiver-groups:true;pack-cold-deltas:1;"})
    void randomProgramsKeepFactsAndOrder(String options) throws IOException {
        for (int seed = 0; seed < 3; ++seed) {
            String main = "M" + seed;
            compile(main, LambdaEventReuseTest.RandomProgram.make(
                    main, new Random(seed * 31L + 5)));
            assertTrue(compare(main, options).inGroup() > 0, main + " " + options);
        }
    }

    /**
     * The verify mode, which replays each grouping object by object, finds
     * no difference.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;", "cs:1-type;", "cs:1-obj;"})
    void theVerifyModeFindsNoDifference(String options) throws IOException {
        compile("Verified", directed("Verified"));
        System.setProperty(VERIFY, "true");
        compare("Verified", options);
    }

    /**
     * The context of a callee that the selector does not report as receiver
     * free is selected for every receiver, remembered callee or not:
     * selecting may create it.
     */
    @ParameterizedTest
    @ValueSource(booleans = {true, false})
    void theContextIsSelectedPerReceiver(boolean callSiteFree) throws IOException {
        compile("Counted", directed("Counted"));
        KCountingSelector.callSiteFree = callSiteFree;
        KCountingSelector.INSTANCE_SELECTIONS.set(0);
        solveQuietly("Counted", "cs:1-counting;", false, false);
        long old = KCountingSelector.INSTANCE_SELECTIONS.getAndSet(0);
        assertTrue(old > 0);
        solveQuietly("Counted", "cs:1-counting;", true, false);
        assertEquals(old, KCountingSelector.INSTANCE_SELECTIONS.get());
    }

    private static long sum(LongUnaryOperator perPath) {
        return LongStream.rangeClosed(0, LambdaCounters.PATH_SHARED).map(perPath).sum();
    }

    /**
     * The program of {@link #directed} with the methods {@code k} in place of
     * {@code m}: the target {@code P.k} has a callee of call site contexts
     * ({@code P.k}) and one of receiver contexts ({@code R.k}), the target
     * {@code P.n} one of receiver contexts. {@code P.n}, called by the second
     * method reference only, passes several new objects of both types at once
     * to the receiver variable, which then has both invocations.
     */
    private static String mixed(String name) {
        String h = name + ".h = ";
        return directed(name).replace("P::m", "P::k").replace("Object m()", "Object k()")
                .replace("static Object h;", "static Object h; static Object g;")
                .replace("h = new Q(); Object a", "g = new P(); g = new P(); g = new P();"
                        + " g = new R(); g = new R(); g = new R(); h = new Q(); Object a")
                .replace(h + "new R(); return this;",
                        h + "new R(); " + h + name + ".g; return this;");
    }

    /**
     * Under a selector that depends on the receiver for some callees only,
     * the groups of the others are added at once, with fewer selections, and
     * the dependent callees are selected for each receiver.
     */
    @ParameterizedTest
    @CsvSource({"false,false", "false,true", "true,false", "true,true"})
    void addsTheGroupsOfReceiverFreeCalleesAtOnce(boolean callSiteFree, boolean client)
            throws IOException {
        compile("Mixed", mixed("Mixed"));
        KMixedSelector.callSiteFree = callSiteFree;
        String options = client ? CLIENT : "";
        KMixedSelector.freeSelections = 0;
        KMixedSelector.dependentSelections = 0;
        Run old = solve("Mixed", "cs:1-mixed;" + options, false);
        long oldFree = KMixedSelector.freeSelections;
        long oldDependent = KMixedSelector.dependentSelections;
        KMixedSelector.freeSelections = 0;
        KMixedSelector.dependentSelections = 0;
        Run now = solve("Mixed", "cs:1-mixed;" + options, true);
        assertIterableEquals(old.events(), now.events());
        assertTrue(oldDependent > 0);
        assertEquals(oldDependent, KMixedSelector.dependentSelections);
        LambdaCounters c = now.counters();
        long groups = sum(p -> c.calleeFreeGroups((int) p));
        long objects = sum(p -> c.calleeFreeObjects((int) p));
        String label = groups + " groups of " + objects + " receivers";
        assertTrue(groups > 0, label);
        // at most one selection per group; single receivers may spare more
        assertTrue(oldFree - KMixedSelector.freeSelections >= objects - groups, label);
        assertTrue(now.inGroupSame() > 0 && now.inGroupSame() < now.inGroup(),
                label + " " + now);
        LambdaCounters o = old.counters();
        assertEquals(0, sum(p -> o.calleeFreeGroups((int) p)));
        if (callSiteFree) {
            int shared = LambdaCounters.PATH_SHARED;
            assertTrue(c.calleeFreeGroups(shared) > 0, label + " " + now);
            assertTrue(c.calleeInGroupSame(shared) < c.calleeInGroup(shared),
                    "dependent pairs in a shared grouping: " + label + " " + now);
        }
    }

    /**
     * Runs {@code check} on a grouping at the phase end of a solve.
     */
    private void inspect(String options, Consumer<Fixture> check) throws IOException {
        compile("Inspected", options.contains("mixed")
                ? mixed("Inspected") : directed("Inspected"));
        System.setProperty(VERIFY, "true");
        Probe.check = check;
        solveQuietly("Inspected", options, true, false);
        assertTrue(Probe.checked, "the grouping was not inspected");
    }

    /**
     * Exactly the first receiver of a free callee selects its context, as
     * long as no other callee comes in between; every receiver of a dependent
     * one does; and every receiver does if nothing is remembered.
     */
    @ParameterizedTest
    @ValueSource(booleans = {true, false})
    void selectsOncePerRunOfAFreeCallee(boolean callSiteFree) throws IOException {
        KMixedSelector.callSiteFree = callSiteFree;
        inspect("cs:1-mixed;", f -> {
            // a list group, then a single object of the same callee
            assertSelections(f, List.of(f.p(), f.q(), f.r()), true, 1, 2);
            // a single object does not ask, a list group does
            assertSelections(f, List.of(f.q(), f.p(), f.r()), true, 2, 2);
            // a dependent callee in between ends the remembered answer
            assertSelections(f, List.of(f.p(), f.r(), f.q()), true, 2, 2);
            assertSelections(f, List.of(f.p(), f.q(), f.r()), false, 6, 2);
        });
    }

    private static void assertSelections(Fixture f, List<List<CSObj>> order, boolean remembers,
                                         long free, long dependent) {
        KMixedSelector.freeSelections = 0;
        KMixedSelector.dependentSelections = 0;
        f.group(groups(order), remembers);
        assertEquals(free, KMixedSelector.freeSelections);
        assertEquals(dependent, KMixedSelector.dependentSelections);
    }

    private static ReceiverGroups<Type, CSObj> groups(List<List<CSObj>> order) {
        List<CSObj> objs = order.stream().flatMap(List::stream).toList();
        return ReceiverGroups.group(objs, o -> o.getObject().getType());
    }

    /**
     * The verify mode finds a grouping whose callees come in another order,
     * and one whose set of the same objects in the same order has another
     * form.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;", "cs:1-call;", "cs:1-mixed;"})
    void theVerifyModeFindsAnotherOrderOrForm(String options) throws IOException {
        inspect(options, f -> {
            ReceiverGroups<Type, CSObj> groups = groups(List.of(f.p(), f.q(), f.r()));
            assertNull(f.checkInversion(groups, f.group(groups, true)));

            Object reordered = f.group(groups, true);
            Map<CSMethod, PointsToSet> callees = Fixture.receiversByCallee(reordered);
            assertTrue(callees.size() > 1);
            CSMethod first = callees.keySet().iterator().next();
            PointsToSet receivers = callees.remove(first);
            callees.put(first, receivers);
            assertDiffers(f.checkInversion(groups, reordered));

            // objects of ascending indexes, so both forms iterate them alike
            ReceiverGroups<Type, CSObj> ascending = groups(List.of(f.p(), f.r()));
            Object reformed = f.group(ascending, true);
            assertNull(f.checkInversion(ascending, reformed));
            Map.Entry<CSMethod, PointsToSet> entry = Fixture.receiversByCallee(reformed)
                    .entrySet().stream().filter(e -> e.getValue().size() > 4)
                    .findFirst().orElseThrow();
            PointsToSet small = entry.getValue();
            PointsToSet large = small.copy();
            // a bulk add counts the objects it already holds
            large.addAll(small);
            PointsToSetFactory forms = new PointsToSetFactory(f.objIndexer());
            assertFalse(forms.isLarge(small));
            assertTrue(forms.isLarge(large));
            assertEquals(small.objects().toList(), large.objects().toList());
            entry.setValue(large);
            assertDiffers(f.checkInversion(ascending, reformed));
        });
    }

    private static void assertDiffers(Throwable thrown) {
        assertNotNull(thrown, "no difference found");
        assertTrue(String.valueOf(thrown.getMessage())
                .contains("differs from the one over every type"), thrown.toString());
    }

    /**
     * The verify mode, which replays the receivers of the points-to set
     * without a grouping, finds a grouping that lacks a receiver and one that
     * gives a receiver to another callee, all callees and the number of facts
     * being the same.
     */
    @ParameterizedTest
    @ValueSource(strings = {"cs:ci;", "cs:1-call;", "cs:1-mixed;"})
    void theVerifyModeFindsALostOrMisplacedReceiver(String options) throws IOException {
        // edges with their sources, which the check takes
        inspect(options + "lambda-shared-edges:false;", f -> {
            List<CSObj> objs = List.of(f.p(), f.q(), f.r()).stream()
                    .flatMap(List::stream).toList();
            PointsToSet recvObjs = new PointsToSetFactory(f.objIndexer()).make();
            objs.forEach(recvObjs::addObject);
            ReceiverGroups<Type, CSObj> groups = groups(List.of(objs));
            assertNull(f.checkGrouping(recvObjs, f.group(groups, true)));

            CSObj last = f.p().get(f.p().size() - 1);
            Object lacking = f.group(groups, true);
            List<PointsToSet> sets = setsOf(lacking);
            assertTrue(sets.get(0).contains(last));
            sets.get(0).removeIf(o -> o == last);
            assertFactsDiffer(f.checkGrouping(recvObjs, lacking));

            Object misplaced = f.group(groups, true);
            sets = setsOf(misplaced);
            sets.get(0).removeIf(o -> o == last);
            assertTrue(sets.get(1).addObject(last));
            assertFactsDiffer(f.checkGrouping(recvObjs, misplaced));
        });
    }

    private static List<PointsToSet> setsOf(Object grouper) {
        List<PointsToSet> sets = List.copyOf(Fixture.receiversByCallee(grouper).values());
        assertTrue(sets.size() > 1);
        return sets;
    }

    private static void assertFactsDiffer(Throwable thrown) {
        assertNotNull(thrown, "no difference found");
        String message = String.valueOf(thrown.getMessage());
        assertTrue(message.contains("grouped facts differ")
                && message.contains("(partial=false)"), thrown.toString());
    }

    /**
     * The verify mode, which selects the context per receiver, finds a
     * selector that reports a receiver-dependent callee as free.
     */
    @Test
    void theVerifyModeFindsASelectorThatBreaksItsContract() throws IOException {
        compile("Lying", mixed("Lying"));
        System.setProperty(VERIFY, "true");
        solveQuietly("Lying", "call-batching:per-object;cs:1-mixed;", true, false);
        KMixedSelector.lying = true;
        Throwable thrown = assertThrows(Throwable.class, () -> solveQuietly(
                "Lying", "call-batching:per-object;cs:1-mixed;", true, false));
        boolean found = false;
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            // the check by order comes before the one by facts
            found |= String.valueOf(t.getMessage())
                    .contains("differs from the one over every type");
        }
        assertTrue(found, thrown.toString());
    }

    /**
     * Without counters, the solver thread draws the same number of identity
     * hash codes between any two events, and gives them to the same objects.
     */
    @ParameterizedTest
    @CsvSource({"cs:ci;,false", "cs:1-type;,false", "cs:1-obj;,false", "cs:1-call;,false",
            "cs:1-mixed;,false", "cs:1-mixed;,true"})
    void drawsTheSameIdentityHashCodes(String cs, boolean callSiteFree) throws IOException {
        compile("Drawn", cs.contains("mixed") ? mixed("Drawn") : directed("Drawn"));
        KMixedSelector.callSiteFree = callSiteFree;
        String options = cs + CLIENT;
        Probe.marking = true;
        // the first solves load classes, which draws codes
        draws(options, false);
        draws(options, true);
        Draws reference = draws(options, false);
        assertTrue(reference.objects().stream().anyMatch(position -> position >= 0),
                "no recorded object got its code in the solve");
        if (cs.contains("mixed")) {
            assertTrue(reference.callees().size() > 1
                    && reference.callees().stream().allMatch(position -> position >= 0),
                    "the free and the dependent callee get their codes in the solve: "
                            + reference.callees());
        }
        assertEquals(reference, draws(options, false), "the reference repeats");
        assertEquals(reference, draws(options, true));
    }

    /**
     * The positions, in the solver thread's sequence of identity hash codes,
     * of the codes drawn at the events, of those of the events' objects, and
     * of those of the methods {@code k} (-1 for none of the solve).
     */
    private record Draws(List<Long> events, List<Long> objects, List<Long> callees) {
    }

    private Draws draws(String options, boolean remember) {
        solveQuietly("Drawn", options, remember, false);
        List<Long> events = IdentityHashSequence.positions(Probe.MARKS);
        long end = events.get(events.size() - 1);
        // a code is never 0 once drawn
        List<Long> objects = IdentityHashSequence.find(Probe.MARKS,
                Probe.OBJECTS.stream().map(LambdaRememberedCalleeTest::drawnCode).toList(), end);
        List<Long> callees = IdentityHashSequence.find(Probe.MARKS,
                Probe.OBJECTS.stream().filter(o -> o instanceof JMethod m
                                && m.getName().equals("k"))
                        .map(LambdaRememberedCalleeTest::drawnCode).distinct().toList(), end);
        return new Draws(events, objects, callees);
    }

    private static int drawnCode(Object o) {
        return IdentityHashes.isDrawn(o) ? System.identityHashCode(o) : 0;
    }

    /**
     * The default remembers.
     */
    @Test
    void remembersByDefault() throws ReflectiveOperationException {
        Field f = LambdaAnalysis.class.getDeclaredField("rememberCallee");
        f.setAccessible(true);
        assertTrue(f.getBoolean(new LambdaAnalysis()));
    }

    /**
     * What a test needs to make a grouping at the phase end of a solve: the
     * call site and target of a method reference to {@code P.m} or
     * {@code P.k}, and receivers: five of {@code P}, one of {@code Q}, two of
     * {@code R}.
     */
    private record Fixture(LambdaAnalysis lambda, Indexer<CSObj> objIndexer, CSCallSite site,
                           MethodRef target, LambdaEdgeSource source,
                           List<CSObj> p, List<CSObj> q, List<CSObj> r) {

        /**
         * @return the complete {@code CalleeGrouper} of {@code groups}
         */
        @SuppressWarnings("unchecked")
        Object group(ReceiverGroups<Type, CSObj> groups, boolean remembers) {
            try {
                Constructor<?> maker = Class.forName(LambdaAnalysis.class.getName()
                        + "$CalleeGrouper").getDeclaredConstructors()[0];
                maker.setAccessible(true);
                Object grouper = maker.newInstance(lambda, site, target, null, null, false,
                        LambdaCounters.PATH_CALL, remembers);
                groups.forEachGroup((ReceiverGroups.Visitor<Type, CSObj, Object>) grouper);
                return grouper;
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }

        @SuppressWarnings("unchecked")
        static Map<CSMethod, PointsToSet> receiversByCallee(Object grouper) {
            return (Map<CSMethod, PointsToSet>) Probe.get(grouper, "receiversByCallee");
        }

        /**
         * @return what the verify mode throws for {@code grouper}, or null
         */
        Throwable checkInversion(ReceiverGroups<Type, CSObj> groups, Object grouper) {
            return thrownBy("checkInversion", new Class<?>[]{CSCallSite.class, MethodRef.class,
                    ReceiverGroups.class, grouper.getClass()}, site, target, groups, grouper);
        }

        /**
         * @return what the verify mode throws for {@code grouper} as the
         * grouping of {@code recvObjs}, or null
         */
        Throwable checkGrouping(PointsToSet recvObjs, Object grouper) {
            return thrownBy("checkGrouping", new Class<?>[]{CSCallSite.class, PointsToSet.class,
                    MethodRef.class, LambdaSource.class, Map.class},
                    site, recvObjs, target, (LambdaSource) source, receiversByCallee(grouper));
        }

        private Throwable thrownBy(String name, Class<?>[] types, Object... args) {
            Object verifier = Probe.get(lambda, "verifier");
            try {
                Method check = verifier.getClass().getDeclaredMethod(name, types);
                check.setAccessible(true);
                check.invoke(verifier, args);
                return null;
            } catch (InvocationTargetException e) {
                return e.getCause();
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
        }
    }

    /**
     * Sets the mode of the run's {@link LambdaAnalysis} and records the
     * events of the solve.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        /**
         * Codes drawn by this class: some at the start, then one per event.
         */
        static final List<Integer> MARKS = new ArrayList<>();

        static boolean marking;

        /**
         * While marking, the objects of the events; recording draws nothing.
         */
        static final List<Object> OBJECTS = new ArrayList<>();

        /**
         * Run on the grouping fixture at the first phase end that has one.
         */
        static Consumer<Fixture> check;

        static boolean checked;

        private final List<CSObj> receivers = new ArrayList<>();

        private Edge<CSCallSite, CSMethod> call;

        static boolean remember;

        static LambdaCounters counters;

        private Solver solver;

        private static void mark() {
            if (marking) {
                MARKS.add(System.identityHashCode(new Object()));
            }
        }

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
        }

        @Override
        public void onStart() {
            EVENTS.clear();
            MARKS.clear();
            OBJECTS.clear();
            checked = false;
            LambdaAnalysis lambda = lambdaAnalysis();
            counters = (LambdaCounters) get(lambda, "counters");
            try {
                field(lambda, "rememberCallee").setBoolean(lambda, remember);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(e);
            }
            for (int i = 0; i < IdentityHashSequence.PREFIX; ++i) {
                mark();
            }
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            EVENTS.add("method " + csMethod);
            keep(csMethod, csMethod.getContext(), csMethod.getMethod());
            mark();
        }

        private static void keep(Object... objects) {
            if (marking) {
                OBJECTS.addAll(Arrays.asList(objects));
            }
        }

        private List<CSObj> receivers(String type, int count) {
            List<CSObj> objs = receivers.stream()
                    .filter(o -> o.getObject().getType().getName().equals(type))
                    .sorted(Comparator.comparingInt(CSObj::getIndex)).limit(count).toList();
            assertEquals(count, objs.size(), type);
            return objs;
        }

        @Override
        public void onPhaseFinish() {
            if (check == null || checked || call == null) {
                return;
            }
            checked = true;
            check.accept(new Fixture(lambdaAnalysis(), solver.getCSManager().getObjectIndexer(),
                    call.getCallSite(), call.getCallee().getMethod().getRef(),
                    ((LambdaCallEdge) call).getSource(),
                    receivers("P", 5), receivers("Q", 1), receivers("R", 2)));
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EVENTS.add("edge " + edge);
            JMethod callee = edge.getCallee().getMethod();
            if (callee.getDeclaringClass().getName().equals("P")
                    && (callee.getName().equals("m") || callee.getName().equals("k"))) {
                call = edge;
            }
            keep(edge.getCallSite(), edge.getCallSite().getCallSite(), edge.getCallee());
            mark();
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            StringBuilder line = new StringBuilder("pts ").append(csVar.getIndex())
                    .append(' ').append(csVar);
            for (CSObj obj : pts) {
                line.append(' ').append(obj.getIndex()).append(':').append(obj);
                // by identity: hashing the objects would draw their codes
                if (check != null && receivers.stream().noneMatch(o -> o == obj)) {
                    receivers.add(obj);
                }
                keep(obj, obj.getObject(), obj.getContext());
            }
            EVENTS.add(line.toString());
            keep(csVar, csVar.getVar());
            mark();
        }

        private LambdaAnalysis lambdaAnalysis() {
            for (Object plugin : (List<?>) get(get(solver, "plugin"), "allPlugins")) {
                if (plugin instanceof LambdaAnalysis lambda) {
                    return lambda;
                }
            }
            throw new AssertionError("no LambdaAnalysis");
        }

        private static Object get(Object o, String name) {
            try {
                return field(o, name).get(o);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError(name, e);
            }
        }

        private static Field field(Object o, String name) throws NoSuchFieldException {
            Field f = o.getClass().getDeclaredField(name);
            f.setAccessible(true);
            return f;
        }
    }
}
