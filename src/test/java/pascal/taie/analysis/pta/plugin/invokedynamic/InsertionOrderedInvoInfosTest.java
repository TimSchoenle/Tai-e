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

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.TestCallSites;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.lang.reflect.Array;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.ConcurrentModificationException;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.function.Function;
import java.util.function.Supplier;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link InstanceInvoInfos.InsertionOrdered} against its former form
 * ({@link OldInsertionOrderedInvoInfos}) on mixed direct and chained pairs
 * with every chained pair new, and that every chained pair is new in a solve.
 */
class InsertionOrderedInvoInfosTest {

    private static final int THRESHOLD = 8;

    /**
     * The chained sources per (invokedynamic, context).
     */
    private static final int VARIANTS = 6;

    private static final String VERIFY = "spd.lambda.verify";

    private static final String COUNTERS = "taie.pta.counters";

    @TempDir
    Path dir;

    @AfterEach
    void reset() {
        World.reset();
        Probe.infos = null;
        Probe.solver = null;
        Probe.markCheck = false;
        System.clearProperty(VERIFY);
        System.clearProperty(COUNTERS);
    }

    /**
     * A context with an identity hash code.
     */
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

    /**
     * Objects whose identity hash codes nobody has drawn, and the pairs of a
     * random sequence of calls; equal seeds give equal sequences.
     */
    private static final class Elements {

        private final List<CSCallSite> sites = new ArrayList<>();

        private final List<InvokeDynamic> indys = new ArrayList<>();

        private final List<Context> contexts = new ArrayList<>();

        private final List<LambdaSource> direct = new ArrayList<>();

        private final List<LambdaSource> chained = new ArrayList<>();

        Elements(int count) {
            for (int i = 0; i < count; ++i) {
                contexts.add(new IdentityContext());
                sites.add(TestCallSites.detached(contexts.get(i)));
                indys.add(new InvokeDynamic(null, null, "m" + i, null, List.of(), List.of()));
                direct.add(new LambdaSource(indys.get(i), contexts.get(i)));
            }
            CSVar a = TestCallSites.detachedVar(new IdentityContext(), 0);
            CSVar b = TestCallSites.detachedVar(new IdentityContext(), 1);
            CSVar c = TestCallSites.detachedVar(new IdentityContext(), 2);
            // several sources of one hash code; the last two hold a list
            List<List<CSVar>> variants = List.of(List.of(), List.of(a), List.of(b),
                    List.of(a, b), List.of(a, b, c), List.of(c, b, a));
            for (List<CSVar> args : variants) {
                for (int i = 0; i < count; ++i) {
                    chained.add(LambdaSource.chained(indys.get(i), contexts.get(i), args));
                }
            }
        }

        List<Object> all() {
            List<Object> all = new ArrayList<>();
            all.addAll(sites);
            all.addAll(indys);
            all.addAll(contexts);
            return all;
        }
    }

    private enum Kind { ADD, CONTAINS }

    private record Op(Kind kind, int site, int source, boolean chained) {
    }

    /**
     * Random calls; a chained pair is added at most once, and looked up only
     * before it is added, as in {@link LambdaAnalysis}.
     */
    private static List<Op> randomOps(Random random, int elements, int count,
                                      int percentChained) {
        List<Op> ops = new ArrayList<>();
        Set<Op> made = Sets.newSet();
        while (ops.size() < count) {
            Kind kind = random.nextInt(4) == 0 ? Kind.CONTAINS : Kind.ADD;
            boolean chained = random.nextInt(100) < percentChained;
            Op add = new Op(Kind.ADD, random.nextInt(elements),
                    random.nextInt(chained ? VARIANTS * elements : elements), chained);
            if (chained && (kind == Kind.ADD ? !made.add(add) : made.contains(add))) {
                // too few pairs are left: use a direct one
                add = new Op(Kind.ADD, add.site(), add.source() % elements, false);
            }
            ops.add(new Op(kind, add.site(), add.source(), add.chained()));
        }
        return ops;
    }

    private static boolean run(InstanceInvoInfos infos, Elements e, Op op) {
        CSCallSite site = e.sites.get(op.site());
        LambdaSource source = (op.chained() ? e.chained : e.direct).get(op.source());
        return op.kind() == Kind.ADD ? infos.add(site, source) : infos.contains(site, source);
    }

    private static List<Object> order(InstanceInvoInfos infos, Elements e) {
        List<Object> order = new ArrayList<>();
        infos.forEach((site, source) -> {
            order.add(e.sites.indexOf(site));
            order.add(e.direct.indexOf(source));
            order.add(e.chained.indexOf(source));
        });
        return order;
    }

    /**
     * The results, sizes, orders and the codes drawn after each call are
     * those of the former set.
     */
    private static void assertSameAsOld(List<Op> ops, int elements, String label) {
        Elements oldElements = new Elements(elements);
        Elements newElements = new Elements(elements);
        InstanceInvoInfos old = new OldInsertionOrderedInvoInfos();
        InstanceInvoInfos now = new InstanceInvoInfos.InsertionOrdered();
        for (int i = 0; i < ops.size(); ++i) {
            Op op = ops.get(i);
            String at = label + " call " + i + " " + op;
            assertEquals(run(old, oldElements, op), run(now, newElements, op), at);
            assertEquals(old.size(), now.size(), at);
            assertEquals(drawn(oldElements), drawn(newElements), at + ": codes drawn");
        }
        assertEquals(order(old, oldElements), order(now, newElements), label + ": order");
    }

    private static List<Boolean> drawn(Elements e) {
        return e.all().stream().map(IdentityHashes::isDrawn).toList();
    }

    /**
     * The positions, in the thread's sequence, of the code of every element
     * after {@code ops}: which codes the calls drew, and in which order.
     */
    private static List<Long> positions(List<Op> ops, int elements,
                                        Supplier<InstanceInvoInfos> infos) {
        Elements e = new Elements(elements);
        InstanceInvoInfos set = infos.get();
        List<Integer> codes = new ArrayList<>();
        for (int i = 0; i < IdentityHashSequence.PREFIX; ++i) {
            codes.add(System.identityHashCode(new Object()));
        }
        // no lambda here: its first linkage draws a code
        for (Op op : ops) {
            run(set, e, op);
        }
        // one search per element: positions wants the codes in drawing order
        List<Long> positions = new ArrayList<>();
        for (Object o : e.all()) {
            List<Integer> one = new ArrayList<>(codes);
            one.add(IdentityHashes.isDrawn(o) ? System.identityHashCode(o) : 0);
            positions.add(one.get(one.size() - 1) == 0
                    ? -1L : IdentityHashSequence.positions(one).get(0));
        }
        return positions;
    }

    @Test
    void randomMixesEqualTheFormerSetInResultsOrderAndDraws() {
        Random random = new Random(20261130L);
        for (int round = 0; round < 400; ++round) {
            int elements = 1 + random.nextInt(30);
            // down to empty-ish sets, up to several growths of the index
            int count = 1 + random.nextInt(round % 4 == 0 ? 600 : 24);
            int percentChained = random.nextInt(101);
            List<Op> ops = randomOps(random, elements, count, percentChained);
            assertSameAsOld(ops, elements, "round " + round + " chained " + percentChained);
        }
    }

    @Test
    void randomMixesDrawInTheOrderOfTheFormerSet() {
        Random random = new Random(7L);
        boolean drew = false;
        for (int round = 0; round < 60; ++round) {
            List<Op> ops = randomOps(random, 12, 4 + random.nextInt(40), random.nextInt(101));
            List<Long> old = positions(ops, 12, OldInsertionOrderedInvoInfos::new);
            assertEquals(old, positions(ops, 12, OldInsertionOrderedInvoInfos::new),
                    "round " + round + ": the former set repeats");
            assertEquals(old, positions(ops, 12, InstanceInvoInfos.InsertionOrdered::new),
                    "round " + round);
            drew |= old.stream().anyMatch(p -> p >= 0);
        }
        assertTrue(drew, "no round drew a code");
    }

    /**
     * Sets of thousands of pairs, over many growths of the pair array.
     */
    @Test
    void largeSetsEqualTheFormerSet() {
        Random random = new Random(31L);
        for (int percentChained : new int[] {0, 50, 100}) {
            List<Op> ops = randomOps(random, 100, 6_000, percentChained);
            Elements oldElements = new Elements(100);
            Elements newElements = new Elements(100);
            InstanceInvoInfos old = new OldInsertionOrderedInvoInfos();
            InstanceInvoInfos now = new InstanceInvoInfos.InsertionOrdered();
            for (int i = 0; i < ops.size(); ++i) {
                assertEquals(run(old, oldElements, ops.get(i)),
                        run(now, newElements, ops.get(i)), "call " + i);
            }
            assertEquals(old.size(), now.size());
            assertEquals(order(old, oldElements), order(now, newElements));
            assertEquals(drawn(oldElements), drawn(newElements));
        }
    }

    /**
     * The pair array grows by a half below 64 pairs, by an eighth from there.
     */
    @Test
    void theLargePairArrayGrowsByAnEighth() throws ReflectiveOperationException {
        Field field = InstanceInvoInfos.InsertionOrdered.class.getDeclaredField("pairs");
        field.setAccessible(true);
        Elements e = new Elements(100);
        InstanceInvoInfos infos = new InstanceInvoInfos.InsertionOrdered();
        int capacity = 1;
        for (int i = 0; i < 10_000; ++i) {
            infos.add(e.sites.get(i % 100), e.chained.get(i / 100));
            int now = Array.getLength(field.get(infos)) / 2;
            if (i == capacity) {
                assertEquals(i + Math.max(1, i < 64 ? i / 2 : i / 8), now, "pair " + i);
            } else {
                assertEquals(capacity, now, "pair " + i);
            }
            capacity = now;
        }
    }

    private static Op add(int i, boolean chained) {
        return new Op(Kind.ADD, i, i, chained);
    }

    /**
     * Adds {@code chained} chained pairs and then direct ones up to the
     * threshold, and returns the calls with {@code last} at the end.
     */
    private static List<Op> full(int chained, Op last) {
        List<Op> ops = new ArrayList<>();
        for (int i = 0; i < THRESHOLD; ++i) {
            ops.add(add(i, i < chained));
        }
        ops.add(last);
        return ops;
    }

    /**
     * The add after the eighth pair hashes all of them, whatever their
     * kinds, also when the direct pairs alone would stay below eight.
     */
    @Test
    void theTriggerCountsDirectAndChainedPairs() {
        for (int chained = 0; chained <= THRESHOLD; ++chained) {
            for (boolean last : new boolean[] {false, true}) {
                List<Op> ops = full(chained, add(THRESHOLD, last));
                String label = chained + " chained, then chained " + last;
                assertSameAsOld(ops, THRESHOLD + 1, label);
                assertAllDrawn(ops, label);
            }
        }
    }

    @Test
    void aPresentPairAtTheThresholdHashesThePairs() {
        for (int chained = 0; chained < THRESHOLD; ++chained) {
            List<Op> ops = full(chained, add(THRESHOLD - 1, false));
            assertSameAsOld(ops, THRESHOLD, chained + " chained, present pair");
            assertAllDrawn(ops, chained + " chained, present pair");
        }
    }

    private static void assertAllDrawn(List<Op> ops, String label) {
        Elements e = new Elements(THRESHOLD);
        Elements used = ops.size() == THRESHOLD + 1 && ops.get(THRESHOLD).site() == THRESHOLD
                ? new Elements(THRESHOLD + 1) : e;
        InstanceInvoInfos infos = new InstanceInvoInfos.InsertionOrdered();
        for (Op op : ops.subList(0, THRESHOLD)) {
            run(infos, used, op);
        }
        assertFalse(drawn(used).contains(true), label + ": drawn before the threshold");
        run(infos, used, ops.get(THRESHOLD));
        assertFalse(drawn(used).contains(false), label + ": not drawn at the threshold");
    }

    /**
     * Past the threshold a lookup and an add of a chained pair hash it.
     */
    @Test
    void chainedPairsOfAHashingSetAreHashed() {
        for (Kind kind : Kind.values()) {
            Elements e = new Elements(THRESHOLD + 2);
            InstanceInvoInfos infos = new InstanceInvoInfos.InsertionOrdered();
            for (int i = 0; i <= THRESHOLD; ++i) {
                run(infos, e, add(i, true));
            }
            int last = THRESHOLD + 1;
            assertFalse(IdentityHashes.isDrawn(e.sites.get(last)));
            run(infos, e, new Op(kind, last, last, true));
            assertTrue(IdentityHashes.isDrawn(e.sites.get(last)), kind + ": call site");
            assertTrue(IdentityHashes.isDrawn(e.indys.get(last)), kind + ": invokedynamic");
            assertTrue(IdentityHashes.isDrawn(e.contexts.get(last)), kind + ": context");
        }
    }

    /**
     * Only the insertion-ordered set takes a chained pair as new.
     */
    @Test
    void theHashOrderedSetLooksChainedPairsUp() {
        Elements e = new Elements(40);
        InstanceInvoInfos infos = new InstanceInvoInfos();
        for (int i = 0; i < 40; ++i) {
            assertTrue(run(infos, e, add(i, true)));
            assertTrue(run(infos, e, new Op(Kind.CONTAINS, i, i, true)));
            assertFalse(run(infos, e, add(i, true)));
        }
        assertEquals(40, infos.size());
    }

    @Test
    void aVisitorThatAddsIsReported() {
        Elements e = new Elements(2);
        InstanceInvoInfos infos = new InstanceInvoInfos.InsertionOrdered();
        run(infos, e, add(0, false));
        assertThrows(ConcurrentModificationException.class,
                () -> infos.forEach((site, source) -> run(infos, e, add(1, false))));
    }

    /**
     * A chained pair takes its two references and the slack of their array,
     * without the 8 to 12 bytes of the table and the bucket links.
     */
    @Test
    void chainedPairsTakeNoIndex() {
        double old = bytesPerPair(OldInsertionOrderedInvoInfos::new);
        double now = bytesPerPair(InstanceInvoInfos.InsertionOrdered::new);
        System.out.println("[inv] bytes per chained pair: former set " + old + ", now " + now);
        assertTrue(now + 7 < old, now + " vs " + old);
    }

    /**
     * A direct-only and a half chained set of more than eight pairs take no
     * more than the former set. Sets of up to eight pairs are printed only:
     * they take more by the fields of the set and the unused array of the
     * superclass.
     */
    @Test
    void directAndMixedSetsPastTheThresholdTakeNoMoreThanTheFormerSet() {
        for (int percentChained : new int[] {0, 50}) {
            for (int pairs : new int[] {1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 22, 24, 25, 48,
                    49, 96, 97, 1_000}) {
                long old = bytesPerSet(OldInsertionOrderedInvoInfos::new, pairs, percentChained);
                long now = bytesPerSet(InstanceInvoInfos.InsertionOrdered::new, pairs,
                        percentChained);
                String label = pairs + " pairs, chained " + percentChained + " %: former "
                        + old + ", now " + now + " bytes";
                System.out.println("[inv] " + label);
                if (pairs > THRESHOLD) {
                    assertTrue(now <= old, label);
                }
            }
        }
    }

    private static long bytesPerSet(Supplier<InstanceInvoInfos> newInfos, int pairs,
                                    int percentChained) {
        Elements e = new Elements(50);
        InstanceInvoInfos infos = newInfos.get();
        for (int i = 0; i < pairs; ++i) {
            boolean chained = percentChained > 0 && i % 2 == 0;
            infos.add(e.sites.get(i % 50), (chained ? e.chained : e.direct).get(i / 50));
        }
        return bytes(infos);
    }

    /**
     * In code compiled by C2 the hash of a chained pair, whose value nobody
     * reads, still draws the codes. Runs in a JVM of its own, whose
     * compilation log must name the methods at tier 4 before the fresh
     * elements are added and looked up.
     */
    @Test
    void chainedPairsAreHashedInCompiledCode() throws IOException, InterruptedException {
        Path log = dir.resolve("c2.txt");
        Process process = new ProcessBuilder(
                Path.of(System.getProperty("java.home"), "bin", "java").toString(),
                "-Xbatch", "-Xmx256m", "-XX:+PrintCompilation",
                "-cp", System.getProperty("java.class.path"), CompiledRun.class.getName())
                .redirectErrorStream(true)
                .redirectOutput(log.toFile())
                .start();
        assertEquals(0, process.waitFor(), () -> tail(log));
        List<String> lines = Files.readAllLines(log);
        int warm = lines.indexOf(CompiledRun.WARM);
        assertTrue(warm > 0, () -> tail(log));
        for (String method : List.of("add", "contains")) {
            assertTrue(lines.subList(0, warm).stream().anyMatch(line -> line.matches(
                    "\\s*\\d+\\s+\\d+[ %sbn!]*\\s4\\s+pascal\\S*InsertionOrdered::"
                            + method + " .*")), method + " not compiled by C2: " + tail(log));
        }
    }

    private static String tail(Path log) {
        try {
            List<String> lines = Files.readAllLines(log);
            return String.join("\n", lines.subList(Math.max(0, lines.size() - 30), lines.size()));
        } catch (IOException e) {
            return e.toString();
        }
    }

    /**
     * The child JVM of {@link #chainedPairsAreHashedInCompiledCode}.
     */
    static final class CompiledRun {

        static final String WARM = "[inv] warm";

        private static final int FRESH = 64;

        private CompiledRun() {
        }

        public static void main(String[] args) {
            Elements warm = new Elements(100);
            boolean any = false;
            for (int round = 0; round < 300; ++round) {
                InstanceInvoInfos infos = new InstanceInvoInfos.InsertionOrdered();
                for (int i = 0; i < 1_000; ++i) {
                    CSCallSite site = warm.sites.get(i % 100);
                    any |= infos.contains(site, warm.chained.get(i / 100));
                    infos.add(site, warm.chained.get(i / 100));
                }
            }
            System.out.println();
            System.out.println(WARM);
            System.out.flush();
            InstanceInvoInfos infos = new InstanceInvoInfos.InsertionOrdered();
            for (int i = 0; i <= THRESHOLD; ++i) {
                infos.add(warm.sites.get(i), warm.chained.get(i));
            }
            Elements fresh = new Elements(2 * FRESH);
            for (int i = 0; i < FRESH; ++i) {
                infos.add(fresh.sites.get(i), fresh.chained.get(i));
            }
            for (int i = FRESH; i < 2 * FRESH; ++i) {
                any |= infos.contains(fresh.sites.get(i), fresh.chained.get(i));
            }
            if (any || drawn(fresh).contains(false)) {
                System.out.println("[inv] not drawn " + drawn(fresh) + " found " + any);
                System.exit(1);
            }
        }
    }

    private static double bytesPerPair(Supplier<InstanceInvoInfos> newInfos) {
        Elements e = new Elements(100);
        InstanceInvoInfos infos = newInfos.get();
        for (int i = 0; i < 10_000; ++i) {
            infos.add(e.sites.get(i / 100), e.chained.get(i % 100));
        }
        return bytes(infos) / 10_000.0;
    }

    /**
     * @return the bytes of {@code infos} and its arrays, with a header of 12
     * bytes, references of 4 and objects aligned to 8: counted, as a heap
     * measurement sees what the tests before left behind.
     */
    private static long bytes(InstanceInvoInfos infos) {
        long size = 12;
        long arrays = 0;
        try {
            for (Class<?> c = infos.getClass(); c != Object.class; c = c.getSuperclass()) {
                for (Field f : c.getDeclaredFields()) {
                    if (Modifier.isStatic(f.getModifiers())) {
                        continue;
                    }
                    f.setAccessible(true);
                    Object value = f.get(infos);
                    size += f.getType() == boolean.class ? 1 : 4;
                    if (value != null && value.getClass().isArray()) {
                        arrays += aligned(16 + 4L * Array.getLength(value));
                    } else {
                        assertTrue(value == null || f.getType().isPrimitive(), f.toString());
                    }
                }
            }
        } catch (IllegalAccessException e) {
            throw new AssertionError("cannot read the fields", e);
        }
        return aligned(size) + arrays;
    }

    private static long aligned(long bytes) {
        return (bytes + 7) / 8 * 8;
    }

    // ---- solves

    /**
     * Compares the set with the former one at every call.
     */
    private static final class Lockstep extends InstanceInvoInfos {

        private static int chainedAdds;

        private static int directAdds;

        private static int repeatedAdds;

        private static int mixedPastThreshold;

        private static int chainedLookups;

        private static int found;

        private final InstanceInvoInfos old = new OldInsertionOrderedInvoInfos();

        private final InstanceInvoInfos now = new InstanceInvoInfos.InsertionOrdered();

        private boolean chained;

        private boolean direct;

        @Override
        protected boolean keepsInsertionOrder() {
            return true;
        }

        @Override
        boolean add(CSCallSite site, LambdaSource source) {
            boolean added = old.add(site, source);
            // the claim, with the former set as the judge
            assertTrue(added || !source.isChained(), "a chained pair added twice");
            assertEquals(added, now.add(site, source));
            if (source.isChained()) {
                ++chainedAdds;
                chained = true;
            } else {
                ++directAdds;
                direct = true;
            }
            if (!added) {
                ++repeatedAdds;
            }
            if (chained && direct && old.size() > THRESHOLD) {
                ++mixedPastThreshold;
            }
            return added;
        }

        @Override
        boolean contains(CSCallSite site, LambdaSource source) {
            boolean contains = old.contains(site, source);
            assertEquals(contains, now.contains(site, source));
            if (source.isChained()) {
                ++chainedLookups;
            }
            if (contains) {
                ++found;
            }
            return contains;
        }

        @Override
        int size() {
            assertEquals(old.size(), now.size());
            return old.size();
        }

        @Override
        void forEach(Visitor<? super CSCallSite, ? super LambdaSource> visitor) {
            List<Object> expected = new ArrayList<>();
            old.forEach((site, source) -> {
                expected.add(site);
                expected.add(source);
            });
            List<Object> actual = new ArrayList<>();
            now.forEach((site, source) -> {
                actual.add(site);
                actual.add(source);
                visitor.visit(site, source);
            });
            assertEquals(expected, actual);
        }
    }

    /**
     * Adds each chained pair twice to an insertion-ordered set.
     */
    private static final class Repeating extends InstanceInvoInfos {

        private final InstanceInvoInfos infos = new InstanceInvoInfos.InsertionOrdered();

        @Override
        boolean add(CSCallSite site, LambdaSource source) {
            boolean added = infos.add(site, source);
            if (source.isChained()) {
                infos.add(site, source);
            }
            return added;
        }

        @Override
        boolean contains(CSCallSite site, LambdaSource source) {
            return infos.contains(site, source);
        }

        @Override
        int size() {
            return infos.size();
        }

        @Override
        void forEach(Visitor<? super CSCallSite, ? super LambdaSource> visitor) {
            infos.forEach(visitor);
        }
    }

    private record Solve(List<String> events, List<Long> positions) {
    }

    /**
     * Gives the solve the sets of {@link #infos} and records its events and
     * the positions of the codes drawn at them.
     */
    public static class Probe implements Plugin {

        private static @Nullable Function<CSVar, InstanceInvoInfos> infos;

        private static @Nullable Solver solver;

        /**
         * Whether to mark before and after a check of the chained pairs.
         */
        private static boolean markCheck;

        /**
         * The chained pairs that the marked check visited.
         */
        private static long chainedChecked;

        /**
         * The chained pairs of the sets with at least two pairs at the
         * marked check, counted by the probe itself.
         */
        private static long chainedHeld;

        private static final List<String> EVENTS = new ArrayList<>();

        private static final List<Integer> MARKS = new ArrayList<>();

        @Override
        public void setSolver(Solver solver) {
            Probe.solver = solver;
        }

        @Override
        public void onStart() {
            EVENTS.clear();
            MARKS.clear();
            for (int i = 0; i < IdentityHashSequence.PREFIX; ++i) {
                mark();
            }
            if (infos != null) {
                set("newInvoInfos", infos);
            }
        }

        @Override
        public void onPhaseFinish() {
            if (!markCheck) {
                return;
            }
            try {
                LambdaAnalysis lambda = lambdaAnalysis();
                Object verifier = field(lambda, "verifier").get(lambda);
                Method check = verifier.getClass().getDeclaredMethod(
                        "checkChainedPairs", String.class);
                check.setAccessible(true);
                // the first call loads classes and links, which may draw
                check.invoke(verifier, "warm");
                Field counter = field(verifier, "chainedPairChecks");
                long before = counter.getLong(verifier);
                mark();
                check.invoke(verifier, "marked");
                mark();
                chainedChecked = counter.getLong(verifier) - before;
                chainedHeld = 0;
                for (Object held : ((Map<?, ?>) field(lambda, "invoInfos").get(lambda)).values()) {
                    InstanceInvoInfos set = (InstanceInvoInfos) held;
                    if (set.size() >= 2) {
                        set.forEach((site, source) -> chainedHeld += source.isChained() ? 1 : 0);
                    }
                }
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot run the check", e);
            }
        }

        private static void mark() {
            MARKS.add(System.identityHashCode(new Object()));
        }

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            EVENTS.add("method " + csMethod);
            mark();
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EVENTS.add("edge " + edge);
            mark();
        }

        @Override
        public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
            StringBuilder line = new StringBuilder("pts ").append(csVar.getIndex());
            for (CSObj obj : pts) {
                line.append(' ').append(obj);
            }
            EVENTS.add(line.toString());
            mark();
        }

        private static void set(String name, Object value) {
            try {
                LambdaAnalysis lambda = lambdaAnalysis();
                field(lambda, name).set(lambda, value);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot set " + name, e);
            }
        }

        private static LambdaAnalysis lambdaAnalysis() throws ReflectiveOperationException {
            Object plugin = field(solver, "plugin").get(solver);
            for (Object p : (List<?>) field(plugin, "allPlugins").get(plugin)) {
                if (p instanceof LambdaAnalysis lambda) {
                    return lambda;
                }
            }
            throw new AssertionError("no LambdaAnalysis");
        }

        private static Field field(Object o, String name) throws NoSuchFieldException {
            Field f = o.getClass().getDeclaredField(name);
            f.setAccessible(true);
            return f;
        }
    }

    private Solve solve(String main, String options,
                        @Nullable Function<CSVar, InstanceInvoInfos> infos) {
        Probe.infos = infos;
        Main.main("-cp", dir.toString(), "-m", main, "-a", "pta=" + options
                + "implicit-entries:false;only-app:true;handle-invokedynamic:true;"
                + "lambda-deterministic-order:true;"
                + "plugins:[" + Probe.class.getName() + "];");
        return new Solve(List.copyOf(Probe.EVENTS),
                IdentityHashSequence.positions(Probe.MARKS));
    }

    private String write(long seed) throws IOException {
        String main = "Random" + seed;
        Files.writeString(dir.resolve(main + ".java"), RandomLambdaProgram.source(main, seed));
        return main;
    }

    /**
     * The verify mode fails a solve that adds a chained pair twice.
     */
    @Test
    void verifyModeFailsAChainedPairAddedTwice() throws IOException {
        System.setProperty(VERIFY, "true");
        String main = write(1);
        solve(main, "cs:ci;", null);
        Throwable thrown = assertThrows(Throwable.class,
                () -> solve(main, "cs:ci;", v -> new Repeating()));
        boolean found = false;
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            found |= t.getMessage() != null && t.getMessage().contains("chained pair twice");
        }
        assertTrue(found, () -> "another failure: " + thrown);
    }

    /**
     * The check of the verify mode, apart from class loading at its first
     * call, draws no code of an object without one, and none of its own; it
     * visits every chained pair of a set with at least two pairs. A code that
     * the solve drew before is not seen.
     */
    @Test
    void verifyModeChecksTheChainedPairsWithoutADraw() throws IOException {
        System.setProperty(VERIFY, "true");
        Probe.markCheck = true;
        Probe.chainedChecked = 0;
        Probe.chainedHeld = 0;
        List<Long> positions = solve(write(1), "cs:1-obj;", null).positions();
        assertTrue(Probe.chainedHeld > 0, "chained pairs");
        assertEquals(Probe.chainedHeld, Probe.chainedChecked, "chained pairs checked");
        int last = positions.size() - 1;
        assertEquals(positions.get(last - 1) + 1, positions.get(last));
    }

    /**
     * Events and draw positions of whole solves. These do not cover a chained
     * pair that is not hashed (mutants M5 and M6 of the lane notes) nor a
     * first hashing of the direct pairs only (M7): the solver draws the codes
     * of a chained pair before it reaches the set, in {@link ChainedSources}
     * and {@link ChainedCalls}. The draw tests above cover them.
     */
    @ParameterizedTest
    @CsvSource({"ci, false, false, false", "ci, true, true, false", "1-obj, true, false, false",
            "2-obj, true, true, false", "1-call, false, true, false", "1-call, true, false, false",
            "1-call, false, false, true"})
    void solvesEqualThoseOfTheFormerSet(String cs, boolean census, boolean skip,
                                        boolean counters) throws IOException {
        if (counters) {
            System.setProperty(COUNTERS, "true");
        }
        String options = "cs:" + cs + ";census:" + census + ";lambda-skip-repeated-call:" + skip
                + ";lambda-shared-edges:true;";
        Lockstep.chainedAdds = 0;
        Lockstep.directAdds = 0;
        Lockstep.repeatedAdds = 0;
        Lockstep.mixedPastThreshold = 0;
        Lockstep.chainedLookups = 0;
        Lockstep.found = 0;
        for (long seed = 0; seed < 4; ++seed) {
            String main = write(seed);
            // the first solves load classes, which draws codes
            solve(main, options, v -> new OldInsertionOrderedInvoInfos());
            solve(main, options, null);
            Solve old = solve(main, options, v -> new OldInsertionOrderedInvoInfos());
            String label = cs + " seed " + seed;
            assertEquals(old, solve(main, options, v -> new OldInsertionOrderedInvoInfos()),
                    label + ": the former set repeats");
            Solve now = solve(main, options, null);
            assertEquals(old.events(), now.events(), label + ": events");
            assertEquals(old.positions(), now.positions(), label + ": codes drawn");
            assertEquals(old.events(), solve(main, options, v -> new Lockstep()).events(),
                    label + ": events in lockstep");
        }
        System.out.println("[inv] " + options + " chained " + Lockstep.chainedAdds + " direct "
                + Lockstep.directAdds + " repeated " + Lockstep.repeatedAdds
                + " mixed past the threshold " + Lockstep.mixedPastThreshold
                + " chained lookups " + Lockstep.chainedLookups + " found " + Lockstep.found);
        if (census || skip || counters) {
            assertTrue(Lockstep.chainedLookups > 0, "lookups of chained pairs");
        } else {
            assertEquals(0, Lockstep.chainedLookups, "lookups without counters and skip");
        }
        if (cs.equals("1-call")) {
            // one lambda object of several heap contexts calls a site again
            assertTrue(Lockstep.repeatedAdds > 0, "adds of present pairs");
            assertTrue(Lockstep.found > 0, "lookups of present pairs");
        }
        assertTrue(Lockstep.chainedAdds > 0, "chained pairs");
        assertTrue(Lockstep.directAdds > 0, "direct pairs");
        assertTrue(Lockstep.mixedPastThreshold > 0, "mixed sets past the threshold");
    }
}
