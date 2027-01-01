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

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.function.BiPredicate;
import java.util.function.IntSupplier;

/**
 * The new receivers of a call split by the method they call (option {@code perf-receiver-splits}): many
 * variables get the same new objects and call the same method on them, and each such call would look up
 * the callee of every receiver type and walk over all receivers again. The split is made once and kept
 * for the last {@link #MAX_PAIRS} pairs of receivers and called method.
 * <p>
 * A pair is found by the contents of the receivers, a copy of their words that nothing changes; the sets
 * of a split are only read by their users. Only a large set of {@link #MIN_OBJECTS} objects or more is
 * split: it gives its objects in the order of their indexes, so equal ones have equal splits.
 * <p>
 * The kept splits use at most {@link #MAX_BYTES} by an estimate that is not below their size, however
 * many pairs that are. They all go when a class or a class loader is added, as the callees may change,
 * and at the end of the solve.
 */
final class ReceiverSplits {

    /**
     * With this system property, every split that is used again is compared with one made anew; a
     * difference ends the solve.
     */
    static final String VERIFY_PROPERTY = "spd.receiversplits.verify";

    static final int MIN_OBJECTS = 16;

    static final int MAX_PAIRS = 4096;

    static final long MAX_BYTES = 128L << 20;

    /**
     * The receivers of one call: groups that go to one callee each, and the receivers that must pass one
     * by one. Both are in the order of their (first) objects in the set.
     *
     * @param callees      per group its callee
     * @param firsts       per group its first receiver
     * @param receivers    per group its receivers, never changed
     * @param alone        the receivers outside the groups
     * @param aloneCallees their callees, null for a call that does not resolve
     * @param types        how many receiver types were looked up
     * @param objects      how many receivers there are
     * @param nanos        how long the split took
     * @param bytes        no less than what the arrays and sets use
     */
    record Split(JMethod[] callees, CSObj[] firsts, PointsToSet[] receivers,
                 CSObj[] alone, @Nullable JMethod[] aloneCallees,
                 int types, int objects, long nanos, long bytes) {
    }

    private record Pair(long[] words, int hash, MethodRef called) {

        @Override
        public boolean equals(Object o) {
            return o instanceof Pair other && hash == other.hash
                    && called.equals(other.called)
                    && (words == other.words || Arrays.equals(words, other.words));
        }

        @Override
        public int hashCode() {
            return hash;
        }
    }

    private record Kept(Split split, long bytes) {
    }

    /**
     * A callee while its receivers are collected.
     */
    private static final class Group {

        private final @Nullable JMethod callee;

        private @Nullable CSObj first;

        private @Nullable PointsToSet receivers;

        private Group(@Nullable JMethod callee) {
            this.callee = callee;
        }
    }

    /**
     * Looks up the callee of a receiver type.
     */
    @FunctionalInterface
    interface Dispatch {
        @Nullable JMethod calleeOf(Type type);
    }

    private final PointsToSetFactory factory;

    /**
     * Whether a receiver with its callee, or null, must pass one by one. The answer for a pair never
     * changes during the solve.
     */
    private final BiPredicate<CSObj, @Nullable JMethod> passesAlone;

    /**
     * A number that changes when the callee of a type may.
     */
    private final IntSupplier version;

    private final boolean verify = Boolean.getBoolean(VERIFY_PROPERTY);

    private final int maxPairs;

    private final long maxBytes;

    private final Map<Pair, Kept> kept = new LinkedHashMap<>(16, 0.75f, true);

    private int keptVersion;

    private long keptBytes;

    private long mostBytes;

    /** The words of the current receivers, null while no call has asked. */
    private long @Nullable [] words;

    private int wordsHash;

    private final IdentityScratchMap byType = new IdentityScratchMap();

    private final IdentityScratchMap byCallee = new IdentityScratchMap();

    private long made;

    private long madeObjects;

    private long madeNanos;

    private long findNanos;

    private long repeats;

    private long repeatedTypes;

    private long repeatedObjects;

    private long repeatedNanos;

    private long cleared;

    ReceiverSplits(PointsToSetFactory factory, BiPredicate<CSObj, @Nullable JMethod> passesAlone,
                   IntSupplier version) {
        this(factory, passesAlone, version, MAX_PAIRS, MAX_BYTES);
    }

    ReceiverSplits(PointsToSetFactory factory, BiPredicate<CSObj, @Nullable JMethod> passesAlone,
                   IntSupplier version, int maxPairs, long maxBytes) {
        this.factory = factory;
        this.passesAlone = passesAlone;
        this.version = version;
        this.maxPairs = maxPairs;
        this.maxBytes = maxBytes;
        this.keptVersion = version.getAsInt();
    }

    /**
     * Ends the use of the receivers of the variable before; to be called when others come.
     */
    void next() {
        words = null;
    }

    /**
     * @param receivers the new receivers of a variable, which do not change until {@link #next}
     * @param called    the method that a virtual or interface call names
     * @param dispatch  gives the callees of that call
     * @return the receivers split by callee, or null if they are not to be split
     */
    @Nullable Split of(PointsToSet receivers, MethodRef called, Dispatch dispatch) {
        long[] own = words;
        if (own == null && (receivers.size() < MIN_OBJECTS || !factory.isLarge(receivers))) {
            return null;
        }
        long start = System.nanoTime();
        if (own == null) {
            own = factory.toPackedLarge(receivers);
            if (own == null) {
                return null;
            }
            words = own;
            wordsHash = Arrays.hashCode(own);
        }
        int now = version.getAsInt();
        if (now != keptVersion) {
            clear();
            ++cleared;
            keptVersion = now;
        }
        Pair pair = new Pair(own, wordsHash * 31 + called.hashCode(), called);
        Kept known = kept.get(pair);
        long found = System.nanoTime();
        findNanos += found - start;
        if (known != null) {
            Split split = known.split;
            ++repeats;
            repeatedTypes += split.types;
            repeatedObjects += split.objects;
            repeatedNanos += split.nanos;
            if (verify) {
                verify(split, make(receivers, dispatch, found), called);
            }
            return split;
        }
        Split split = make(receivers, dispatch, found);
        ++made;
        madeObjects += split.objects;
        madeNanos += split.nanos;
        // a look-up may have loaded a class
        if (version.getAsInt() == keptVersion) {
            keep(pair, split);
        }
        return split;
    }

    private Split make(PointsToSet receivers, Dispatch dispatch, long start) {
        List<Group> groups = new ArrayList<>();
        List<CSObj> alone = new ArrayList<>();
        List<@Nullable JMethod> aloneCallees = new ArrayList<>();
        int last = 0;
        try {
            for (CSObj obj : receivers) {
                last = obj.getIndex();
                Type type = obj.getObject().getType();
                Group group = (Group) byType.get(type);
                if (group == null) {
                    group = groupOf(dispatch.calleeOf(type));
                    byType.put(type, group);
                }
                if (passesAlone.test(obj, group.callee)) {
                    alone.add(obj);
                    aloneCallees.add(group.callee);
                    continue;
                }
                PointsToSet set = group.receivers;
                if (set == null) {
                    set = factory.make();
                    group.receivers = set;
                    group.first = obj;
                    groups.add(group);
                }
                set.addObject(obj);
            }
            long bytes = bytesOf(groups, alone, last);
            return new Split(groups.stream().map(g -> g.callee).toArray(JMethod[]::new),
                    groups.stream().map(g -> g.first).toArray(CSObj[]::new),
                    groups.stream().map(g -> g.receivers).toArray(PointsToSet[]::new),
                    alone.toArray(CSObj[]::new), aloneCallees.toArray(JMethod[]::new),
                    byType.size(), receivers.size(), System.nanoTime() - start, bytes);
        } finally {
            byType.clear();
            byCallee.clear();
        }
    }

    /**
     * A large set has a block of 80 bytes for at least two packed words, 528 bytes for every 2^16 indexes
     * in which it has an object, and 8 bytes for every 2^16 indexes below its last one.
     *
     * @param last the index of the last receiver
     */
    private long bytesOf(List<Group> groups, List<CSObj> alone, int last) {
        long areas = (last >>> 16) + 1;
        long bytes = 300 + 8L * alone.size();
        for (Group group : groups) {
            PointsToSet set = Objects.requireNonNull(group.receivers);
            long packed = factory.packedLargeLength(set);
            bytes += 250 + (packed == 0 ? 8L * set.size()
                    : 40 * packed + 528 * Math.min(areas, packed / 2) + 8 * areas);
        }
        return bytes;
    }

    private Group groupOf(@Nullable JMethod callee) {
        if (callee == null) {
            return new Group(null);
        }
        Group group = (Group) byCallee.get(callee);
        if (group == null) {
            group = new Group(callee);
            byCallee.put(callee, group);
        }
        return group;
    }

    private void keep(Pair pair, Split split) {
        long bytes = split.bytes + 8L * pair.words.length;
        if (bytes > maxBytes) {
            return;
        }
        kept.put(pair, new Kept(split, bytes));
        keptBytes += bytes;
        Iterator<Kept> eldest = kept.values().iterator();
        while (kept.size() > maxPairs || keptBytes > maxBytes) {
            keptBytes -= eldest.next().bytes;
            eldest.remove();
        }
        mostBytes = Math.max(mostBytes, keptBytes);
    }

    private static void verify(Split split, Split expected, MethodRef called) {
        boolean same = Arrays.equals(split.callees, expected.callees)
                && Arrays.equals(split.firsts, expected.firsts)
                && Arrays.equals(split.alone, expected.alone)
                && Arrays.equals(split.aloneCallees, expected.aloneCallees);
        for (int i = 0; same && i < expected.receivers.length; i++) {
            same = split.receivers[i].getObjects().equals(expected.receivers[i].getObjects());
        }
        if (!same) {
            throw new IllegalStateException("kept receiver split of " + called
                    + " is not the one made anew");
        }
    }

    /**
     * Drops all kept splits.
     */
    void clear() {
        kept.clear();
        keptBytes = 0;
        words = null;
    }

    /**
     * @return the counters: splits used again with the look-ups by type, the receivers and the time to
     * split that this saved, splits made with their receivers and time, the time to find them, and what
     * was kept
     */
    String line() {
        return "repeats=" + repeats + " saved_lookups=" + repeatedTypes
                + " saved_receivers=" + repeatedObjects + " saved_ms=" + repeatedNanos / 1_000_000
                + " made=" + made + " made_receivers=" + madeObjects + " split_ms=" + madeNanos / 1_000_000
                + " find_ms=" + findNanos / 1_000_000 + " kept=" + kept.size()
                + " most_kb=" + mostBytes / 1024 + " cleared=" + cleared + " verified=" + verify;
    }
}
