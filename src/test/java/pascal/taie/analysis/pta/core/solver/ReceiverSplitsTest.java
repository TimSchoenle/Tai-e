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
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.NullType;
import pascal.taie.language.type.VoidType;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.function.BiPredicate;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link ReceiverSplits}: which splits are used again, for how long, and what they hold.
 */
class ReceiverSplitsTest {

    private static final int OBJECTS = 200;

    /** Every third object has another type. */
    private final CSObj[] objs = IntStream.range(0, OBJECTS).mapToObj(i -> TestElements.object(
            new MockObj(() -> "o", i, i % 3 == 0 ? VoidType.VOID : NullType.NULL, null, false), i))
            .toArray(CSObj[]::new);

    private final PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));

    private final JClass owner = new JClass(null, "A", "none");

    private final MethodRef called = MethodRef.get(owner, "a", List.of(), VoidType.VOID, false, false);

    private final MethodRef other = MethodRef.get(owner, "b", List.of(), VoidType.VOID, false, false);

    private int version;

    /** No call resolves here, and each type is a group of its own. */
    private @Nullable JMethod callee;

    @AfterEach
    void verifyOff() {
        System.clearProperty(ReceiverSplits.VERIFY_PROPERTY);
    }

    private ReceiverSplits splits(int maxPairs, long maxBytes) {
        return new ReceiverSplits(factory, (obj, target) -> obj.getIndex() % 2 == 0,
                () -> version, maxPairs, maxBytes);
    }

    private ReceiverSplits.@Nullable Split split(ReceiverSplits splits, MethodRef ref, PointsToSet set) {
        splits.next();
        return splits.of(set, ref, type -> callee);
    }

    private PointsToSet set(int from, int to) {
        PointsToSet set = factory.make();
        for (int i = from; i < to; i++) {
            set.addObject(objs[i]);
        }
        return set;
    }

    @Test
    void aSplitIsFoundByTheContentsAndTheCalledMethod() {
        ReceiverSplits splits = splits(10, 1 << 20);
        PointsToSet receivers = set(0, 100);
        ReceiverSplits.Split made = split(splits, called, receivers);
        assertNotNull(made);
        assertSame(made, split(splits, called, set(0, 100)));
        assertNotSame(made, split(splits, other, receivers));
        assertNotSame(made, split(splits, called, set(0, 101)));
        // the set of the first question changes: neither its split nor the way to it does
        receivers.addObject(objs[150]);
        assertNotSame(made, split(splits, called, receivers));
        assertSame(made, split(splits, called, set(0, 100)));
        assertEquals(100, made.objects());
    }

    @Test
    void aSmallSetIsNotSplit() {
        ReceiverSplits splits = splits(10, 1 << 20);
        assertNull(split(splits, called, set(0, ReceiverSplits.MIN_OBJECTS - 1)));
        assertNull(split(splits, called, set(0, 1)));
    }

    @Test
    void theReceiversThatPassAloneAreInNoGroup() {
        ReceiverSplits.Split made = split(splits(10, 1 << 20), called, set(3, 90));
        assertNotNull(made);
        List<CSObj> alone = new ArrayList<>();
        PointsToSet voids = factory.make();
        PointsToSet nulls = factory.make();
        for (int i = 3; i < 90; i++) {
            if (i % 2 == 0) {
                alone.add(objs[i]);
            } else {
                (i % 3 == 0 ? voids : nulls).addObject(objs[i]);
            }
        }
        assertEquals(alone, Arrays.asList(made.alone()));
        assertEquals(alone.size(), made.aloneCallees().length);
        assertEquals(2, made.receivers().length);
        assertEquals(voids.getObjects(), made.receivers()[0].getObjects());
        assertEquals(nulls.getObjects(), made.receivers()[1].getObjects());
        assertEquals(List.of(objs[3], objs[5]), Arrays.asList(made.firsts()));
        assertEquals(2, made.types());
    }

    @Test
    void theOldestPairGoesFirstAndTheBytesAreBounded() {
        ReceiverSplits splits = splits(2, 1 << 20);
        ReceiverSplits.Split first = split(splits, called, set(0, 50));
        ReceiverSplits.Split second = split(splits, called, set(0, 60));
        assertSame(first, split(splits, called, set(0, 50)));
        split(splits, called, set(0, 70));
        assertSame(first, split(splits, called, set(0, 50)));
        assertNotSame(second, split(splits, called, set(0, 60)));

        ReceiverSplits tight = splits(1000, 3000);
        for (int to = 40; to < 140; to++) {
            split(tight, called, set(0, to));
        }
        String line = tight.line();
        int kept = Integer.parseInt(line.replaceFirst(".* kept=(\\d+) .*", "$1"));
        assertTrue(kept > 0 && kept < 10, line);
        assertTrue(line.contains(" most_kb=2 "), line);
        ReceiverSplits none = splits(1000, 100);
        assertNotSame(split(none, called, set(0, 50)), split(none, called, set(0, 50)));
    }

    @Test
    void aNewClassEndsAllSplits() {
        ReceiverSplits splits = splits(10, 1 << 20);
        ReceiverSplits.Split made = split(splits, called, set(0, 50));
        version++;
        assertNotSame(made, split(splits, called, set(0, 50)));
        // a class that comes while the callees are looked up
        splits.next();
        ReceiverSplits.Split during = splits.of(set(0, 80), called, type -> {
            version++;
            return callee;
        });
        assertNotSame(during, split(splits, called, set(0, 80)));
    }

    @Test
    void verifyEndsAtASplitThatIsNoLongerRight() {
        System.setProperty(ReceiverSplits.VERIFY_PROPERTY, "true");
        boolean[] changed = {false};
        BiPredicate<CSObj, @Nullable JMethod> alone = (obj, target) -> changed[0] && obj.getIndex() == 7;
        ReceiverSplits splits = new ReceiverSplits(factory, alone, () -> version);
        split(splits, called, set(0, 50));
        split(splits, called, set(0, 50));
        changed[0] = true;
        assertThrows(IllegalStateException.class, () -> split(splits, called, set(0, 50)));
    }
}
