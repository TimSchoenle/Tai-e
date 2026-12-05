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

import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;

import java.lang.management.ClassLoadingMXBean;
import java.lang.management.ManagementFactory;

/**
 * A fixed run over a {@link WorkList} in which the memo of merges answers,
 * shares and copies; as a program, it tells whether the memo loads a class.
 */
final class MergeMemoTrace {

    private static final int OBJECTS = 40_000;

    private final CSObj[] objs = TestElements.objects(OBJECTS);

    private final PointsToSetFactory factory =
            new PointsToSetFactory(TestElements.indexer(objs));

    private final Pointer[] pointers = new Pointer[24];

    int unions;

    int origins;

    MergeMemoTrace() {
        for (int i = 0; i < pointers.length; ++i) {
            pointers[i] = TestElements.pointer(i);
        }
    }

    WorkList list(boolean on) {
        return new WorkList(factory, true, false, 0, true, false, on);
    }

    private PointsToSet every(int from, int step) {
        PointsToSet set = factory.make();
        for (int i = from; i < OBJECTS; i += step) {
            set.addObject(objs[i]);
        }
        return set;
    }

    /**
     * @param check run after each round, and between polls
     */
    void run(WorkList list, Runnable check) {
        for (int round = 0; round < 6; ++round) {
            for (int k = 0; k < 3; ++k) {
                // the wider sets come later, so each gives a union
                PointsToSet set = every(round, 64 >> k);
                for (Pointer pointer : pointers) {
                    list.addFanOutEntry(pointer, set);
                }
                // the entries of a set end with the fan-out
                count(list);
                check.run();
                list.endFanOut();
            }
            for (int polls = 0; polls < 8; ++polls) {
                list.pollPointer();
                PointsToSet taken = list.takePolledDelta();
                count(list);
                for (Pointer pointer : pointers) {
                    list.addFanOutEntry(pointer, taken);
                }
                list.endFanOut();
                check.run();
            }
        }
        while (!list.isEmpty()) {
            list.pollPointer();
            list.takePolledDelta();
        }
        check.run();
    }

    private void count(WorkList list) {
        try {
            java.lang.reflect.Field union = WorkList.class.getDeclaredField("pairUnion");
            java.lang.reflect.Field origin = WorkList.class.getDeclaredField("takenOrigin");
            union.setAccessible(true);
            origin.setAccessible(true);
            Object[] kept = (Object[]) union.get(list);
            for (int i = 0; kept != null && i < kept.length; ++i) {
                unions += kept[i] != null ? 1 : 0;
            }
            origins += origin.get(list) != null ? 1 : 0;
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    public static void main(String[] args) {
        MergeMemoTrace trace = new MergeMemoTrace();
        Runnable none = () -> {
        };
        trace.run(trace.list(false), none);
        trace.run(trace.list(false), none);
        if (trace.unions != 0) {
            System.exit(3);
        }
        ClassLoadingMXBean classes = ManagementFactory.getClassLoadingMXBean();
        classes.getTotalLoadedClassCount();
        WorkList list = trace.list(true);
        long before = classes.getTotalLoadedClassCount();
        trace.run(list, none);
        long loaded = classes.getTotalLoadedClassCount() - before;
        System.out.println("loaded " + loaded + " unions " + trace.unions);
        System.exit(trace.unions > 0 && trace.origins > 0 ? 0 : 4);
    }
}
