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
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;

/**
 * The receiver objects that one batched call site passes to {@code this}
 * variables (option {@code perf-receiver-runs}): consecutive receivers of
 * one variable are a run. Its first receiver is added at once, as without
 * the option, which makes the variable pending; the later ones are added
 * together when the run ends. Nothing is polled during a batch, so the
 * pending delta gets the same objects before anything reads it, and the
 * work list gets the same entries in the same order.
 * <p>
 * Mostly every receiver of the delta goes to one variable. The run then adds
 * the delta itself and no set is built.
 * <p>
 * A small set iterates in insertion order. {@link #settle()} therefore ends
 * a small run before a plugin's callback, which may add to any variable. The
 * solver's own adds of the batch between two receivers go to the result of
 * the call; they keep the order only as long as the result shares no work
 * list entry with a {@code this} variable: that takes a cycle group with the
 * {@code this} variable in it, and so an edge into it, which neither the
 * solver nor a plugin makes ({@code this} gets its objects by adds). The
 * {@link Adder} must add a set as if its objects came one by one
 * ({@link WorkList#addEntryObjects}).
 */
final class ReceiverRuns {

    /**
     * Adds the objects of a set to the variable; only reads the set and does
     * not keep it.
     */
    @FunctionalInterface
    interface Adder {
        void add(Pointer thisVar, PointsToSet objects);
    }

    private final PointsToSetFactory ptsFactory;

    private final Adder adder;

    /** The receivers of the call site, null outside of a batch. */
    private @Nullable PointsToSet receivers;

    /** The number of receivers begun ({@link #next()}). */
    private int position;

    /** The variable of the current run, null before the first one. */
    private @Nullable Pointer runVar;

    /**
     * While the current run is the first {@code prefix} receivers: their
     * number; else 0. Its receivers after the first wait to be added.
     */
    private int prefix;

    /**
     * The receivers of the current run that wait to be added, when
     * {@link #prefix} is 0; null if there are none.
     */
    private @Nullable PointsToSet waiting;

    /** The getter whose load was offered last in this batch, and its {@code this}. */
    private @Nullable CSMethod lastGetter;

    private @Nullable CSVar lastGetterThis;

    ReceiverRuns(PointsToSetFactory ptsFactory, Adder adder) {
        this.ptsFactory = ptsFactory;
        this.adder = adder;
    }

    /**
     * Starts the batch of one call site.
     *
     * @param receivers the receiver objects, which do not change before
     *                  {@link #end()}
     */
    void begin(PointsToSet receivers) {
        clear();
        this.receivers = receivers;
    }

    /**
     * Starts the batch of one call site of which only some receivers come here, in the order of all.
     */
    void beginPart() {
        clear();
        // no run is the first receivers of all
        position = 1;
    }

    /**
     * Begins the next receiver, in the iteration order of the receivers.
     */
    void next() {
        ++position;
    }

    /**
     * Passes the current receiver, {@code recvObj}, to {@code thisVar}.
     */
    void add(Pointer thisVar, CSObj recvObj) {
        if (thisVar == runVar) {
            if (prefix != 0) {
                if (prefix == position - 1) {
                    ++prefix;
                    return;
                }
                collectPrefix();
            }
            if (waiting == null) {
                waiting = ptsFactory.make();
            }
            waiting.addObject(recvObj);
            return;
        }
        flush();
        runVar = thisVar;
        prefix = position == 1 ? 1 : 0;
        adder.add(thisVar, ptsFactory.make(recvObj));
    }

    /**
     * Called before a plugin's callback, which may add to any variable: adds
     * the waiting receivers if their order could be seen.
     */
    void settle() {
        if (prefix != 0) {
            collectPrefix();
        }
        if (waiting != null && !ptsFactory.isLarge(waiting)) {
            flush();
        }
    }

    /**
     * Ends the batch: adds the receivers that wait.
     */
    void end() {
        if (prefix > 1 && prefix == position && runVar != null && receivers != null) {
            // every receiver went to one variable
            adder.add(runVar, receivers);
        } else {
            flush();
        }
        clear();
    }

    /**
     * Forgets the batch without adding what waits.
     */
    void clear() {
        receivers = null;
        position = 0;
        runVar = null;
        prefix = 0;
        waiting = null;
        lastGetter = null;
        lastGetterThis = null;
    }

    /**
     * @return the {@code this} variable of {@code getter} if its load was
     * the last one offered in this batch, else null
     */
    @Nullable CSVar offeredGetter(CSMethod getter) {
        return getter == lastGetter ? lastGetterThis : null;
    }

    void offerGetter(CSMethod getter, CSVar thisVar) {
        lastGetter = getter;
        lastGetterThis = thisVar;
    }

    /**
     * Turns a run that is the first {@link #prefix} receivers into one with
     * the {@link #waiting} receivers in a set of their own.
     */
    private void collectPrefix() {
        int count = prefix;
        prefix = 0;
        if (count < 2 || receivers == null) {
            return;
        }
        PointsToSet collected = ptsFactory.make();
        int i = 0;
        for (CSObj obj : receivers) {
            if (i == count) {
                break;
            }
            if (i != 0) {
                collected.addObject(obj);
            }
            ++i;
        }
        waiting = collected;
    }

    private void flush() {
        if (prefix != 0) {
            collectPrefix();
        }
        PointsToSet objects = waiting;
        if (objects != null && runVar != null) {
            waiting = null;
            adder.add(runVar, objects);
        }
    }
}
