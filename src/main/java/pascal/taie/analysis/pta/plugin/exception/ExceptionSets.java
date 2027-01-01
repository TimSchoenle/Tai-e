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

package pascal.taie.analysis.pta.plugin.exception;

import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.IndexerBitSet;
import pascal.taie.util.collection.Maps;

import java.util.Arrays;
import java.util.Comparator;
import java.util.Map;
import java.util.Set;
import java.util.function.Supplier;

/**
 * Works on whole sets of exceptions for {@link ExceptionAnalysis} with
 * {@link ExceptionRings}, where a flush hands the same few sets to many
 * handlers and wrappers.
 * <ul>
 * <li>What a handler catches is an intersection with the set of all
 * exceptions of its type ({@link #caughtBy}), not a test per exception.</li>
 * <li>The exception sets have a numbering of their own, so the solver's sets
 * take them one exception at a time. Equal sets are taken over once, and
 * everyone who asks gets a copy ({@link #toPointsToSet}).</li>
 * </ul>
 */
final class ExceptionSets {

    /**
     * How many sets are kept at most; then all are dropped.
     */
    private static final int KEPT = 1024;

    /**
     * Smaller sets are taken over each time: a copy would cost as much.
     */
    private static final int MIN_KEPT_SIZE = 8;

    private static final Comparator<CSObj> BY_GLOBAL_INDEX =
            Comparator.comparingInt(CSObj::getIndex);

    private final Supplier<PointsToSet> solverSets;

    private final TypeSystem typeSystem;

    private final ExceptionObjIndexer indexer;

    private final boolean isSparse;

    /**
     * The exceptions of a type among the first {@link #known} of the indexer.
     */
    private static final class OfType {

        private final IndexerBitSet<CSObj> set;

        private int known;

        private OfType(IndexerBitSet<CSObj> set) {
            this.set = set;
        }
    }

    private final Map<Type, OfType> byType = Maps.newMap();

    /**
     * From a set of exceptions to the same one in the solver's numbering.
     * Neither changes, and neither leaves this class.
     */
    private final Map<IndexerBitSet<CSObj>, PointsToSet> taken = Maps.newMap();

    /**
     * How many exceptions were put into a set of the solver one by one.
     */
    private long moved;

    /**
     * How many exceptions got into a set of the solver with a copy only.
     */
    private long copied;

    /**
     * @param solverSets makes the empty sets of the solver
     * @param isSparse   as for the sets that come in
     */
    ExceptionSets(Supplier<PointsToSet> solverSets, TypeSystem typeSystem,
                  ExceptionObjIndexer indexer, boolean isSparse) {
        this.solverSets = solverSets;
        this.typeSystem = typeSystem;
        this.indexer = indexer;
        this.isSparse = isSparse;
    }

    /**
     * @return a new set with {@code exceptions}
     */
    IndexerBitSet<CSObj> copyOf(Set<CSObj> exceptions) {
        IndexerBitSet<CSObj> copy = new IndexerBitSet<>(indexer, isSparse);
        copy.addAll(exceptions);
        return copy;
    }

    /**
     * @return all exceptions that have an index now and that a handler of
     * {@code type} catches; for reading only. Those that got their index
     * after the last call are looked at first.
     */
    IndexerBitSet<CSObj> caughtBy(Type type) {
        OfType ofType = byType.computeIfAbsent(type,
                t -> new OfType(new IndexerBitSet<>(indexer, isSparse)));
        for (; ofType.known < indexer.size(); ++ofType.known) {
            CSObj exception = indexer.getObject(ofType.known);
            if (typeSystem.isSubtype(type, exception.getObject().getType())) {
                ofType.set.add(exception);
            }
        }
        return ofType.set;
    }

    /**
     * @return a new set of the solver with {@code exceptions}, a set over the
     * indexer of the exception objects; the caller may change it
     */
    PointsToSet toPointsToSet(Set<CSObj> exceptions) {
        int size = exceptions.size();
        if (size < MIN_KEPT_SIZE) {
            return move(exceptions);
        }
        IndexerBitSet<CSObj> key = copyOf(exceptions);
        PointsToSet known = taken.get(key);
        if (known == null) {
            if (taken.size() == KEPT) {
                taken.clear();
            }
            known = move(exceptions);
            taken.put(key, known);
        } else {
            copied += size;
        }
        return known.copy();
    }

    /**
     * In the order of the global indexes, whichever order the exceptions got
     * their local ones in.
     */
    private PointsToSet move(Set<CSObj> exceptions) {
        CSObj[] sorted = exceptions.toArray(new CSObj[0]);
        Arrays.sort(sorted, BY_GLOBAL_INDEX);
        PointsToSet pts = solverSets.get();
        pts.addObjects(sorted, 0, sorted.length);
        moved += sorted.length;
        return pts;
    }

    /**
     * Drops the kept sets, which are of use within a flush.
     */
    void dropKept() {
        taken.clear();
    }

    long moved() {
        return moved;
    }

    long copied() {
        return copied;
    }
}
