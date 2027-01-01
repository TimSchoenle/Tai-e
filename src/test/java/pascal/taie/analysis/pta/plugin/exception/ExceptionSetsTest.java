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

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.IndexerBitSet;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The set operations of a flush: what a handler catches follows the
 * exceptions that come later, and no one who got a set of the solver changes
 * the one that somebody else gets.
 */
class ExceptionSetsTest {

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void aTypeCatchesExceptionsThatGotTheirIndexAfterItWasAskedFor(boolean isSparse) {
        Solver solver = solver();
        ExceptionObjIndexer indexer = new ExceptionObjIndexer();
        ExceptionSets sets = sets(solver, indexer, isSparse);
        Type runtime = type(solver, "java.lang.RuntimeException");
        Type throwable = type(solver, "java.lang.Throwable");
        assertTrue(sets.caughtBy(runtime).isEmpty());

        CSObj first = exception(solver, "java.lang.IllegalStateException", "first");
        CSObj error = exception(solver, "java.lang.Error", "error");
        indexer.getIndex(first);
        indexer.getIndex(error);
        assertEquals(Set.of(first), Set.copyOf(sets.caughtBy(runtime)));

        CSObj late = exception(solver, "java.lang.IllegalArgumentException", "late");
        indexer.getIndex(late);
        assertEquals(Set.of(first, late), Set.copyOf(sets.caughtBy(runtime)));
        assertEquals(Set.of(first, error, late), Set.copyOf(sets.caughtBy(throwable)));
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void nobodyChangesTheSetThatSomebodyElseGets(boolean isSparse) {
        Solver solver = solver();
        ExceptionObjIndexer indexer = new ExceptionObjIndexer();
        ExceptionSets sets = sets(solver, indexer, isSparse);
        List<CSObj> many = new ArrayList<>();
        for (int i = 0; i < 100; ++i) {
            many.add(exception(solver, "java.lang.IllegalStateException", "many" + i));
        }
        CSObj other = exception(solver, "java.lang.Error", "other");
        IndexerBitSet<CSObj> thrown = sets.copyOf(Set.copyOf(many));
        Set<CSObj> expected = Set.copyOf(many);

        PointsToSet one = sets.toPointsToSet(thrown);
        assertEquals(expected, Set.copyOf(one.getObjects()));
        one.addObject(other);
        PointsToSet two = sets.toPointsToSet(thrown);
        assertEquals(expected, Set.copyOf(two.getObjects()));
        two.addObject(other);
        // a set that grows after it was asked for is another set
        thrown.add(other);
        assertEquals(101, sets.toPointsToSet(thrown).size());
        thrown.remove(other);
        assertEquals(expected, Set.copyOf(sets.toPointsToSet(thrown).getObjects()));
        assertEquals(100 + 101, sets.moved());
        assertEquals(2 * 100, sets.copied());
    }

    private static ExceptionSets sets(Solver solver, ExceptionObjIndexer indexer, boolean isSparse) {
        return new ExceptionSets(solver::makePointsToSet, solver.getTypeSystem(), indexer, isSparse);
    }

    private static Type type(Solver solver, String name) {
        return solver.getTypeSystem().getClassType(name);
    }

    private static CSObj exception(Solver solver, String type, String name) {
        Descriptor descriptor = () -> "ExceptionSetsTestObj";
        return solver.getCSManager().getCSObj(solver.getContextSelector().getEmptyContext(),
                solver.getHeapModel().getMockObj(descriptor, name, type(solver, type)));
    }

    private static Solver solver() {
        Keeper.solver = null;
        Tests.testPTA(false, "exception", "ExceptionCircle",
                "plugins:[" + Keeper.class.getName() + "]");
        return assertNotNullSolver();
    }

    private static Solver assertNotNullSolver() {
        assertNotNull(Keeper.solver);
        return Keeper.solver;
    }

    /**
     * Keeps the solver of a finished solve for its managers.
     */
    public static class Keeper implements Plugin {

        private static Solver solver;

        @Override
        public void setSolver(Solver solver) {
            Keeper.solver = solver;
        }
    }
}
