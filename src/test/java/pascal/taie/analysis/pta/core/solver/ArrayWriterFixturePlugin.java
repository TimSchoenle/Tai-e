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

import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;

import java.util.ArrayList;
import java.util.List;

/**
 * Fixture for {@link ArrayWriterTableTest}: adds one mock object directly
 * to the elements of every array of the variable {@code listed} of
 * {@code ArrayWriters.main} (twice, the second add brings nothing new); at
 * the first phase end it adds that object again (the arrays hold it by
 * then, so it brings nothing new) and a new mock object to the variable
 * {@code a} (work left pending), and sleeps past the one-second time limit, so that
 * the solve stops after every array write was processed.
 */
public class ArrayWriterFixturePlugin implements Plugin {

    private static final String MAIN_CLASS = "ArrayWriters";

    private static final Descriptor PLUGGED = () -> "ArrayWriterFixturePlugged";

    private static final Descriptor PENDING = () -> "ArrayWriterFixturePending";

    /** How long to sleep, past the one-second time limit. */
    private static final long SLEEP_MILLIS = 1500;

    /**
     * The stack walks of direct adds of the solver's writer and pool origin
     * tables at the first phase end, after every direct add of this fixture.
     */
    static volatile long directWalks = -1;

    private Solver solver;

    private boolean slept;

    private CSVar a;

    /** The arrays of the variable {@code listed}. */
    private final List<CSObj> listed = new ArrayList<>();

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        slept = false;
        directWalks = -1;
        a = null;
        listed.clear();
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        if (!MAIN_CLASS.equals(csVar.getVar().getMethod().getDeclaringClass().getName())) {
            return;
        }
        String name = csVar.getVar().getName();
        if ("a".equals(name)) {
            a = csVar;
        } else if ("listed".equals(name)) {
            Obj plugged = plugged();
            CSManager csManager = solver.getCSManager();
            for (CSObj array : pts) {
                listed.add(array);
                for (int i = 0; i < 2; ++i) {
                    solver.addPointsTo(csManager.getArrayIndex(array),
                            solver.getContextSelector().getEmptyContext(), plugged);
                }
            }
        }
    }

    private Obj plugged() {
        return solver.getHeapModel().getMockObj(PLUGGED, "plugged",
                solver.getTypeSystem().getClassType(MAIN_CLASS));
    }

    @Override
    public void onPhaseFinish() {
        if (slept || a == null) {
            return;
        }
        Obj pending = solver.getHeapModel().getMockObj(PENDING, "pending",
                solver.getTypeSystem().getClassType(MAIN_CLASS));
        solver.addPointsTo(a, solver.getContextSelector().getEmptyContext(), pending);
        // the arrays hold the mock object by now: it counts for no origin
        for (CSObj array : listed) {
            solver.addPointsTo(solver.getCSManager().getArrayIndex(array),
                    solver.getContextSelector().getEmptyContext(), plugged());
        }
        directWalks = ((DefaultSolver) solver).directOriginWalksForTesting();
        try {
            Thread.sleep(SLEEP_MILLIS);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new IllegalStateException("interrupted before the time limit", e);
        }
        slept = true;
    }
}
