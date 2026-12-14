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
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;

/**
 * Fixture for {@link FieldWriterTableTest}: adds one mock object directly
 * to {@code Holder.f} (twice, the second add brings nothing new) and to
 * {@code Holder.g} of every object of the variable {@code h2} of
 * {@code FieldWriters.main}; at the first phase end it adds a new mock
 * object to {@code h2} (work left pending) and sleeps past the one-second
 * time limit, so that the solve stops after every field write was
 * processed. {@link #mainClass} and {@link #holderClass} name the classes
 * of another fixture.
 */
public class FieldWriterFixturePlugin implements Plugin {

    static final String MAIN_CLASS = "FieldWriters";

    static final String HOLDER_CLASS = "Holder";

    /** The class whose {@code main} has the variable {@code h2}. */
    static volatile String mainClass = MAIN_CLASS;

    /** The class with the fields {@code f} and {@code g}. */
    static volatile String holderClass = HOLDER_CLASS;

    private static final Descriptor PLUGGED = () -> "FieldWriterFixturePlugged";

    private static final Descriptor PENDING = () -> "FieldWriterFixturePending";

    /** How long to sleep, past the one-second time limit. */
    private static final long SLEEP_MILLIS = 1500;

    /**
     * The stack walks of direct adds of the solver's writer and pool origin
     * tables at the first phase end, after every direct add of this fixture.
     */
    static volatile long directWalks = -1;

    private Solver solver;

    private boolean slept;

    private CSVar h2;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        slept = false;
        directWalks = -1;
        h2 = null;
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        if (!"h2".equals(csVar.getVar().getName())
                || !mainClass.equals(csVar.getVar().getMethod()
                .getDeclaringClass().getName())) {
            return;
        }
        h2 = csVar;
        JClass holder = solver.getHierarchy().getClass(holderClass);
        JField f = holder.getDeclaredField("f");
        JField g = holder.getDeclaredField("g");
        Obj plugged = solver.getHeapModel().getMockObj(PLUGGED, "plugged", holder.getType());
        CSManager csManager = solver.getCSManager();
        for (CSObj base : pts) {
            solver.addPointsTo(csManager.getInstanceField(base, f),
                    solver.getContextSelector().getEmptyContext(), plugged);
            solver.addPointsTo(csManager.getInstanceField(base, f),
                    solver.getContextSelector().getEmptyContext(), plugged);
            solver.addPointsTo(csManager.getInstanceField(base, g),
                    solver.getContextSelector().getEmptyContext(), plugged);
        }
    }

    @Override
    public void onPhaseFinish() {
        if (slept || h2 == null) {
            return;
        }
        JClass holder = solver.getHierarchy().getClass(holderClass);
        Obj pending = solver.getHeapModel().getMockObj(PENDING, "pending", holder.getType());
        solver.addPointsTo(h2, solver.getContextSelector().getEmptyContext(), pending);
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
