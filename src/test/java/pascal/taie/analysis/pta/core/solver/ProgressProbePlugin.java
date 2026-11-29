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

import org.apache.logging.log4j.Level;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.core.Appender;
import org.apache.logging.log4j.core.LogEvent;
import org.apache.logging.log4j.core.LoggerContext;
import org.apache.logging.log4j.core.appender.AbstractAppender;
import org.apache.logging.log4j.core.config.Property;
import pascal.taie.analysis.pta.plugin.Plugin;

import java.util.List;
import java.util.concurrent.CopyOnWriteArrayList;

/**
 * Probe for {@link ProgressLineTest}: bumps the plugin-side progress
 * counters before the solve starts, optionally replaces the progress check
 * of the solver, and records the counters when the solve starts and ends.
 */
public class ProgressProbePlugin implements Plugin {

    /**
     * No replacement of the progress check.
     */
    static final long NO_HOOK = -1;

    /**
     * The progress interval in nanoseconds the probe installs, with a check
     * at every work list entry; {@link #NO_HOOK} keeps the solver's own.
     */
    static volatile long hookIntervalNanos = NO_HOOK;

    static volatile long countersAtStart = -1;

    static volatile long iterations = -1;

    static volatile long csCallEdges = -1;

    static volatile long graphEdges = -1;

    static volatile long progressLines = -1;

    /**
     * The solved call graph's edges, sorted.
     */
    static volatile List<String> callEdges = List.of();

    /**
     * Each context-sensitive variable with its sorted points-to set, sorted.
     */
    static volatile List<String> pointsTo = List.of();

    /**
     * The solver's fan-out time histogram at the end of the solve; null
     * when the solver keeps none.
     */
    static volatile FanOutTimes fanOutTimes;

    /**
     * The new points-to set and call edge events of the solve, unsorted, in
     * the order the solver reports them.
     */
    static volatile List<String> events = List.of();

    private final java.util.ArrayList<String> seen = new java.util.ArrayList<>();

    /**
     * The messages the probe's appender saw at INFO and above during the
     * last solve, in order.
     */
    static final List<String> loggedMessages = new CopyOnWriteArrayList<>();

    /**
     * The solver of the last solve, also when the solve threw before
     * {@link #onFinish}.
     */
    static volatile DefaultSolver lastSolver;

    /**
     * The attached appender, null when none; static so that a test can
     * detach it after a solve that threw before {@link #onFinish}.
     */
    private static Appender appender;

    private Solver solver;

    /**
     * Attaches after the framework configured logging, so the framework's
     * own setup cannot drop it.
     */
    private static void attachAppender() {
        detachAppender();
        appender = new AbstractAppender("ProgressProbe", null, null, true,
                Property.EMPTY_ARRAY) {
            @Override
            public void append(LogEvent event) {
                loggedMessages.add(event.getMessage().getFormattedMessage());
            }
        };
        appender.start();
        LoggerContext context = (LoggerContext) LogManager.getContext(false);
        context.getConfiguration().getRootLogger()
                .addAppender(appender, Level.INFO, null);
        context.updateLoggers();
    }

    /**
     * Removes the appender if one is attached; safe to call again.
     */
    static void detachAppender() {
        if (appender == null) {
            return;
        }
        LoggerContext context = (LoggerContext) LogManager.getContext(false);
        context.getConfiguration().getRootLogger().removeAppender("ProgressProbe");
        context.updateLoggers();
        appender.stop();
        appender = null;
    }

    @Override
    public void onNewPointsToSet(pascal.taie.analysis.pta.core.cs.element.CSVar csVar,
                                 pascal.taie.analysis.pta.pts.PointsToSet pts) {
        seen.add(csVar + " += " + pts.objects().map(Object::toString).toList());
    }

    @Override
    public void onNewCallEdge(pascal.taie.analysis.graph.callgraph.Edge<
            pascal.taie.analysis.pta.core.cs.element.CSCallSite,
            pascal.taie.analysis.pta.core.cs.element.CSMethod> edge) {
        seen.add("edge " + edge);
    }

    static void clear() {
        loggedMessages.clear();
        lastSolver = null;
        events = List.of();
        fanOutTimes = null;
        callEdges = List.of();
        pointsTo = List.of();
        countersAtStart = -1;
        iterations = -1;
        csCallEdges = -1;
        graphEdges = -1;
        progressLines = -1;
    }

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
        lastSolver = (DefaultSolver) solver;
        ProgressCounters counters = solver.getProgressCounters();
        counters.setPendingEntries(7);
        counters.addWave();
        if (hookIntervalNanos != NO_HOOK) {
            ((DefaultSolver) solver).setProgressCheckForTesting(0, hookIntervalNanos);
        }
        attachAppender();
    }

    @Override
    public void onStart() {
        ProgressCounters counters = solver.getProgressCounters();
        countersAtStart = counters.getPendingEntries() + counters.getWaves();
    }

    @Override
    public void onFinish() {
        detachAppender();
        DefaultSolver s = (DefaultSolver) solver;
        iterations = s.getIterations();
        csCallEdges = s.getNumberOfCSCallEdges();
        graphEdges = s.getCallGraph().edges().count();
        progressLines = s.getProgressLines();
        fanOutTimes = s.getFanOutTimes();
        events = List.copyOf(seen);
        callEdges = s.getCallGraph().edges()
                .map(Object::toString)
                .sorted()
                .toList();
        pointsTo = s.getCSManager().getCSVars().stream()
                .filter(v -> v.getPointsToSet() != null)
                .map(v -> v + " -> " + v.getPointsToSet().objects()
                        .map(Object::toString)
                        .sorted()
                        .toList())
                .sorted()
                .toList();
    }
}
