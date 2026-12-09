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

package pascal.taie.analysis.pta.plugin.reflection;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;

import java.util.ArrayList;
import java.util.List;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;

/**
 * Option {@code reflection-annotation-index} keeps the facts: the call
 * graph events and the final points-to sets of runs with the option equal
 * those of runs without it, under the selectors of the tests and of the
 * client run ({@code 1-mixed} stands in for the consumer's 1-scopeHybrid);
 * in verify mode each lookup also checks its answers, in order and with
 * their repetitions, against the product that the run without the option
 * walks.
 */
class AnnotationLookupTest {

    @AfterEach
    void reset() {
        System.clearProperty(AnnotationLookup.VERIFY_PROPERTY);
    }

    @ParameterizedTest
    @CsvSource({"annotationlookup,AnnoLookup,ci", "annotationlookup,AnnoLookup,1-obj",
            "annotationlookup,AnnoLookup,1-call", "annotationlookup,AnnoLookup,1-mixed",
            "basic,Annotations,ci", "basic,Annotations,1-obj",
            "basic,Annotations,1-call", "basic,Annotations,1-mixed"})
    void theOptionKeepsTheFacts(String dir, String main, String cs) {
        List<String> off = run(dir, main, cs, false);
        assertFalse(off.isEmpty(), "no facts");
        List<String> on = run(dir, main, cs, true);
        assertEquals(String.join("\n", off), String.join("\n", on), "on");
        System.setProperty(AnnotationLookup.VERIFY_PROPERTY, "true");
        List<String> verified = run(dir, main, cs, true);
        assertEquals(String.join("\n", off), String.join("\n", verified), "verified");
    }

    /**
     * The fixture's lookups answer: every annotation type that a receiver
     * class carries and that is among the annotation classes reaches the
     * results in method main, and no other.
     */
    @Test
    void theFixtureLooksUpAnnotations() {
        System.setProperty(AnnotationLookup.VERIFY_PROPERTY, "true");
        for (boolean index : new boolean[]{false, true}) {
            run("annotationlookup", "AnnoLookup", "ci", index);
            PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
            List<String> types = new ArrayList<>();
            for (CSVar v : pta.getCSVars()) {
                if (v.getVar().getMethod().getName().equals("main")) {
                    PointsToSet pts = v.getPointsToSet();
                    if (pts == null) {
                        continue;
                    }
                    pts.forEach(o -> {
                        String type = o.getObject().getType().getName();
                        if ((type.startsWith("Anno") || type.endsWith(".Retention"))
                                && !types.contains(type)) {
                            types.add(type);
                        }
                    });
                }
            }
            types.sort(null);
            assertEquals(List.of("AnnoA", "AnnoB", "AnnoC", "AnnoD", "AnnoX",
                    "java.lang.annotation.Retention"), types, "index=" + index);
        }
    }

    /**
     * @return the call graph events, sorted, then the final points-to sets
     */
    private static List<String> run(String dir, String main, String cs, boolean index) {
        Probe.EVENTS.clear();
        Main.main("-cp", "src/test/resources/pta/" + dir, "-m", main,
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:true;"
                        + "distinguish-string-constants:all;"
                        + "reflection-annotation-index:" + index + ";"
                        + "plugins:[" + Probe.class.getName() + "];");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        List<String> pointsTo = new ArrayList<>();
        for (CSVar v : pta.getCSVars()) {
            PointsToSet pts = v.getPointsToSet();
            pointsTo.add(v + " -> " + (pts == null ? List.of() : pts.objects()
                    .map(Object::toString).sorted().toList()));
        }
        pointsTo.sort(null);
        return Stream.concat(Probe.EVENTS.stream().sorted(), pointsTo.stream()).toList();
    }

    /**
     * Records the new methods and call edges of a run.
     */
    public static class Probe implements Plugin {

        static final List<String> EVENTS = new ArrayList<>();

        @Override
        public void onNewCSMethod(CSMethod csMethod) {
            EVENTS.add("method " + csMethod);
        }

        @Override
        public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
            EVENTS.add("edge " + edge);
        }
    }
}
