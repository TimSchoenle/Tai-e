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

import org.junit.jupiter.api.Test;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.HiddenClassTestPlugin;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Sets;

import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-hidden-constructors}
 * ({@link HiddenClassConstructors}); fixture {@code reflsound/HiddenCtor},
 * pollution by {@link HiddenClassTestPlugin}.
 */
class HiddenClassConstructorsTest {

    private static final String DIR = "reflsound";

    private static final String MAIN = "HiddenCtor";

    private static final String VICTIM_INIT = "<HiddenCtor$Victim: void <init>()>";

    private static final String VICTIM = "HiddenCtor$Victim";

    private static final Set<String> HIDDEN = Set.of("chained", "withLocals");

    private static final Set<String> KEPT = Set.of("fromIn", "twoDefinitions", "hiddenLast", "fromParameter");

    @Test
    void offConstructsTheVictimAtEverySite() {
        PointerAnalysisResult pta = run(false);
        Set<String> callers = victimCallers(pta);
        assertTrue(callers.containsAll(HIDDEN) && callers.containsAll(KEPT), callers.toString());
        for (String m : HIDDEN) {
            assertEquals(Set.of(VICTIM), returned(pta, m), m);
        }
    }

    @Test
    void onDropsOnlyTheHiddenClassSites() {
        PointerAnalysisResult pta = run(true);
        assertEquals(KEPT, victimCallers(pta));
        for (String m : HIDDEN) {
            assertEquals(Set.of(), returned(pta, m), m);
        }
        for (String m : KEPT) {
            assertEquals(Set.of(VICTIM), returned(pta, m), m);
        }
    }

    @Test
    void onRemovesNoOtherEdge() {
        Set<String> off = edges(run(false));
        Set<String> on = edges(run(true));
        assertTrue(off.containsAll(on), on.toString());
        Set<String> removed = Sets.newOrderedSet();
        removed.addAll(off);
        removed.removeAll(on);
        assertEquals(HIDDEN, removed.stream()
                .peek(e -> assertTrue(e.endsWith(" -> " + VICTIM_INIT), e))
                .map(e -> e.substring(e.indexOf(' ') + 1, e.indexOf('(')))
                .collect(Collectors.toSet()), removed.toString());
    }

    private static PointerAnalysisResult run(boolean on) {
        Tests.testPTA(false, DIR, MAIN,
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-hidden-constructors:" + on,
                "plugins:[" + HiddenClassTestPlugin.class.getName() + "]");
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return the names of the fixture methods with a call edge into Victim's constructor
     */
    private static Set<String> victimCallers(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .filter(e -> e.getCallee().getSignature().equals(VICTIM_INIT))
                .map(e -> e.getCallSite().getContainer().getName())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static Set<String> returned(PointerAnalysisResult pta, String name) {
        JMethod m = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN), MAIN)
                .getDeclaredMethods().stream()
                .filter(x -> x.getName().equals(name))
                .findFirst().orElseThrow();
        return m.getIR().getReturnVars().stream()
                .flatMap(v -> pta.getPointsToSet(v).stream())
                .map(Obj::getType)
                .map(Object::toString)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(HiddenClassConstructorsTest::edge)
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    /** "HiddenCtor name(params) index -> callee" for a fixture caller; the full signature otherwise. */
    private static String edge(Edge<Invoke, JMethod> edge) {
        JMethod caller = edge.getCallSite().getContainer();
        String c = caller.getDeclaringClass().getName().equals(MAIN)
                ? MAIN + " " + caller.getName() + "(" + caller.getParamCount() + ")"
                : caller.getSignature();
        return c + " " + edge.getCallSite().getIndex() + " -> " + edge.getCallee().getSignature();
    }
}
