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

package pascal.taie.analysis.pta.plugin.natives;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Sets;

import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * {@link FlightRecorderModel} on the library of Java 25, fixture
 * {@code pta/flightrecorder/RecorderEvents}.
 */
class FlightRecorderModelTest {

    private static final String JVM = "jdk.jfr.internal.JVM";

    private static final String REPOSITORY = "jdk.jfr.internal.MetadataRepository";

    private static PointerAnalysisResult pta;

    @BeforeAll
    static void solve() {
        assumeTrue(Runtime.version().feature() >= 25, "the natives are modelled from Java 25 on");
        Main.main("-cp", "src/test/resources/pta/flightrecorder", "-m", "RecorderEvents",
                "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:false;");
        pta = World.get().getResult(PointerAnalysis.ID);
    }

    @Test
    void theTypeOfAnEventClassIsFound() {
        assertEquals(Set.of("jdk.jfr.EventType"), types(parameter("useType")));
        Invoke isEnabled = call(method("<RecorderEvents: void main(java.lang.String[])>"), "isEnabled");
        assertEquals(Set.of(method("<jdk.jfr.EventType: boolean isEnabled()>")),
                pta.getCallGraph().getCalleesOf(isEnabled));
    }

    @Test
    void theConfigurationComesBack() {
        JMethod get = method("<" + JVM + ": java.lang.Object getConfiguration(java.lang.Class)>");
        JMethod set = method("<" + JVM + ": boolean setConfiguration(java.lang.Class,jdk.jfr.internal.event.EventConfiguration)>");
        Set<Obj> given = pta.getPointsToSet(set.getIR().getParam(1));
        assertFalse(given.isEmpty());
        assertEquals(given, pta.getPointsToSet(get.getIR().getReturnVars().iterator().next()));
    }

    @Test
    void everyEventClassIsInTheList() {
        assertEquals(Set.of("jdk.jfr.EventType"), types(parameter("useListed")));
        // read at the native: behind it this solve without contexts mixes the lists
        Invoke add = call(method("<" + JVM + ": java.util.List getAllEventClasses()>"), "add");
        Set<String> classes = pta.getPointsToSet(add.getInvokeExp().getArg(0)).stream()
                .map(Obj::getAllocation)
                .filter(ClassLiteral.class::isInstance)
                .map(literal -> ((ClassLiteral) literal).getTypeValue().getName())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
        assertTrue(classes.containsAll(Set.of("RecorderEvents$Ping", "RecorderEvents$Pong",
                "jdk.internal.event.ThreadSleepEvent")), () -> "classes " + classes);
        assertFalse(classes.contains("jdk.internal.event.Event"), () -> "classes " + classes);
    }

    @Test
    void theCodeBehindTheListIsReached() {
        Invoke next = call(method("<" + REPOSITORY + ": java.util.List getEventConfigurations()>"), "next");
        assertTrue(pta.getCallGraph().getCalleesOf(next)
                .contains(method("<java.util.ArrayList$Itr: java.lang.Object next()>")));
    }

    private static JMethod method(String signature) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getMethod(signature), signature);
    }

    private static Var parameter(String name) {
        return method("<RecorderEvents: void " + name + "(java.lang.Object)>").getIR().getParam(0);
    }

    private static Invoke call(JMethod in, String name) {
        return in.getIR().invokes(false)
                .filter(invoke -> invoke.getMethodRef().getName().equals(name))
                .findFirst().orElseThrow();
    }

    private static Set<String> types(Var variable) {
        return pta.getPointsToSet(variable).stream()
                .map(obj -> obj.getType().getName())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }
}
