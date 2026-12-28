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

package pascal.taie.analysis.pta;

import org.junit.jupiter.api.Test;
import pascal.taie.World;
import pascal.taie.analysis.Tests;

import java.util.Arrays;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Option {@code reflection-tested-methods} on {@code TestedMethodSites}.
 */
class TestedMethodsTest {

    private static final Set<String> SITES = Set.of("testedAnnotation", "testedName", "testedNameReversed",
            "notAnnotation", "twoReturns", "oneReturnUntested", "either", "otherMethodTested", "oneDefinitionUntested",
            "neighbourTested", "nameOfAnEarlierValue", "parameter", "foundAnnotation", "foundNoAnnotation",
            "foundOnTheNeighbour");

    private static Set<String> edges(String... opts) {
        String[] all = Arrays.copyOf(opts, opts.length + 1);
        all[opts.length] = "reflection-members:true";
        Tests.testPTA(false, "reflsound", "TestedMethodSites", all);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        return pta.getCallGraph().edges()
                .filter(e -> e.getCallee().getDeclaringClass().getName().equals("TestedMethodSites$Target")
                        && !e.getCallee().isConstructor())
                .map(e -> e.getCallSite().getContainer().getName() + " " + e.getCallee().getName())
                .collect(Collectors.toSet());
    }

    private static Set<String> everyTarget() {
        return SITES.stream().flatMap(site -> Stream.of("marked", "other", "plain").map(m -> site + " " + m))
                .collect(Collectors.toSet());
    }

    @Test
    void offCallsEveryMethod() {
        assertEquals(everyTarget(), edges());
    }

    @Test
    void onCallsOnlyTheMethodsThatPassedTheTest() {
        Set<String> expected = everyTarget();
        expected.removeAll(Set.of("testedAnnotation other", "testedAnnotation plain",
                "foundAnnotation other", "foundAnnotation plain",
                "testedName marked", "testedName other",
                "testedNameReversed marked", "testedNameReversed plain"));
        assertEquals(expected, edges("reflection-tested-methods:true"));
    }
}
