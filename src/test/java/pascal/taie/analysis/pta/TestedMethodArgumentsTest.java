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
import pascal.taie.config.ConfigException;

import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-tested-arguments} on
 * {@code TestedMethodArgumentSites}.
 */
class TestedMethodArgumentsTest {

    private static final String MAIN = "TestedMethodArgumentSites";

    private static final Set<String> ALL = Set.of("first", "second", "third");

    private static final String[] ON = {"reflection-tested-methods:true", "pfg-transfer-union:true",
            "reflection-tested-arguments:true"};

    /**
     * What stays wide: no test stands before the call, or one that the rule
     * does not read.
     */
    private static final Set<String> WIDE = Set.of("callAfter", "callIsNull", "callOther", "callChanged",
            "callJoined", "callElsewhere", "callFiltered", "callCollected");

    /**
     * @return the methods of Target that each caller calls
     */
    private static Map<String, Set<String>> calls(String... opts) {
        String[] all = Arrays.copyOf(opts, opts.length + 2);
        all[opts.length] = "reflection-members:true";
        // the bodies of the list and the stream
        all[opts.length + 1] = "only-app:false";
        Tests.testPTA(false, "reflsound", MAIN, all);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> calls = new TreeMap<>();
        pta.getCallGraph().edges()
                .filter(e -> e.getCallee().getDeclaringClass().getName().equals(MAIN + "$Target"))
                .filter(e -> e.getCallSite().getContainer().getDeclaringClass().getName().equals(MAIN))
                .forEach(e -> calls.computeIfAbsent(e.getCallSite().getContainer().getName(), k -> new TreeSet<>())
                        .add(e.getCallee().getName()));
        return calls;
    }

    @Test
    void offEverySiteCallsEveryMethod() {
        Map<String, Set<String>> expected = new TreeMap<>();
        WIDE.forEach(site -> expected.put(site, ALL));
        List.of("callNotNull", "callPresent", "callNamed", "callTwo").forEach(site -> expected.put(site, ALL));
        assertEquals(expected, calls("reflection-tested-methods:true", "pfg-transfer-union:true"));
    }

    @Test
    void onATestedArgumentHandsOnOnlyMethodsThatPass() {
        Map<String, Set<String>> expected = new TreeMap<>();
        WIDE.forEach(site -> expected.put(site, ALL));
        expected.put("callNotNull", Set.of("first"));
        expected.put("callPresent", Set.of("second"));
        expected.put("callNamed", Set.of("third"));
        expected.put("callTwo", Set.of("first"));
        assertEquals(expected, calls(ON));
    }

    /**
     * A flow is named by the class of its filter: no argument has that of a copy.
     */
    @Test
    void theFilterOfAnArgumentIsAClassOfItsOwn() {
        calls(ON);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<String> filters = new TreeSet<>();
        pta.getCSVars().forEach(var -> var.getOutEdges().forEach(edge ->
                edge.getTransfers().forEach(one -> filters.add(one.getClass().getName()))));
        String rules = "pascal.taie.analysis.pta.plugin.reflection.";
        assertTrue(filters.contains(rules + "TestedMethodArguments$Filter"), filters::toString);
        assertFalse(filters.contains(rules + "TestedMethodCopies$Filter"), filters::toString);
    }

    /**
     * Without the bodies of the library, so not for the sites that use a list
     * or a stream.
     */
    @Test
    void noOrderChangesTheResult() {
        assertEquals(List.of(), OrderShuffleTest.compare("reflsound", MAIN,
                "cs:1-obj;implicit-entries:false;only-app:true;reflection-inference:string-constant;"
                        + "reflection-members:true;" + String.join(";", ON)));
    }

    @Test
    void noOrderChangesTheCallsWithTheBodiesOfTheLibrary() {
        Map<String, Set<String>> own = calls(ON);
        for (int[] order : OrderShuffleTest.ORDERS) {
            System.setProperty("spd.order.seed", Integer.toString(order[0]));
            System.setProperty("spd.order.hashes", Integer.toString(order[1]));
            try {
                assertEquals(own, calls(ON), "seed " + order[0]);
            } finally {
                System.clearProperty("spd.order.seed");
                System.clearProperty("spd.order.hashes");
            }
        }
    }

    @Test
    void needsTheOptionsItsFilterRestsOn() {
        assertThrows(ConfigException.class,
                () -> calls("reflection-tested-arguments:true", "pfg-transfer-union:true"));
        assertThrows(ConfigException.class,
                () -> calls("reflection-tested-arguments:true", "reflection-tested-methods:true"));
    }
}
