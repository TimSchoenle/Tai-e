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
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.plugin.reflection.TestedMethodCopies;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.Type;

import java.util.Arrays;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Option {@code reflection-tested-copies} on {@code TestedMethodCopySites}.
 */
class TestedMethodCopiesTest {

    private static final Set<String> ALL = Set.of("first", "second", "third");

    private static final String[] ON = {"reflection-tested-methods:true", "pfg-transfer-union:true",
            "reflection-tested-copies:true"};

    /**
     * @return the methods of Target that each site calls
     */
    private static Map<String, Set<String>> calls(String... opts) {
        String[] all = Arrays.copyOf(opts, opts.length + 1);
        all[opts.length] = "reflection-members:true";
        Tests.testPTA(false, "reflsound", "TestedMethodCopySites", all);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> calls = new TreeMap<>();
        pta.getCallGraph().edges()
                .filter(e -> e.getCallee().getDeclaringClass().getName().equals("TestedMethodCopySites$Target"))
                .forEach(e -> calls.computeIfAbsent(e.getCallSite().getContainer().getName(), k -> new TreeSet<>())
                        .add(e.getCallee().getName()));
        return calls;
    }

    @Test
    void offEverySiteCallsEveryMethod() {
        Map<String, Set<String>> expected = new TreeMap<>();
        for (String site : Set.of("elseIfFirst", "elseIfSecond", "found", "alsoUntested", "twoNames", "changed", "joined")) {
            expected.put(site, ALL);
        }
        assertEquals(expected, calls("reflection-tested-methods:true", "pfg-transfer-union:true"));
    }

    @Test
    void onACopyAfterANameTestHandsOnOnlyThatName() {
        assertEquals(Map.of("elseIfFirst", Set.of("first"), "elseIfSecond", Set.of("second"),
                "found", Set.of("first"), "alsoUntested", ALL, "twoNames", Set.of("first", "second"),
                "changed", ALL, "joined", ALL), calls(ON));
    }

    /**
     * A {@code Method} object of no known method can be one that passes.
     */
    @Test
    void aMethodObjectOfNoKnownMethodPasses() {
        calls(ON);
        JClass target = World.get().getClassHierarchy().getClass("TestedMethodCopySites$Target");
        Type method = World.get().getTypeSystem().getClassType("java.lang.reflect.Method");
        CSObj[] objs = {object(target.getDeclaredMethod("first"), method, 0),
                object(target.getDeclaredMethod("second"), method, 1), object("unknown", method, 2)};
        PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));
        PointsToSet all = factory.make();
        for (CSObj obj : objs) {
            all.addObject(obj);
        }
        TestedMethodCopies copies = new TestedMethodCopies(factory);
        Transfer first = World.get().getClassHierarchy().getClass("TestedMethodCopySites$ElseIf")
                .getClinit().getIR().stmts()
                .filter(Copy.class::isInstance).map(Copy.class::cast)
                .map(copies::transferOf).filter(Objects::nonNull)
                .findFirst().orElseThrow();
        assertEquals(Set.of(objs[0], objs[2]), first.apply(null, all).getObjects());
    }

    private static CSObj object(Object alloc, Type type, int index) {
        return TestElements.object(new MockObj(() -> "MethodObj", alloc, type, null, false), index);
    }

    @Test
    void needsTheOptionsItsFilterRestsOn() {
        assertThrows(ConfigException.class,
                () -> calls("reflection-tested-copies:true", "pfg-transfer-union:true"));
        assertThrows(ConfigException.class,
                () -> calls("reflection-tested-copies:true", "reflection-tested-methods:true"));
    }
}
