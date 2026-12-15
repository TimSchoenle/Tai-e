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
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.plugin.reflection.CheckedClassArguments;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;

import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code class-checker-arguments} on {@code ClassCheckerSites}.
 */
class CheckedClassArgumentsTest {

    private static final String SITES = "ClassCheckerSites";

    private static final Set<String> ALL = Set.of("A", "B", "C");

    private static final String[] ON = {"pfg-transfer-union:true", "class-checker-arguments:true"};

    /**
     * @return the classes that reach the parameter of each sink and checker
     */
    private static Map<String, Set<String>> classes(String... opts) {
        Tests.testPTA(false, "reflsound", SITES, opts);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> classes = Maps.newMap();
        for (String name : List.of(SITES, SITES + "$FirstSink", SITES + "$SecondSink")) {
            for (JMethod method : clazz(name).getDeclaredMethods()) {
                if (method.getName().matches("(sink|check|take)[A-Z]?.*") && method.getParamCount() > 0
                        && !method.getName().equals("checked")) {
                    Var param = method.getIR().getParam(method.getParamCount() - 1);
                    String key = name.equals(SITES) ? method.getName() : name.substring(SITES.length() + 1);
                    classes.put(key, pta.getPointsToSet(param).stream().map(CheckedClassArgumentsTest::nameOf)
                            .collect(Collectors.toSet()));
                }
            }
        }
        return classes;
    }

    private static String nameOf(Obj obj) {
        String name = obj.getAllocation() instanceof ClassLiteral literal
                ? literal.getTypeValue().getName() : obj.toString();
        return name.substring(name.indexOf('$') + 1);
    }

    private static JClass clazz(String name) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getClass(name));
    }

    @Test
    void offEveryClassReachesEverySinkAndChecker() {
        Map<String, Set<String>> classes = classes("pfg-transfer-union:true");
        assertEquals(32, classes.size());
        classes.forEach((method, reaching) -> assertEquals(ALL, reaching, method));
    }

    @Test
    void onOnlyTheCheckedArgumentsAreFiltered() {
        assertEquals(filtered(), classes(ON));
    }

    private static Map<String, Set<String>> filtered() {
        Map<String, Set<String>> expected = Maps.newMap();
        expected.putAll(classes("pfg-transfer-union:true"));
        Set<String> first = Set.of("A");
        Set<String> both = Set.of("A", "B");
        expected.putAll(Map.of("sinkChecked", both, "sinkByReturn", first, "sinkPrivate", first, "sinkReturned", both,
                "sinkLater", both, "FirstSink", both, "SecondSink", both));
        return expected;
    }

    /**
     * The relays of a call hub pass the filtered argument too.
     */
    @Test
    void theResultIsTheSameWithCallHubs() {
        assertEquals(filtered(), classes(with("call-hubs:true")));
    }

    /**
     * A callee that returns its parameter hands on the filtered argument.
     */
    @Test
    void theResultIsTheSameWhenIdentitiesArePassedThrough() {
        Map<String, Set<String>> filtered = filtered();
        assertEquals(filtered, classes(with("identity-call-passthrough:exact")));
        assertEquals(filtered, classes(with("identity-call-passthrough:regular")));
        assertEquals(filtered, classes(with("identity-call-passthrough:regular", "call-hubs:true")));
    }

    private static String[] with(String... more) {
        String[] all = Arrays.copyOf(ON, ON.length + more.length);
        System.arraycopy(more, 0, all, ON.length, more.length);
        return all;
    }

    /**
     * A {@code Class} object of no known class can be each class that passes.
     */
    @Test
    void aClassObjectOfNoKnownClassBecomesEveryClassThatPasses() {
        classes(ON);
        Type type = World.get().getTypeSystem().getClassType("java.lang.Class");
        ClassLiteral[] literals = {literal("A"), literal("B"), literal("C")};
        CSObj[] objs = {object(literals[0], type, 0), object(literals[1], type, 1),
                object(literals[2], type, 2), object("unknown class", type, 3),
                object(literal("Base"), type, 4),
                object("null", World.get().getTypeSystem().getClassType("java.lang.Object"), 5),
                object(ClassLiteral.get(World.get().getTypeSystem().getClassType("not.in.the.World")),
                        type, 6)};
        PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));
        CheckedClassArguments arguments = new CheckedClassArguments(factory, World.get().getTypeSystem(),
                l -> objs[Arrays.asList(literals).indexOf(l)]);
        Transfer filter = filterOfSink(arguments, "checked");
        assertNotNull(filter);
        assertEquals(Set.of(objs[0], objs[1]), filter.apply(null, factory.make(objs[3])).getObjects());
        assertEquals(Set.of(objs[1]), filter.apply(null, factory.make(objs[1])).getObjects());
        assertTrue(filter.apply(null, factory.make(objs[2])).isEmpty());
        // getClass() of an object known as a Base: it can be an A
        assertEquals(Set.of(objs[0]), filter.apply(null, factory.make(objs[4])).getObjects());
        assertEquals(Set.of(objs[5]), filter.apply(null, factory.make(objs[5])).getObjects());
        // a class that is not in the world: its subtypes are not known
        assertEquals(Set.of(objs[0], objs[1]), filter.apply(null, factory.make(objs[6])).getObjects());
        PointsToSet none = factory.make();
        assertTrue(filter.apply(null, none).isEmpty());
        assertNull(filterOfSink(arguments, "joined"));
    }

    private static Transfer filterOfSink(CheckedClassArguments arguments, String site) {
        Invoke sink = clazz(SITES).getDeclaredMethod(site).getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().startsWith("sink")).findFirst().orElseThrow();
        Transfer[] filters = arguments.of(sink);
        return filters == null ? null : filters[0];
    }

    private static ClassLiteral literal(String name) {
        return ClassLiteral.get(clazz(SITES + "$" + name).getType());
    }

    private static CSObj object(Object alloc, Type type, int index) {
        return TestElements.object(new MockObj(() -> "ClassObj", alloc, type, null, false), index);
    }

    private static void refused(String why, String... opts) {
        ConfigException e = assertThrows(ConfigException.class, () -> classes(opts));
        assertTrue(e.getMessage().contains(why), e.getMessage());
    }

    @Test
    void needsTheTransferUnion() {
        refused("needs pfg-transfer-union", "class-checker-arguments:true");
    }

    @Test
    void isRefusedWithTaintAnalysis() {
        refused("does not work with taint analysis", with("taint-config:none.yml"));
    }
}
