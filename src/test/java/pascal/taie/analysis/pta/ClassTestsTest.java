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
import pascal.taie.analysis.pta.core.heap.AllocationSiteBasedModel;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.cs.element.TestElements;
import pascal.taie.analysis.pta.core.heap.MergedObj;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.plugin.reflection.TestedClasses;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;

import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code class-tests}, the stores, on {@code ClassTestSites}.
 */
class ClassTestsTest {

    private static final String SITES = "ClassTestSites";

    private static final Set<String> ALL = Set.of("Mark", "Face", "Plain");

    private static final Set<String> MARK = Set.of("Mark");

    private static final String[] ON = {"pfg-transfer-union:true", "class-tests:true"};

    /**
     * What the fields hold that not every class reaches.
     */
    private static final Map<String, Set<String>> FILTERED = Map.ofEntries(
            Map.entry("ThrowsUnless", MARK), Map.entry("ThrowsUnlessBoth", MARK),
            Map.entry("inBranch", MARK), Map.entry("asInterface", Set.of("Mark", "Face")),
            Map.entry("asBoth", MARK), Map.entry("inStatic", MARK), Map.entry("ofLocal", MARK),
            Map.entry("inLoop", MARK), Map.entry("afterCheck", MARK),
            Map.entry("afterConstructor", MARK), Map.entry("afterPrivate", MARK),
            Map.entry("afterNested", MARK));

    /**
     * The fields of the fixture whose name begins with {@code all}.
     */
    private static final int UNFILTERED = 17;

    /**
     * @return the classes that each field of the fixture holds, over all
     * objects of its class
     */
    private static Map<String, Set<String>> classes(String... opts) {
        Tests.testPTA(false, "reflsound", SITES, opts);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> classes = Maps.newMap();
        pta.getInstanceFields().forEach(f -> f.objects().forEach(o ->
                add(classes, f.getField(), o.getObject())));
        pta.getStaticFields().forEach(f -> f.objects().forEach(o ->
                add(classes, f.getField(), o.getObject())));
        return classes;
    }

    private static void add(Map<String, Set<String>> classes, JField field, Obj held) {
        String owner = field.getDeclaringClass().getName();
        if (owner.startsWith(SITES) && field.getType().getName().equals("java.lang.Class")) {
            String name = field.getName().equals("field")
                    ? owner.substring(SITES.length() + 1) : field.getName();
            classes.computeIfAbsent(name, n -> new TreeSet<>()).add(nameOf(held));
        }
    }

    private static String nameOf(Obj obj) {
        String name = obj.getAllocation() instanceof ClassLiteral literal
                ? literal.getTypeValue().getName() : obj.toString();
        return name.substring(name.indexOf('$') + 1);
    }

    @Test
    void offEveryClassReachesEveryField() {
        Map<String, Set<String>> classes = classes("pfg-transfer-union:true");
        assertEquals(FILTERED.size() + UNFILTERED, classes.size(), classes::toString);
        classes.forEach((field, held) -> assertEquals(ALL, held, field));
    }

    @Test
    void onOnlyTheTestedStoresAreFiltered() {
        Map<String, Set<String>> classes = classes(ON);
        assertEquals(FILTERED.size() + UNFILTERED, classes.size(), classes::toString);
        classes.forEach((field, held) ->
                assertEquals(FILTERED.getOrDefault(field, ALL), held, field));
    }

    /**
     * The test {@code Marker.class.isAssignableFrom(c)}, at stores and at the
     * arguments of calls (fixture {@code AssignableTestSites}).
     */
    @Test
    void onOnlyAssignableClassesAreHandedOn() {
        Set<String> all = Set.of("Marked", "Base", "Sub", "Plain", "Face", "Marker", "Marked[]", "java.lang.Object", "java.lang.reflect.Proxy");
        Set<String> some = Set.of("Marked", "Base", "Sub", "Face", "Marker", "java.lang.Object", "java.lang.reflect.Proxy");
        for (String[] opts : new String[][]{{"pfg-transfer-union:true"}, ON}) {
            Tests.testPTA(false, "reflsound", "AssignableTestSites", opts);
            Map<String, Set<String>> held = Maps.newMap();
            PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
            pta.getStaticFields().forEach(f -> f.objects().forEach(o -> {
                String field = f.getField().getName();
                if (field.equals("lonely") || field.equals("anArrayToo") || field.startsWith("some") || field.startsWith("all")) {
                    held.computeIfAbsent(field, n -> new TreeSet<>()).add(nameOf(o.getObject()));
                }
            }));
            assertEquals(21, held.size(), held::toString);
            // every array is Cloneable
            Set<String> cloneable = held.remove("anArrayToo");
            assertEquals(opts == ON ? Set.of("Marked[]", "Face", "Marker", "java.lang.Object",
                    "java.lang.reflect.Proxy") : all, cloneable);
            assertTrue(typesIn(pta, "madeBefore").containsAll(Set.of("Marked", "Base", "Sub", "Plain")));
            assertEquals(opts != ON, typesIn(pta, "made").contains("Plain"));
            assertTrue(typesIn(pta, "made").containsAll(Set.of("Marked", "Base", "Sub")));
            // a class made at run time can come into the world after the question
            Set<String> lonely = held.remove("lonely");
            assertEquals(opts == ON ? Set.of("Face", "Marker", "java.lang.Object", "java.lang.reflect.Proxy") : all, lonely);
            held.forEach((field, classes) ->
                    assertEquals(opts == ON && field.startsWith("some") ? some : all, classes, field));
        }
    }

    private static Set<String> typesIn(PointerAnalysisResult pta, String field) {
        Set<String> types = new TreeSet<>();
        pta.getStaticFields().stream().filter(f -> f.getField().getName().equals(field))
                .forEach(f -> f.objects().forEach(o -> {
                    String name = o.getObject().getType().getName();
                    types.add(name.substring(name.indexOf('$') + 1));
                }));
        return types;
    }

    /**
     * What stands for no single class of the world passes.
     */
    @Test
    void anUnknownClassPasses() {
        classes(ON);
        TypeSystem types = World.get().getTypeSystem();
        Type type = types.getClassType("java.lang.Class");
        CSObj[] objs = {
                object(literal(SITES + "$Mark"), type, 0),
                object("unknown class", type, 1),
                object("null", types.getClassType("java.lang.Object"), 2),
                object(literal("not.in.the.World"), type, 3),
                object(ClassLiteral.get(types.getArrayType(types.getClassType("not.in.the.World"), 1)), type, 4),
                object(literal(SITES + "$Plain"), type, 5),
                object(ClassLiteral.get(types.getArrayType(types.getClassType(SITES + "$Mark"), 1)), type, 6),
                object(literal("java.lang.Object"), type, 7)};
        PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));
        HeapModel heap = new AllocationSiteBasedModel(new AnalysisOptions(Map.of(
                "distinguish-string-constants", "all", "merge-string-objects", false,
                "merge-string-builders", false, "merge-exception-objects", false)));
        Transfer filter = new TestedClasses(factory, obj -> TestElements.object(obj, objs.length), heap, false)
                .transferOf(storeOf("inBranch"));
        assertNotNull(filter);
        for (int i = 0; i < objs.length; ++i) {
            Set<CSObj> held = filter.apply(null, factory.make(objs[i])).getObjects();
            if (i < 3) {
                assertEquals(Set.of(objs[i]), held, objs[i]::toString);
            } else {
                assertEquals(i == 3 ? Set.of("unknown annotation type") : Set.of(), held.stream()
                        .map(o -> o.getObject().getAllocation()).collect(Collectors.toSet()), objs[i]::toString);
            }
        }
        filter = new TestedClasses(factory, obj -> TestElements.object(obj, objs.length), heap, false)
                .transferOf(storeOf("asInterface"));
        assertNotNull(filter);
        assertEquals(Set.of(objs[3]), filter.apply(null, factory.make(objs[3])).getObjects());
    }

    private static StoreField storeOf(String site) {
        JClass sites = Objects.requireNonNull(World.get().getClassHierarchy().getClass(SITES));
        return Objects.requireNonNull(sites.getDeclaredMethod(site)).getIR().stmts()
                .filter(StoreField.class::isInstance).map(StoreField.class::cast)
                .findFirst().orElseThrow();
    }

    private static ClassLiteral literal(String name) {
        return ClassLiteral.get(World.get().getTypeSystem().getClassType(name));
    }

    private static CSObj object(Object alloc, Type type, int index) {
        return TestElements.object(new MockObj(() -> "ClassObj", alloc, type, null, false), index);
    }

    private static final String KINDS = "ClassKindSites";

    private static final String[] ON_WITH_KINDS = {"pfg-transfer-union:true", "class-tests:true", "class-tests-kinds:true"};

    private static final Set<String> KIND_CLASSES = Set.of("Color", "Shape", "Shape$1", "Worn", "Face", "Mark", "Plain",
            "Plain[]", "Color[]", "int[]", "int", "void", "java.io.Serializable", "java.lang.Object");

    /**
     * What a field holds of {@link #KIND_CLASSES}, by the first word of its
     * name. The literals of the supertypes of an enum and of an array pass.
     */
    private static final Map<String, Set<String>> OF_KIND = Map.of(
            "enums", Set.of("Color", "Shape", "Worn", "java.io.Serializable", "java.lang.Object"),
            "arrays", Set.of("Plain[]", "Color[]", "int[]", "java.io.Serializable", "java.lang.Object"),
            "primitives", Set.of("int", "void"));

    private static Map<String, Set<String>> kinds(String... opts) {
        // the class initializer of Integer makes the class of int
        String[] all = Arrays.copyOf(opts, opts.length + 2);
        all[opts.length] = "only-app:false";
        all[opts.length + 1] = "reflection-inference:string-constant";
        Tests.testPTA(false, "reflsound", KINDS, all);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> held = Maps.newMap();
        pta.getStaticFields().stream()
                .filter(f -> f.getField().getDeclaringClass().getName().equals(KINDS))
                .filter(f -> f.getField().getType().getName().equals("java.lang.Class"))
                .forEach(f -> f.objects().forEach(o -> held.computeIfAbsent(
                        f.getField().getName(), n -> new TreeSet<>()).add(nameOf(o.getObject()))));
        assertEquals(17, held.size(), held::toString);
        return held;
    }

    @Test
    void withoutTheKindsEveryClassReachesEveryField() {
        kinds(ON).forEach((field, held) -> assertEquals(KIND_CLASSES, held, field));
        assertTrue(kindDecisions().isEmpty());
    }

    @Test
    void theKindsFilterOnlyWhatStandsBehindThem() {
        kinds(ON_WITH_KINDS).forEach((field, held) -> assertEquals(
                OF_KIND.getOrDefault(field.replaceAll("[A-Z].*", ""), KIND_CLASSES), held, field));
        // seven stores and one argument of the fixture
        Set<String> told = kindDecisions().stream()
                .map(one -> one.place() == null ? one.answer() : one.place().getContainer() + ": " + one.answer())
                .filter(text -> text.contains("<" + KINDS + ":")).collect(Collectors.toSet());
        assertEquals(8, told.size(), told::toString);
        assertEquals(1, told.stream().filter(text -> !text.startsWith("store ")).count(), told::toString);
    }

    private static Set<Decisions.Decision> kindDecisions() {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<Decisions.Decision> all = pta.hasResult(Decisions.KEY) ? pta.getResult(Decisions.KEY) : Set.of();
        return all.stream().filter(one -> one.kind().equals("class-test")).collect(Collectors.toSet());
    }

    /**
     * What stands for no single class of the world passes each of the three
     * tests, a class that fails does not.
     */
    @Test
    void whatIsNoKnownClassPassesTheKinds() {
        kinds(ON_WITH_KINDS);
        TypeSystem types = World.get().getTypeSystem();
        Type type = types.getClassType("java.lang.Class");
        MergedObj merged = new MergedObj(type, "<Merged classes>");
        merged.addRepresentedObj(new MockObj(() -> "ClassObj", literal(KINDS + "$Plain"), type, null, false));
        CSObj[] objs = {
                object("unknown class", type, 0),
                object("null", types.getClassType("java.lang.Object"), 1),
                TestElements.object(new MockObj(() -> "ClassNotGivenObj", "a call", type, null, false), 2),
                TestElements.object(new MockObj(() -> "Placeholder", List.of("members"), type, null, false), 3),
                TestElements.object(merged, 4),
                object(literal("not.in.the.World"), type, 5),
                object(literal(KINDS + "$Plain"), type, 6)};
        PointsToSetFactory factory = new PointsToSetFactory(TestElements.indexer(objs));
        HeapModel heap = new AllocationSiteBasedModel(new AnalysisOptions(Map.of(
                "distinguish-string-constants", "all", "merge-string-objects", false,
                "merge-string-builders", false, "merge-exception-objects", false)));
        TestedClasses tested = new TestedClasses(factory, obj -> TestElements.object(obj, objs.length), heap, true);
        JClass sites = Objects.requireNonNull(World.get().getClassHierarchy().getClass(KINDS));
        for (String site : List.of("enumsInBranch", "arraysInBranch", "primitivesInBranch")) {
            Transfer filter = tested.transferOf(Objects.requireNonNull(sites.getDeclaredMethod(site)).getIR().stmts()
                    .filter(StoreField.class::isInstance).map(StoreField.class::cast).findFirst().orElseThrow());
            assertNotNull(filter, site);
            for (CSObj obj : objs) {
                assertEquals(obj == objs[6] ? Set.of() : Set.of(obj),
                        filter.apply(null, factory.make(obj)).getObjects(), site + " " + obj);
            }
        }
    }

    @Test
    void theKindsNeedTheClassTests() {
        ConfigException e = assertThrows(ConfigException.class,
                () -> kinds("pfg-transfer-union:true", "class-tests-kinds:true"));
        assertTrue(e.getMessage().contains("class-tests-kinds needs class-tests"), e.getMessage());
    }

    @Test
    void needsTheTransferUnion() {
        ConfigException e = assertThrows(ConfigException.class, () -> classes("class-tests:true"));
        assertTrue(e.getMessage().contains("needs pfg-transfer-union"), e.getMessage());
    }
}
