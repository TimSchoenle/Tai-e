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

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.ConfigException;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.Modifier;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-getters-model-return} ({@link GetterReturnHold},
 * fixture {@code reflsound/GetterReturns}, JDK body of {@code java.lang.Class}
 * analysed): a getter call whose receivers are all modelled completely gets
 * the model's member array only; any other receiver keeps the body's
 * return. Off, every result also holds the body's shared array, into which
 * the fixture stores a Method of another class.
 */
class GetterReturnHoldTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String MAIN = "GetterReturns";

    private static final String MODEL_ARRAY = "ReflectionMetaObjArray";

    private static final String COPY_METHODS =
            "<java.lang.Class: java.lang.reflect.Method[] copyMethods(java.lang.reflect.Method[])>";

    private static final String[] FIELDS = {
            "constant", "declaredFields", "unknown", "primitive", "array", "direct", "taken", "both", "mixed",
            "marked", "markedOrNot", "asked", "askedBefore"};

    /** Per result field: whether it holds an object other than a model array. */
    private static final Map<String, Boolean> BODY_ON = Maps.newMap();

    private static final Map<String, Boolean> BODY_OFF = Maps.newMap();

    /** Per result field: the declaring classes of its elements' members. */
    private static final Map<String, Set<String>> OWNERS_ON = Maps.newMap();

    private static final Map<String, Set<String>> OWNERS_OFF = Maps.newMap();

    private static final Map<String, Set<String>> MEMBERS_ON = Maps.newMap();

    private static final Map<String, Set<String>> MEMBERS_OFF = Maps.newMap();

    private static boolean copyMethodsReachedOn;

    @BeforeAll
    static void analyse() {
        PointerAnalysisResult off = run("reflection-getters-model-return:false");
        record(off, BODY_OFF, OWNERS_OFF, MEMBERS_OFF);
        PointerAnalysisResult on = run("reflection-getters-model-return:true");
        record(on, BODY_ON, OWNERS_ON, MEMBERS_ON);
        copyMethodsReachedOn = on.getCallGraph().reachableMethods()
                .anyMatch(m -> m.getSignature().equals(COPY_METHODS));
    }

    private static PointerAnalysisResult run(String extra) {
        String options = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true", extra);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "-a", PointerAnalysis.ID + "=" + options});
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static void record(PointerAnalysisResult pta, Map<String, Boolean> body,
                               Map<String, Set<String>> owners, Map<String, Set<String>> members) {
        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN));
        for (String name : FIELDS) {
            Set<Obj> arrays = pta.getPointsToSet(Objects.requireNonNull(main.getDeclaredField(name)));
            assertFalse(arrays.isEmpty(), name);
            body.put(name, arrays.stream().anyMatch(obj -> !isModelArray(obj)));
            Set<ClassMember> elements = pta.getArrayIndexes().stream()
                    .filter(index -> arrays.contains(index.getArray().getObject()))
                    .flatMap(GetterReturnHoldTest::objects)
                    .map(CSObj::getObject)
                    .map(Obj::getAllocation)
                    .filter(ClassMember.class::isInstance)
                    .map(ClassMember.class::cast)
                    .collect(Collectors.toSet());
            owners.put(name, elements.stream().map(m -> m.getDeclaringClass().getName())
                    .collect(Collectors.toCollection(Sets::newSet)));
            members.put(name, elements.stream().map(m -> m.getDeclaringClass().getName() + "." + m.getName())
                    .collect(Collectors.toCollection(Sets::newSet)));
        }
    }

    private static boolean isModelArray(Obj obj) {
        return obj instanceof MockObj mock && mock.getDescriptor().string().equals(MODEL_ARRAY);
    }

    /**
     * The objects of an array index; an index the solver never gave a set
     * (null) holds nothing.
     */
    private static Stream<CSObj> objects(ArrayIndex index) {
        PointsToSet pts = index.getPointsToSet();
        return pts == null ? Stream.empty() : pts.objects();
    }

    @Test
    void offTheBodyArrayCarriesAnotherClassesMethod() {
        assertTrue(BODY_OFF.get("constant"), BODY_OFF::toString);
        assertTrue(MEMBERS_OFF.get("constant").contains("GrBar.bar"), MEMBERS_OFF::toString);
    }

    @Test
    void aConstantReceiverGetsOnlyItsMembers() {
        assertFalse(BODY_ON.get("constant"), BODY_ON::toString);
        assertEquals(Set.of("GrBaz", "java.lang.Object"), OWNERS_ON.get("constant"), OWNERS_ON::toString);
        assertTrue(MEMBERS_ON.get("constant").contains("GrBaz.baz"), MEMBERS_ON::toString);
        assertFalse(BODY_ON.get("declaredFields"), BODY_ON::toString);
        assertEquals(Set.of("GrBaz.count"), MEMBERS_ON.get("declaredFields"), MEMBERS_ON::toString);
    }

    @Test
    void anArrayClassGetsObjectsMethodsOnly() {
        assertFalse(BODY_ON.get("array"), BODY_ON::toString);
        assertEquals(Set.of("java.lang.Object"), OWNERS_ON.get("array"), OWNERS_ON::toString);
    }

    @Test
    void anInterfaceConstantGetsOnlyItsMembers() {
        assertFalse(BODY_ON.get("direct"), BODY_ON::toString);
        assertTrue(MEMBERS_ON.get("direct").contains("GrIface.run"), MEMBERS_ON::toString);
        assertFalse(MEMBERS_ON.get("direct").contains("GrBar.bar"), MEMBERS_ON::toString);
    }

    @Test
    void anUnknownReceiverKeepsTheBodyReturn() {
        assertTrue(BODY_ON.get("unknown"), BODY_ON::toString);
    }

    /**
     * Option {@code class-tests}: an unknown class that passed
     * {@code isAnnotation()} has the members of every annotation type of the
     * world, and only those.
     */
    @Test
    void anUnknownAnnotationTypeGetsTheMembersOfAnnotationTypes() {
        assertTrue(BODY_ON.get("marked"), BODY_ON::toString);
        Map<String, Boolean> body = Maps.newMap();
        Map<String, Set<String>> owners = Maps.newMap();
        Map<String, Set<String>> members = Maps.newMap();
        record(run("reflection-getters-model-return:true;class-tests:true;pfg-transfer-union:true"),
                body, owners, members);
        assertFalse(body.get("marked"), body::toString);
        Set<String> withMembers = World.get().getClassHierarchy().allClasses()
                .filter(c -> Modifier.hasAnnotation(c.getModifiers()) && !c.getDeclaredMethods().isEmpty())
                .map(JClass::getName).collect(Collectors.toSet());
        assertTrue(withMembers.containsAll(Set.of("GrMark", "java.lang.Deprecated")), withMembers::toString);
        assertEquals(withMembers, owners.get("marked"));
        assertTrue(body.get("markedOrNot"), body::toString);
        // a lookup behind the test is asked only of the classes that pass
        assertTrue(BODY_ON.get("asked"), BODY_ON::toString);
        assertFalse(body.get("asked"), body::toString);
        assertEquals(withMembers, owners.get("asked"));
        assertTrue(body.get("askedBefore"), body::toString);
    }

    @Test
    void aLookupByNameIsAskedOfTheClassesThatPass() {
        for (boolean on : new boolean[]{false, true}) {
            PointerAnalysisResult pta = run("reflection-getters-model-return:true;pfg-transfer-union:true;class-tests:" + on);
            Set<String> found = on ? Set.of("GrMark") : Set.of("GrMark", "GrAsked");
            assertEquals(found, declaring(pta, "askedByName"));
            assertEquals(found, declaring(pta, "askedField"));
            assertEquals(Set.of("GrAsked"), declaring(pta, "askedConstructor"));
            assertEquals(on ? Set.of() : Set.of("GrAsked"), declaring(pta, "interfaceConstructor"));
        }
    }

    private static Set<String> declaring(PointerAnalysisResult pta, String field) {
        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN));
        return pta.getPointsToSet(Objects.requireNonNull(main.getDeclaredField(field))).stream()
                .map(Obj::getAllocation)
                .filter(ClassMember.class::isInstance)
                .map(member -> ((ClassMember) member).getDeclaringClass().getName())
                .collect(Collectors.toSet());
    }

    @Test
    void aPrimitiveReceiverKeepsTheBodyReturn() {
        assertTrue(BODY_ON.get("primitive"), BODY_ON::toString);
    }

    @Test
    void aConstantThatGetClassGaveForALambdaKeepsTheBodyReturn() {
        assertTrue(BODY_ON.get("taken"), BODY_ON::toString);
    }

    @Test
    void twoConstantReceiversGetTheirMembersOnly() {
        assertFalse(BODY_ON.get("both"), BODY_ON::toString);
        assertEquals(Set.of("GrFoo", "GrBaz", "java.lang.Object"), OWNERS_ON.get("both"), OWNERS_ON::toString);
        assertTrue(BODY_ON.get("mixed"), BODY_ON::toString);
    }

    @Test
    void theBodyIsStillAnalysed() {
        assertTrue(copyMethodsReachedOn);
    }

    /**
     * Option {@code reflection-getters-exact-objects}: which results keep the
     * array of the JDK body because of the object that getClass() was asked of.
     */
    @Test
    void anObjectOfExactlyItsClassTaintsNothing() {
        Set<String> all = Set.of("byClass", "byConstructor", "merged", "open", "openLater", "lambda");
        assertEquals(all, withBodyArray(all, false));
        assertEquals(Set.of("open", "openLater", "lambda"), withBodyArray(all, true));
    }

    private static Set<String> withBodyArray(Set<String> fields, boolean exact) {
        String options = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all", "reflection-inference:string-constant",
                "reflection-members:true", "reflection-getters-model-return:true", "merge-exception-objects:true",
                "reflection-unresolved-cast-instances:64", "reflection-getters-exact-objects:" + exact);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", "ExactObjects",
                "-a", PointerAnalysis.ID + "=" + options});
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass("ExactObjects"));
        return fields.stream().filter(name -> {
            Set<Obj> arrays = pta.getPointsToSet(Objects.requireNonNull(main.getDeclaredField(name)));
            assertTrue(arrays.stream().anyMatch(GetterReturnHoldTest::isModelArray), name);
            return arrays.stream().anyMatch(obj -> !isModelArray(obj));
        }).collect(Collectors.toSet());
    }

    @Test
    void lazyMembersAreRefused() {
        String options = String.join(";", "implicit-entries:false", "only-app:false",
                "reflection-inference:string-constant", "reflection-members:true",
                "reflection-members-lazy:0", "reflection-getters-model-return:true");
        Throwable thrown = assertThrows(Throwable.class, () -> Main.main(new String[]{
                "-cp", ROOT, "-cp", DIR, "-m", MAIN, "-a", PointerAnalysis.ID + "=" + options}));
        Throwable cause = thrown;
        while (cause != null && !(cause instanceof ConfigException)) {
            cause = cause.getCause();
        }
        assertTrue(cause != null, thrown::toString);
    }
}
