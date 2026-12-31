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
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.SplitsFixture;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;

import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.function.Supplier;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-get-class-uses} ({@link ClassUses}).
 */
@Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
class GetClassUsesTest {

    @TempDir
    static Path classes;

    private static SplitsFixture fixture;

    @BeforeAll
    static void compile() {
        fixture = new SplitsFixture(classes, "src/test/resources/pta/getclass/");
    }

    private static final String ON = "reflection-get-class-uses:true;";

    private static final int ORDERS = 40;

    private static final String PERMISSION = "java.security.BasicPermission";

    private static final String LIB = "GetClassLib";

    /**
     * The types of the objects that each use must be given, by the run of
     * the program ({@code plainClass} and
     * {@code bodiesClass}: the class objects).
     */
    private static final Map<String, Set<String>> RUN = Map.ofEntries(
            Map.entry("added", Set.of("GetClassUses$A[]")),
            Map.entry("component", Set.of("GetClassUses$B[]")),
            Map.entry("kept", Set.of("GetClassUses$C[]")),
            Map.entry("later", Set.of("GetClassUses$Later")),
            Map.entry("told", Set.of("GetClassUses$Told")),
            Map.entry("made", Set.of("GetClassUses$Made")),
            Map.entry("plainClass", Set.of("class GetClassUses$Plain")),
            Map.entry("bodiesClass", Set.of("class GetClassUses$Bodies")));

    /**
     * As {@link #RUN}, of the program {@code GetClassDoubts}.
     */
    private static final Map<String, Set<String>> DOUBTS = Map.ofEntries(
            Map.entry("byEquals", Set.of("GetClassDoubts$Equals[]")),
            Map.entry("byObjectsEquals", Set.of("GetClassDoubts$ObjectsEquals[]")),
            Map.entry("byOwnMap", Set.of("GetClassDoubts$OwnMap[]")),
            Map.entry("byComparator", Set.of("GetClassDoubts$Comparator[]")),
            Map.entry("byLambda", Set.of("GetClassDoubts$Lambda[]")),
            Map.entry("byReference", Set.of("GetClassDoubts$Reference[]")),
            Map.entry("byWeakReference", Set.of("GetClassDoubts$Weak[]")),
            Map.entry("byWeakKey", Set.of("GetClassDoubts$WeakKey[]")),
            Map.entry("byReflection", Set.of("GetClassDoubts$Boxed[]")),
            Map.entry("copied", Set.of("GetClassDoubts$Thrown")),
            Map.entry("named", Set.of("java.lang.String")));

    private static PointerAnalysisResult solve(String options) {
        return solve("GetClassUses", options);
    }

    private static PointerAnalysisResult solve(String program, String options) {
        Main.main(fixture.arguments(program, "cs:ci;only-app:false;"
                + "reflection-inference:string-constant;" + options));
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static Set<String> given(PointerAnalysisResult pta, String method) {
        return types(pta, "GetClassUses", method);
    }

    private static Set<String> types(PointerAnalysisResult pta, String program, String method) {
        JMethod sink = Objects.requireNonNull(Objects.requireNonNull(
                World.get().getClassHierarchy().getClass(program)).getDeclaredMethod(method));
        return pta.getPointsToSet(sink.getIR().getParam(0)).stream()
                .map(o -> o.getAllocation() instanceof ClassLiteral literal
                        ? "class " + literal.getTypeValue().getName() : o.getType().getName())
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static Map<String, Set<String>> all(PointerAnalysisResult pta) {
        Map<String, Set<String>> all = new TreeMap<>();
        for (String method : List.of("added", "component", "kept", "later", "told", "made", "cast",
                "plainFirst", "bodiesFirst", "functionFirst", "plainClass", "bodiesClass", "deep")) {
            all.put(method, given(pta, method));
        }
        return all;
    }

    /**
     * @return the classes that the getClass calls of the methods of this
     * name give
     */
    private static Set<String> classesGiven(PointerAnalysisResult pta, String in, String method) {
        return World.get().getClassHierarchy().getClass(in).getDeclaredMethods().stream()
                .filter(m -> m.getName().equals(method) && !m.isAbstract() && !m.isNative())
                .flatMap(m -> m.getIR().invokes(false))
                .filter(call -> call.getMethodRef().getName().equals("getClass"))
                .flatMap(call -> pta.getPointsToSet(call.getResult()).stream())
                .filter(o -> o.getAllocation() instanceof ClassLiteral)
                .map(o -> ((ClassLiteral) o.getAllocation()).getTypeValue().getName())
                .collect(Collectors.toCollection(TreeSet::new));
    }

    /**
     * @return the methods of the class with a getClass call whose result
     * has no class
     */
    private static Set<String> withoutClass(PointerAnalysisResult pta, String in) {
        return World.get().getClassHierarchy().getClass(in).getDeclaredMethods().stream()
                .filter(m -> !m.isAbstract() && !m.isNative() && m.getIR().invokes(false).anyMatch(call ->
                        call.getMethodRef().getName().equals("getClass")
                                && pta.getPointsToSet(call.getResult()).stream()
                                .allMatch(MetaObjHelper::isClassNotGiven)))
                .map(JMethod::getName)
                .collect(Collectors.toCollection(TreeSet::new));
    }

    /**
     * @return the classes that EnumSet.of(E) takes from its constant
     */
    private static Set<String> declaringClasses(PointerAnalysisResult pta) {
        JMethod of = World.get().getClassHierarchy().getMethod(
                "<java.util.EnumSet: java.util.EnumSet of(java.lang.Enum)>");
        return Objects.requireNonNull(of).getIR().invokes(false)
                .filter(call -> call.getMethodRef().getName().equals("getDeclaringClass"))
                .flatMap(call -> pta.getPointsToSet(call.getResult()).stream())
                .map(o -> ((ClassLiteral) o.getAllocation()).getTypeValue().getName())
                .filter(name -> name.startsWith("GetClassUses"))
                .collect(Collectors.toSet());
    }

    @Test
    void eachUseGetsWhatItGetsInARun() throws Exception {
        // the program itself compares each object with the class named there
        assertEquals(13, fixture.run("GetClassUses", "SEEN").size());
        PointerAnalysisResult pta = solve(ON);
        RUN.forEach((method, types) -> assertEquals(types, given(pta, method), method));
        assertFalse(withoutClass(pta, PERMISSION).contains("newPermissionCollection"));
        assertEquals(Set.of("GetClassUses$Bodies"), declaringClasses(pta));
        // the class of the object of a reflective call is only compared
        assertTrue(withoutClass(pta, "java.lang.reflect.Method").contains("invoke"));
        // these go through methods of the platform that are not kept apart here
        assertTrue(given(pta, "functionFirst").contains("GetClassUses$Function"));
        assertTrue(given(pta, "cast").contains("GetClassUses$B"));
        assertTrue(given(pta, "plainFirst").contains("GetClassUses$Plain"));
        assertTrue(given(pta, "bodiesFirst").contains("GetClassUses$Bodies$1"));
    }

    /**
     * A name such as {@code equals} or {@code Map.get} says nothing of what
     * the method does with the class.
     */
    @Test
    void whatOnlySeemsToBeATestGetsTheClass() throws Exception {
        assertEquals(DOUBTS.size() + 1, fixture.run("GetClassDoubts", "SEEN").size());
        PointerAnalysisResult pta = solve("GetClassDoubts", ON + "reflection-members:true;");
        Map<String, Set<String>> given = new TreeMap<>();
        DOUBTS.keySet().forEach(method -> given.put(method, types(pta, "GetClassDoubts", method)));
        Map<String, Set<String>> missing = new TreeMap<>();
        DOUBTS.forEach((method, types) -> {
            if (!given.get(method).containsAll(types)) {
                missing.put(method, given.get(method));
            }
        });
        assertEquals(Map.of(), missing);
        // no model here reads a handle or writes an object out: the class itself is given
        // (a reflective constructor call brings other receivers, too)
        assertTrue(classesGiven(pta, "DoubtLib$Handled", "<init>").contains("GetClassDoubts$Handle[]"));
        assertTrue(classesGiven(pta, "DoubtLib$Stored", "<init>").contains("GetClassDoubts$Tested[]"));
    }

    /**
     * A key and an exception, both plain objects, in code of the platform.
     */
    @Test
    void thePlatformGetsTheClassOfAPlainObject() {
        PointerAnalysisResult pta = solve("GetClassDoubts", ON + "reflection-members:true;");
        assertTrue(classesGiven(pta, "java.security.Permissions", "createPermissionCollection")
                .contains("GetClassDoubts$OwnPermission"));
        assertTrue(types(pta, "GetClassDoubts", "copied").contains("GetClassDoubts$Thrown"));
        PointerAnalysisResult off = solve("GetClassDoubts", "reflection-members:true;");
        assertEquals(Set.of(), classesGiven(off, "java.security.Permissions", "createPermissionCollection"));
        assertEquals(Set.of(), types(off, "GetClassDoubts", "copied"));
    }

    /**
     * A call that gets no class holds one object that names it, and what is
     * asked of the class is still called.
     */
    @Test
    void aCallWithoutItsClassIsNamed() {
        PointerAnalysisResult pta = solve("GetClassDoubts", ON + "reflection-members:true;");
        // isSame: the second class goes to every equals that Objects.equals runs, so to the Taker's
        assertEquals(Set.of("isKnown", "text", "isSame", "name"), withoutClass(pta, "DoubtLib"));
        assertEquals(Set.of("GetClassDoubts$Tested[]"), classesGiven(pta, "DoubtLib", "isSame"));
        World.get().getClassHierarchy().getClass("DoubtLib").getDeclaredMethods().stream()
                .filter(m -> Set.of("isKnown", "text", "name").contains(m.getName()))
                .flatMap(m -> m.getIR().invokes(false))
                .filter(call -> call.getMethodRef().getName().equals("getClass"))
                .forEach(call -> {
                    Set<Obj> given = pta.getPointsToSet(call.getResult());
                    assertEquals(List.of(call), given.stream().map(Obj::getAllocation).toList());
                    assertEquals(List.of(call.getContainer()), given.stream()
                            .map(obj -> obj.getContainerMethod().orElse(null)).toList());
                });
        assertEquals(Set.of("java.lang.String"), types(pta, "GetClassDoubts", "named"));
    }

    /**
     * The constructor runs, and the copy comes out.
     */
    @Test
    void anExceptionIsCopiedByAConstructorOfItsClass() {
        PointerAnalysisResult pta = solve(ON + "reflection-members:true;");
        assertEquals(Set.of("GetClassUses$Caused"), given(pta, "caused"));
        assertTrue(given(pta, "copied").contains("GetClassUses$Caused"));
    }

    @Test
    void aClassThatIsOnlyTestedIsNotGiven() {
        assertEquals(Set.of("testedClassOf", "describe", "isAlike"), withoutClass(solve(ON), LIB));
    }

    @Test
    void withoutTheOptionArraysAndThePlatformGetNoClass() {
        PointerAnalysisResult pta = solve("");
        assertEquals(Set.of("classOf", "testedClassOf", "describe", "isAlike", "deepen"), withoutClass(pta, LIB));
        assertEquals(Set.of(), given(pta, "added"));
        assertTrue(withoutClass(pta, PERMISSION).contains("newPermissionCollection"));
    }

    /**
     * Every round makes an array of one more dimension: the class of an
     * array of four is left out. The call is reported and holds one object
     * that names it, and the call that would make an array of the class left
     * out is reported, too.
     */
    @Test
    void arraysThatGrowAreCutAndReported() {
        PointerAnalysisResult pta = solve(ON);
        assertEquals(Set.of("GetClassUses$A[]", "GetClassUses$A[][]", "GetClassUses$A[][][]",
                "GetClassUses$A[][][][]"), given(pta, "deep"));
        Set<Invoke> calls = pta.getResult(UnresolvedReflection.KEY);
        assertTrue(calls.stream().anyMatch(call -> !call.isDynamic()
                && call.getMethodRef().getName().equals("getClass")
                && call.getContainer().getName().equals("deepen")));
        JMethod deepen = World.get().getClassHierarchy().getClass(LIB).getDeclaredMethod("deepen");
        Invoke getClass = invoke(deepen, "getClass");
        assertEquals(List.of(getClass), pta.getPointsToSet(getClass.getResult()).stream()
                .map(Obj::getAllocation).filter(of -> !(of instanceof ClassLiteral)).toList());
        assertTrue(calls.contains(invoke(deepen, "newInstance")), calls.toString());
    }

    private static Invoke invoke(JMethod method, String name) {
        return method.getIR().invokes(false)
                .filter(call -> call.getMethodRef().getName().equals(name))
                .findFirst().orElseThrow();
    }

    /**
     * Which calls are answered depends on what is reached, not on when.
     */
    @Test
    void theOrderOfArrivalDoesNotMatter() {
        for (int seed = 0; seed <= ORDERS; seed++) {
            PointerAnalysisResult pta = inOrder(seed, () -> {
                Main.main("-cp", "src/test/resources/pta/getclass/app", "-m", "GetClassOrder", "-a",
                        "pta=cs:ci;implicit-entries:false;only-app:true;"
                                + "reflection-inference:string-constant;" + ON);
                return World.get().getResult(PointerAnalysis.ID);
            });
            String run = "seed " + seed;
            assertEquals(Set.of("GetClassOrder$A[]", "GetClassOrder$B[]"),
                    types(pta, "GetClassOrder", "made"), run);
            assertEquals(Set.of("tested"), withoutClass(pta, "GetClassOrder"), run);
        }
    }

    @Test
    void theOrderDoesNotMatterWithTheLibrary() {
        PointerAnalysisResult own = solve(ON);
        Map<String, Set<String>> given = all(own);
        Set<String> withoutClass = withoutClass(own, LIB);
        for (int seed = 1; seed <= 3; seed++) {
            PointerAnalysisResult pta = inOrder(seed, () -> solve(ON));
            assertEquals(given, all(pta), "seed " + seed);
            assertEquals(withoutClass, withoutClass(pta, LIB), "seed " + seed);
        }
    }

    /**
     * @param seed of the poll order, 0 for the solver's own
     */
    private static PointerAnalysisResult inOrder(int seed, Supplier<PointerAnalysisResult> solve) {
        if (seed != 0) {
            System.setProperty("spd.order.seed", Integer.toString(seed));
        }
        try {
            return solve.get();
        } finally {
            System.clearProperty("spd.order.seed");
        }
    }

    /**
     * A program without a use that needs a class refuses the option.
     */
    @Test
    void theOptionIsRefusedWhereItChangesNothing() {
        Throwable refused = assertThrows(Throwable.class, () -> Main.main(
                "-cp", "src/test/resources/pta/basic", "-m", "New", "-a",
                "pta=cs:ci;implicit-entries:false;only-app:true;"
                        + "reflection-inference:string-constant;" + ON));
        while (refused.getCause() != null) {
            refused = refused.getCause();
        }
        assertTrue(refused.getMessage().contains("reflection-get-class-uses changes nothing"),
                refused.toString());
    }
}
