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

package pascal.taie.analysis.pta.core.cs.selector;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.function.Executable;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.SplitsFixture;
import pascal.taie.analysis.pta.core.cs.selector.other.FewSelector;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;

import java.nio.file.Path;
import java.util.Collections;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The options that split further calls ({@link SplittingSelector}). Fixtures
 * {@code pta/splits}: {@code app} is the application, {@code lib} its library.
 */
class SplittingSelectorTest {

    private static SplitsFixture fixture;

    @BeforeAll
    static void compile(@TempDir Path classes) {
        fixture = new SplitsFixture(classes);
    }

    private static final Set<String> A = Set.of("A");

    private static final Set<String> B = Set.of("B");

    private static final Set<String> AB = Set.of("A", "B");

    private static final Set<String> ABC = Set.of("A", "B", "C");

    // ---- throwable-receiver-contexts

    @Test
    void throwablesShareTheirCauses() {
        receivers("Throwables", "printStackTrace", "").forEach(found ->
                assertTrue(found.containsAll(Set.of("WrapsA", "WrapsB", "CauseA", "CauseB"))));
    }

    /**
     * A throwable without a cause is its own.
     */
    @Test
    void eachThrowableHasItsOwnCause() {
        assertEquals(List.of(Set.of("WrapsA", "CauseA"), Set.of("WrapsB", "CauseB")),
                receivers("Throwables", "printStackTrace", "throwable-receiver-contexts:true"));
    }

    /**
     * Those that reflective calls make share theirs, also with some of the
     * JRE, and none is lost.
     */
    @Test
    void reflectiveThrowablesShareTheirCauses() {
        List<Set<String>> found = receivers("Raised", "printStackTrace",
                "throwable-receiver-contexts:true;reflection-inference:string-constant");
        for (Set<String> shared : found.subList(0, 2)) {
            assertTrue(shared.containsAll(Set.of("MadeA", "MadeB", "CauseA", "CauseB")),
                    shared::toString);
            assertTrue(Collections.disjoint(shared, Set.of("Own", "CauseC")), shared::toString);
        }
        assertEquals(Set.of("Own", "CauseC"), found.get(2));
    }

    // ---- function-site-contexts

    @Test
    void helpersRunTheFunctionsOfAllCallers() {
        assertEquals(List.of(AB, AB, AB, AB, AB, AB, AB, AB), receivers("Functions", "hashCode", ""));
    }

    /**
     * The last two calls are of a helper of the library.
     */
    @Test
    void eachCallRunsItsOwnFunction() {
        assertEquals(List.of(A, B, A, B, AB, AB, AB, AB), receivers("Functions", "hashCode",
                "function-site-contexts:functions"));
    }

    @Test
    void eachAnonymousObjectHoldsItsOwnArguments() {
        assertEquals(List.of(A, B, A, B, A, B, AB, AB), receivers("Functions", "hashCode",
                "function-site-contexts:closures"));
    }

    private static final String BODIES = "handle-invokedynamic:false;"
            + "lambda-creation-contexts:all-static;lambda-new-heap-context:selector;"
            + "function-site-contexts:closures";

    private static final Set<String> MET = Set.of("A", "B", "java.lang.Object");

    /**
     * Each body runs under each call site: two of the application and the
     * library's, three for the first body and one for the others.
     */
    @Test
    void aBodyRunsUnderEachCallSite() {
        assertBodies(BODIES, List.of(5, 3, 3), List.of(A, B), List.of(A, B), List.of(A, B));
    }

    /**
     * The first body gets nothing at the call, so its two creations take the
     * place of five sites and no answer changes.
     */
    @Test
    void aBodyThatCapturesAllRunsUnderItsCreations() {
        assertBodies(BODIES + ";function-site-lambdas:captured-only", List.of(2, 3, 3),
                List.of(A, B), List.of(A, B), List.of(A, B));
    }

    /**
     * What the second body is handed at its calls meets.
     */
    @Test
    void aBodyThatCapturesItsFunctionRunsUnderItsCreation() {
        assertBodies(BODIES + ";function-site-lambdas:captured", List.of(2, 1, 3),
                List.of(A, B), List.of(MET, MET), List.of(A, B));
    }

    /**
     * So do the functions the third body is handed.
     */
    @Test
    void everyBodyWithAFunctionRunsUnderItsCreation() {
        assertBodies(BODIES + ";function-site-lambdas:made", List.of(2, 1, 1),
                List.of(A, B), List.of(MET, MET), List.of(MET, MET));
    }

    /**
     * The calls of the library share one context; those of the application
     * keep theirs.
     */
    @Test
    void theCallSitesOfTheLibraryAreNoContexts() {
        assertBodies(BODIES + ";function-site-callers:application", List.of(3, 3, 3),
                List.of(A, B), List.of(A, B), List.of(A, B));
    }

    /**
     * @param contexts the number of contexts of the bodies of all, some and
     *                 none
     */
    private static void assertBodies(String options, List<Integer> contexts, List<Set<String>> all,
                                     List<Set<String>> some, List<Set<String>> none) {
        assertEquals(all, receivers("FunctionBodies", "hashCode", options));
        assertEquals(some, receivers("FunctionBodies", "toString", options));
        assertEquals(none, receivers("FunctionBodies", "getClass", options));
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        assertEquals(contexts, Stream.of("lambda$all$", "lambda$some$", "lambda$none$")
                .map(name -> (int) pta.getCSCallGraph().reachableMethods()
                        .filter(method -> method.getMethod().getName().startsWith(name))
                        .count())
                .toList());
    }

    @Test
    void whatCannotTakeEffectIsRefused() {
        assertRefused("FunctionBodies", BODIES + ";function-site-lambdas:all", "not all");
        assertRefused("FunctionBodies", BODIES + ";function-site-callers:none", "not none");
        assertRefused("FunctionBodies", "function-site-callers:application",
                "need function-site-contexts");
        assertRefused("FunctionBodies",
                "function-site-contexts:closures;function-site-lambdas:made", "all-static");
    }

    @Test
    void anUnknownModeIsRefused() {
        assertRefused("Functions", "function-site-contexts:all", "not all");
    }

    // ---- owner-classes and receiver-classes

    private static final String PARTS = "owner-classes:[Owners$Player];owner-containers:[Box]";

    private static final String MAKER = "owner-factories:[Owners$Supplier#make/0]";

    @Test
    void partsOfAllCreaturesAreMixed() {
        assertEquals(List.of(ABC, AB, ABC, ABC, AB), receivers("Owners", "hashCode", ""));
    }

    /**
     * The first box of the player holds neither what the pig's holds nor what
     * the player's second box holds. The shared supplier still makes one stat
     * for both, and the loops stay mixed. So does the shelf: its class is one
     * of the library that no option names.
     */
    @Test
    void aPartHoldsWhatItsOwnerPutThere() {
        List<Set<String>> found = receivers("Owners", "hashCode", PARTS);
        assertEquals(List.of(A, AB), found.subList(0, 2));
        assertTrue(found.get(2).containsAll(AB) && found.get(3).containsAll(AB));
        assertEquals(AB, found.get(4));
    }

    @Test
    void aFactoryMakesPartsOfTheOwnerThatCalls() {
        assertEquals(List.of(A, A), receivers("Owners", "hashCode", PARTS + ';' + MAKER)
                .subList(0, 2));
    }

    @Test
    void eachLoopHasItsOwnQueue() {
        assertEquals(List.of(A, B), receivers("Owners", "hashCode",
                "receiver-classes:[Owners$Loop];owner-containers:[Box];"
                        + "owner-factories:[Boxes#newBox/0]").subList(2, 4));
    }

    // ---- an object of the library as owner: its map, seen through a view

    // LinkedHashMap: its Entry makes the tree nodes of a HashMap
    private static final String LIBRARY_OWNER = "owner-classes:[Extensions,Loaders$Desk];"
            + "receiver-classes:[Extensions,Loaders$Desk];"
            + "owner-containers:[java.util.HashMap,java.util.LinkedHashMap,java.util.Collections]";

    private static final String VIEW = "owner-factories:[java.util.Collections#unmodifiableMap/1]";

    @Test
    void aLoaderAnswersFromEveryMap() {
        for (Set<String> found : receivers("Loaders", "hashCode", "")) {
            assertTrue(found.containsAll(AB), found::toString);
        }
    }

    /**
     * The real run gets A and the name from the loader, B from the other map.
     */
    @Test
    void aLoaderAnswersFromTheMapOfItsObject() throws Exception {
        assertEquals(Set.of("other Loaders$B", "loader Loaders$A", "loader java.lang.String"),
                fixture.run("Loaders", "SEEN"));
        List<Set<String>> found = receivers("Loaders", "hashCode", LIBRARY_OWNER + ';' + VIEW);
        assertFalse(found.get(0).contains("A"), found::toString);
        assertTrue(found.get(0).contains("B"), found::toString);
        assertEquals(Set.of("A", "java.lang.String"), found.get(1));
    }

    /**
     * Without the factory all views are one object, which shows every map.
     */
    @Test
    void theViewMustBeAPartToo() {
        assertTrue(receivers("Loaders", "hashCode", LIBRARY_OWNER).get(1).containsAll(AB));
    }

    // ---- an option without effect is refused

    @Test
    void unknownNamesAreRefused() {
        assertRefused("Owners", "owner-classes:[Missing]", "no class Missing");
        assertRefused("Owners", PARTS + ";owner-factories:[Box#make/7]", "no method Box#make/7");
        assertRefused("Owners", "owner-containers:[Box]", "need owner-classes");
    }

    @Test
    void anOptionThatSplitsNothingIsRefused() {
        assertRefused("Functions", "owner-classes:[Functions$A]", "splits no method");
        assertRefused("Throwables", "function-site-contexts:functions", "splits no method");
        assertRefused("Owners", "owner-classes:[Owners$Player];owner-containers:[Crate]",
                "owner-containers splits no method");
        assertRefused("Owners", PARTS + ";receiver-classes:[Owners]",
                "receiver-classes splits no method");
    }

    @Test
    void whatTheApplicationIsMustBeKnown() {
        for (String options : List.of("function-site-contexts:functions", PARTS)) {
            assertRefused(() -> Main.main(fixture.argumentsWithoutApplication("Functions",
                    options)), "-acp");
        }
    }

    private static void assertRefused(String main, String options, String message) {
        assertRefused(() -> run(main, options), message);
    }

    private static void assertRefused(Executable run, String message) {
        Throwable thrown = assertThrows(Throwable.class, run);
        while (!(thrown instanceof ConfigException) && thrown.getCause() != null) {
            thrown = thrown.getCause();
        }
        assertTrue(String.valueOf(thrown.getMessage()).contains(message), thrown::toString);
    }

    private static PointerAnalysisResult run(String main, String options) {
        Main.main(fixture.arguments(main, "only-app:false;cs:1-"
                + FewSelector.class.getName() + ';' + options));
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return for each call of the named method in main, in order, the simple
     * names of the classes of its receiver objects
     */
    private static List<Set<String>> receivers(String main, String callee, String options) {
        PointerAnalysisResult pta = run(main, options);
        JClass jclass = Objects.requireNonNull(World.get().getClassHierarchy().getClass(main));
        return Objects.requireNonNull(jclass.getDeclaredMethod("main")).getIR()
                .invokes(false)
                .filter(call -> call.getMethodRef().getName().equals(callee))
                .map(Invoke::getInvokeExp)
                .map(exp -> pta.getPointsToSet(((InvokeInstanceExp) exp).getBase()).stream()
                        .map(obj -> obj.getType().getName())
                        .map(name -> name.substring(name.indexOf('$') + 1))
                        .collect(Collectors.toSet()))
                .toList();
    }
}
