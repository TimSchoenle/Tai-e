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
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code privileged-bodies}: what arrives behind
 * {@code AccessController.doPrivileged}. Fixture
 * {@code privileged/Privileged}. The sets are exact over the classes of the
 * fixture and {@code PrivilegedActionException}.
 */
class PrivilegedBodiesTest {

    private static final String MAIN = "Privileged";

    private static final String CONTROLLER = "java.security.AccessController";

    private static final String WRAPPER = "java.security.PrivilegedActionException";

    /**
     * The results of the actions, the same with and without the option.
     */
    private static final Map<String, Set<String>> RESULTS = Map.of(
            "firstResult", Set.of("First"),
            "secondResult", Set.of("Second"),
            "thirdResult", Set.of("Third"),
            "fourthResult", Set.of("Fourth"),
            "innerResult", Set.of("Inner"),
            "outerResult", Set.of("Outer"),
            "repeatedResult", Set.of("Outer"));

    /**
     * @param handlers what each handler of the fixture holds
     * @param causes   per handler, what the causes of the wrappers in it hold
     * @param results  what each method {@code ...Result} gets
     */
    private record Facts(Map<String, Set<String>> handlers, Map<String, Set<String>> causes,
                         Map<String, Set<String>> results) {
    }

    @Test
    void aCheckedExceptionArrivesWrappedAndEveryOtherAsItIs() {
        Facts facts = facts("cs:1-privilegedObj;privileged-bodies:true");
        assertEquals(new TreeMap<>(Map.of(
                "unchecked", Set.of("Unchecked"),
                "error", Set.of("Fatal"),
                "checked", Set.of(WRAPPER),
                "checkedToo", Set.of(WRAPPER),
                "bareThrowable", Set.of("Bare", WRAPPER),
                // the solver does not see that nothing checked is thrown
                "uncheckedOfExceptionAction", Set.of("UncheckedOfException", WRAPPER),
                "nestedChecked", Set.of(WRAPPER))), facts.handlers());
        assertTrue(facts.causes().get("checked").contains("Checked"));
        assertTrue(facts.causes().get("checkedToo").contains("CheckedToo"));
        assertTrue(facts.causes().get("nestedChecked").contains(WRAPPER));
        assertEquals(new TreeMap<>(RESULTS), resultsOf(facts));
        requireTheBoundOfTheContexts();
    }

    @Test
    void underOtherContextsNoResultMixesEither() {
        for (String contexts : new String[]{"cs:ci", "cs:2-privilegedCall", "cs:2-privilegedObj",
                "cs:1-privilegedObj;method-util-site-contexts:true;map-compute-site-contexts:true"
                        + ";throwable-receiver-contexts:true;service-loader-site-contexts:true"}) {
            Facts facts = facts(contexts + ";privileged-bodies:true");
            assertEquals(new TreeMap<>(RESULTS), resultsOf(facts), contexts);
            assertEquals(Set.of(WRAPPER), facts.handlers().get("checked"), contexts);
            requireTheBoundOfTheContexts();
        }
    }

    /**
     * An action that is an owner factory (option {@code owner-factories}) runs
     * under the context of the owner that asks for it, although
     * {@code AccessController} calls it.
     */
    @Test
    void anActionMakesThePartOfItsOwner() {
        Facts mixed = facts("cs:1-privilegedObj;privileged-bodies:true");
        assertEquals(Set.of("First", "Second"), mixed.results().get("partOfOne"));
        Facts apart = facts("cs:1-privilegedObj;privileged-bodies:true"
                + ";owner-classes:[Privileged$Owner];owner-factories:[Privileged$MakesPart#run/0]");
        assertEquals(Set.of("First"), apart.results().get("partOfOne"));
        assertEquals(Set.of("Second"), apart.results().get("partOfTwo"));
    }

    /**
     * The control: the wrapper is lost, the handler gets the exception itself.
     */
    @Test
    void withoutTheOptionTheWrapperIsLost() {
        Facts facts = facts("cs:1-privilegedObj;privileged-bodies:false");
        assertEquals(new TreeMap<>(Map.of(
                "unchecked", Set.of("Unchecked"),
                "error", Set.of("Fatal"),
                "checked", Set.of("Checked"),
                "checkedToo", Set.of("CheckedToo"),
                "bareThrowable", Set.of("Bare"),
                "uncheckedOfExceptionAction", Set.of("UncheckedOfException"),
                "nestedChecked", Set.of("CheckedInside"))), facts.handlers());
        assertEquals(new TreeMap<>(RESULTS), resultsOf(facts));
    }

    @Test
    void theOptionIsRefusedWithoutTheBodies() {
        Throwable refused = null;
        try {
            solve("cs:1-privilegedObj;privileged-bodies:true;only-app:true");
        } catch (RuntimeException e) {
            refused = e;
        }
        while (refused != null && !(refused instanceof ConfigException)) {
            refused = refused.getCause();
        }
        assertNotNull(refused);
        assertTrue(refused.getMessage().startsWith("privileged-bodies needs"), refused.getMessage());
    }

    /**
     * A context with a call of {@code AccessController} as its last element
     * belongs to a method of that class, and is one longer than the contexts
     * of all other methods at most.
     */
    private static void requireTheBoundOfTheContexts() {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        int own = 0;
        int others = 0;
        for (CSMethod csMethod : pta.getCSCallGraph().reachableMethods().toList()) {
            Context context = csMethod.getContext();
            int length = context.getLength();
            boolean isInside = csMethod.getMethod().getDeclaringClass().getName().equals(CONTROLLER);
            if (length > 0 && context.getElementAt(length - 1) instanceof Invoke invoke
                    && !invoke.isDynamic()
                    && invoke.getMethodRef().getDeclaringClass().getName().equals(CONTROLLER)
                    && !invoke.getContainer().getDeclaringClass().getName().equals(CONTROLLER)) {
                assertTrue(isInside, csMethod.toString());
                own = Math.max(own, length);
            } else {
                others = Math.max(others, length);
            }
        }
        assertTrue(own > 0 && own <= others + 1, own + " " + others);
    }

    private static Map<String, Set<String>> resultsOf(Facts facts) {
        Map<String, Set<String>> results = new TreeMap<>(facts.results());
        results.keySet().removeIf(name -> name.startsWith("part"));
        return results;
    }

    private static Facts facts(String options) {
        solve(options + ";only-app:false");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN));
        JField cause = Objects.requireNonNull(Objects.requireNonNull(
                World.get().getClassHierarchy().getJREClass("java.lang.Throwable"))
                .getDeclaredField("cause"));
        Facts facts = new Facts(new TreeMap<>(), new TreeMap<>(), new TreeMap<>());
        for (JMethod method : main.getDeclaredMethods()) {
            if (method.getName().endsWith("Result") || method.getName().startsWith("part")) {
                facts.results().put(method.getName(), names(pta.getPointsToSet(method.getIR().getParam(0))));
            } else if (!method.getName().equals("main")
                    && !method.isAbstract()) {
                method.getIR().stmts().filter(Catch.class::isInstance).forEach(stmt -> {
                    Var caught = ((Catch) stmt).getExceptionRef();
                    facts.handlers().put(method.getName(), names(pta.getPointsToSet(caught)));
                    Set<Obj> causes = pta.getPointsToSet(caught).stream()
                            .filter(obj -> obj.getType().getName().equals(WRAPPER))
                            .flatMap(obj -> pta.getPointsToSet(obj, cause).stream())
                            .collect(Collectors.toSet());
                    facts.causes().put(method.getName(), names(causes));
                });
            }
        }
        return facts;
    }

    private static void solve(String options) {
        Main.main("-acp", "src/test/resources/pta/privileged", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=implicit-entries:false;collect-throw-results:false;"
                        + options);
    }

    private static Set<String> names(Set<Obj> objects) {
        return objects.stream().map(obj -> obj.getType().getName())
                .filter(name -> name.startsWith(MAIN + "$") || name.equals(WRAPPER))
                .map(name -> name.equals(WRAPPER) ? name : name.substring(MAIN.length() + 1))
                .collect(Collectors.toCollection(TreeSet::new));
    }
}
