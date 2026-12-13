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
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-ite-wrap} (default on): an exception that the
 * target of {@code Method.invoke} or {@code Constructor.newInstance} does not
 * catch leaves the call site inside an InvocationTargetException whose
 * {@code target} holds it, not as itself; {@code Class.newInstance} still
 * rethrows it. Fixture {@code reflwrap/ReflectiveWrap}. The run with the
 * option off is the behaviour before the option.
 */
class InvocationTargetWrapTest {

    private static final String MAIN = "ReflectiveWrap";

    private static final String ITE = "java.lang.reflect.InvocationTargetException";

    private static final String ERROR = "java.lang.Error";

    /**
     * Key {@code method/catch type} (the types of the objects the catch
     * variable holds) or {@code method/catch type/called method} (those of
     * the result of that call on the catch variable).
     */
    private static Map<String, Set<String>> wrapped;

    private static Map<String, Set<String>> unwrapped;

    /**
     * The facts with the option on under the test selector
     * {@code cs:1-throwableObj}: the context of {@code cs:1-obj} for the
     * methods of Throwable and InvocationTargetException, none elsewhere.
     */
    private static Map<String, Set<String>> wrappedPerReceiver;

    /**
     * The facts with the option on under {@code cs:ci} and
     * {@code only-app:true} (no JDK method analysed).
     */
    private static Map<String, Set<String>> wrappedOnlyApp;

    @BeforeAll
    static void analyse() {
        wrapped = facts(true, "cs:ci");
        unwrapped = facts(false, "cs:ci");
        wrappedPerReceiver = facts(true, "cs:1-throwableObj");
        wrappedOnlyApp = facts(true, "cs:ci", true);
    }

    @Test
    void theInvokeSiteThrowsAnInvocationTargetException() {
        assertTrue(wrapped.get("invokeCaught/" + ITE).contains(ITE), wrapped.toString());
    }

    @Test
    void getCauseAndGetTargetExceptionReturnTheTargetsException() {
        assertTrue(wrapped.get("invokeCaught/" + ITE + "/getCause").contains("WrapFailure"),
                wrapped.toString());
        assertTrue(wrapped.get("invokeCaught/" + ITE + "/getTargetException").contains("WrapFailure"),
                wrapped.toString());
    }

    /**
     * Run with the receiver as the context of getCause(), not under
     * {@code cs:ci} (coordinator ruling, s118): this claims that getCause()
     * returns the target of its own receiver, a per-receiver precision that
     * cs:ci cannot show, as there the one JDK getCause() merges the wrappers
     * of every call site. The ruling named {@code cs:1-obj}; with
     * {@code only-app:false} that run took 207 s and exhausted the 3 GB test
     * heap (s118 mg7), so {@code cs:1-throwableObj} gives that context to the
     * methods of Throwable and InvocationTargetException only. The
     * expectation is the one of the cs:ci version, unchanged.
     */
    @Test
    void theWrapperOfOneSiteHoldsOnlyTheExceptionsOfItsTargets() {
        Set<String> causes = wrappedPerReceiver.get("invokeCaught/" + ITE + "/getCause");
        assertFalse(causes.contains("WrapError"), causes.toString());
        assertFalse(causes.contains("CtorFailure"), causes.toString());
        assertFalse(wrappedPerReceiver.get("newInstanceCaught/" + ITE + "/getCause")
                .contains("WrapFailure"), wrappedPerReceiver.toString());
    }

    /**
     * One wrapper object per call site: the target field of the wrapper of
     * a site holds the exceptions of that site's targets only (getCause()
     * under cs:ci merges the receivers of the one JDK method).
     */
    @Test
    void theWrapperObjectOfOneSiteHoldsOnlyItsTargetsExceptions() {
        Set<String> invokeSite = wrapped.get("wrapper/invokeCaught");
        assertTrue(invokeSite.contains("WrapFailure"), wrapped.toString());
        assertFalse(invokeSite.contains("WrapError"), wrapped.toString());
        assertFalse(invokeSite.contains("CtorFailure"), wrapped.toString());
        Set<String> ctorSite = wrapped.get("wrapper/newInstanceCaught");
        assertTrue(ctorSite.contains("CtorFailure"), wrapped.toString());
        assertFalse(ctorSite.contains("WrapFailure"), wrapped.toString());
    }

    @Test
    void anErrorOfTheTargetIsWrappedToo() {
        assertTrue(wrapped.get("invokeError/" + ITE + "/getCause").contains("WrapError"),
                wrapped.toString());
        assertFalse(wrapped.get("invokeError/" + ERROR).contains("WrapError"), wrapped.toString());
    }

    @Test
    void constructorNewInstanceWrapsTheConstructorsException() {
        assertTrue(wrapped.get("newInstanceCaught/" + ITE + "/getCause").contains("CtorFailure"),
                wrapped.toString());
    }

    @Test
    void theRawExceptionIsNotCaughtAroundInvoke() {
        assertFalse(wrapped.get("rawNotCaught/RawFailure").contains("RawFailure"), wrapped.toString());
    }

    /**
     * Read with {@code only-app:true}: with the JDK analysed the raw
     * exception reaches the handler also through the plain call edge into
     * the JDK body of {@code Class.newInstance()}, whose analysed throws hold
     * it under cs:ci (s118 mg7), so that run cannot show what the reflective
     * edge rethrows. No wrapper object is made at the site either.
     */
    @Test
    void classNewInstanceStillRethrowsTheRawException() {
        assertTrue(wrappedOnlyApp.get("classNewInstanceRaw/RawCtorFailure").contains("RawCtorFailure"),
                wrappedOnlyApp.toString());
        assertFalse(wrapped.containsKey("wrapper/classNewInstanceRaw"), wrapped.toString());
    }

    /**
     * The control: without the option the raw exception leaves the call
     * site and the wrapper's target holds nothing of the target method.
     */
    @Test
    void withoutTheOptionTheRawExceptionLeavesTheSite() {
        assertTrue(unwrapped.get("rawNotCaught/RawFailure").contains("RawFailure"), unwrapped.toString());
        assertTrue(unwrapped.get("invokeError/" + ERROR).contains("WrapError"), unwrapped.toString());
        assertFalse(unwrapped.get("invokeCaught/" + ITE + "/getCause").contains("WrapFailure"),
                unwrapped.toString());
        assertTrue(unwrapped.get("classNewInstanceRaw/RawCtorFailure").contains("RawCtorFailure"),
                unwrapped.toString());
    }

    private static Map<String, Set<String>> facts(boolean wrap, String contexts) {
        return facts(wrap, contexts, false);
    }

    private static Map<String, Set<String>> facts(boolean wrap, String contexts, boolean onlyApp) {
        String options = String.join(";", contexts, "implicit-entries:false", "only-app:" + onlyApp,
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-ite-wrap:" + wrap);
        Main.main("-cp", "src/test/resources/pta/reflwrap", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=" + options);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> facts = Maps.newMap();
        JMethod main = Objects.requireNonNull(World.get().getClassHierarchy()
                .getMethod("<" + MAIN + ": void main(java.lang.String[])>"));
        for (JMethod method : main.getDeclaringClass().getDeclaredMethods()) {
            for (Catch c : method.getIR().stmts()
                    .filter(Catch.class::isInstance).map(Catch.class::cast).toList()) {
                Var caught = c.getExceptionRef();
                String key = method.getName() + "/" + caught.getType().getName();
                facts.put(key, typesOf(pta, caught));
                for (Invoke invoke : method.getIR().invokes(false).toList()) {
                    if (invoke.getInvokeExp() instanceof InvokeInstanceExp exp
                            && exp.getBase().equals(caught) && invoke.getResult() != null) {
                        facts.put(key + "/" + invoke.getMethodRef().getName(),
                                typesOf(pta, invoke.getResult()));
                    }
                }
            }
        }
        // the target field of the wrapper objects made at the call sites of each method
        JField target = Objects.requireNonNull(World.get().getClassHierarchy()
                .getClass(ITE)).getDeclaredField("target");
        for (Obj obj : pta.getObjects()) {
            if (obj.getType().getName().equals(ITE)
                    && obj.getAllocation() instanceof Invoke site) {
                facts.computeIfAbsent("wrapper/" + site.getContainer().getName(),
                                k -> Sets.newSet())
                        .addAll(pta.getPointsToSet(obj, target).stream()
                                .map(o -> o.getType().getName()).toList());
            }
        }
        return facts;
    }

    private static Set<String> typesOf(PointerAnalysisResult pta, Var var) {
        return pta.getPointsToSet(var).stream()
                .map(obj -> obj.getType().getName())
                .collect(Collectors.toCollection(Sets::newSet));
    }
}
