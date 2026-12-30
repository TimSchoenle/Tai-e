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

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;

import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code class-start-exceptions}: what a handler around each place that
 * may start a class holds. Fixture {@code classstarts/ClassStarts}, whose
 * classes all fail to start. The sets are exact over the classes of the
 * fixture: too few is a lost exception, too many is a place that hands over
 * what it does not start. The option off is the control.
 * <p>
 * What is compared are objects: the error of one class is not that of
 * another, and an error that the program makes itself is neither. Errors for
 * the classes of the JDK, such as {@code Throwable}, are not compared.
 */
class ClassStartExceptionsTest {

    private static final String MAIN = "ClassStarts";

    private static final String FIRST = "java.lang.ExceptionInInitializerError";

    private static final String LATER = "java.lang.NoClassDefFoundError";

    /**
     * Per handler, {@code method} or {@code method#n} for the n-th of several:
     * {@code first X} and {@code later X} for the errors of the first and of a
     * later use of X, {@code own Error} for one that the program makes
     * itself, and the name of each other class of the fixture.
     */
    private static final Map<String, Set<String>> EXPECTED = new TreeMap<>(Map.ofEntries(
            both("staticCall", "Called"),
            Map.entry("withError", Set.of("first WithError", "later WithError", "Fatal")),
            both("throughTheClassBelow", "Above"),
            both("creation", "Made"),
            both("staticRead", "Read"),
            both("staticWrite", "Written"),
            both("startOfASuperclass", "Parent"),
            // the interface without a body of its own does not start with the class
            both("startOfAnInterface", "WithBody"),
            // an interface starts none above it
            both("interfaceBelowAnother", "Sub"),
            // the code of the class itself is never the first use
            Map.entry("inside", Set.of("later Own")),
            both("startInAStart", "Outer", "Inner"),
            both("noStart"),
            both("aroundAnother#0"),
            Map.entry("aroundAnother#1", Set.of("first Around")),
            Map.entry("aroundAnother#2", Set.of("later Around")),
            both("constant"),
            both("literal"),
            both("array"),
            both("checkedException", "Sneaky"),
            both("byTheJvm", "ByJvm"),
            both("overAVirtualCall", "Virtual"),
            both("reference"),
            both("runs", "Referenced"),
            both("byName", "Named"),
            both("byNameOnly"),
            both("invoked", "Invoked"),
            both("wrongNumberOfArguments", "Miscounted"),
            both("constructed", "Constructed"),
            both("abstractConstructed"),
            // only the cast tells the class
            both("byCast", "ByCast"),
            both("byCastOfClass", "ByCastOfClass"),
            both("accessed", "Accessed"),
            both("enumSet", "One"),
            both("enumValueOf", "Two"),
            both("streamClass", "Stored"),
            both("proxy", "Proxied"),
            both("twoStarts#0", "Left"),
            both("twoStarts#1", "Right"),
            both("twoTogether", "Left", "Right"),
            both("twice", "Again"),
            both("siblings#0", "Shared"),
            both("siblings#1", "Shared", "SiblingTwo"),
            both("bareThrowable", "ByBare"),
            Map.entry("insideInterface", Set.of("later OwnInterface")),
            Map.entry("besideErrorsOfItsOwn", Set.of("first Hidden", "later Hidden",
                    "own ExceptionInInitializerError", "own NoClassDefFoundError")),
            both("invokedOnTheInterface", "Called2"),
            both("handleMade"),
            // LOST: a call through a method handle has no edge here; in the
            // JVM both errors of Handled arrive
            both("handleCalled")));

    /**
     * The handlers around a call into the JDK. With the bodies of the JDK
     * analysed these hold more: the reflective calls inside of it have the
     * members and classes of all their callers.
     */
    private static final Set<String> THROUGH_THE_JDK = Set.of("byName", "byNameOnly", "invoked",
            "wrongNumberOfArguments", "constructed", "abstractConstructed", "byCast", "byCastOfClass", "accessed",
            "enumSet", "enumValueOf", "streamClass", "proxy", "invokedOnTheInterface",
            "handleMade", "handleCalled");

    /**
     * Without the bodies of the JDK: only the places themselves.
     */
    private static Facts on;

    private static Facts perObject;

    private static Facts off;

    private static Facts withJdk;

    /**
     * @param handlers what each handler of the fixture holds
     * @param causes   what the cause of each error made for a class of the
     *                 fixture holds
     * @param messages the size of the message of each such error, and of what
     *                 {@code getMessage} gives in {@code staticCall}
     * @param wrapped  what the InvocationTargetExceptions of the reflective
     *                 calls in the fixture hold
     */
    private record Facts(Map<String, Set<String>> handlers, Map<String, Set<String>> causes,
                         Map<String, Integer> messages, Set<String> wrapped) {
    }

    private static Map.Entry<String, Set<String>> both(String handler, String... classes) {
        return Map.entry(handler, Arrays.stream(classes)
                .flatMap(cls -> List.of("first " + cls, "later " + cls).stream())
                .collect(Collectors.toSet()));
    }

    @BeforeAll
    static void analyse() {
        on = facts("cs:ci", true, true);
        perObject = facts("cs:1-obj", true, true);
        off = facts("cs:ci", false, true);
        withJdk = facts("cs:ci", true, false);
    }

    @Test
    void eachHandlerHoldsExactlyWhatTheStartHandsToItsPlace() {
        assertSame(EXPECTED, on.handlers());
    }

    @Test
    void theSameUnderContexts() {
        assertSame(EXPECTED, perObject.handlers());
    }

    @Test
    void nothingIsLostWithTheJdkAndNoHandlerAwayFromItHoldsMore() {
        withJdk.handlers().forEach((handler, held) -> {
            Set<String> expected = EXPECTED.get(handler);
            if (THROUGH_THE_JDK.contains(handler)) {
                assertTrue(held.containsAll(expected), handler + " " + held);
            } else {
                assertEquals(expected, held, handler);
            }
        });
        assertEquals(on.causes().get("first Called"), withJdk.causes().get("first Called"));
    }

    @Test
    void withoutTheOptionNoHandlerHoldsAnything() {
        assertEquals(EXPECTED.keySet(), off.handlers().keySet());
        off.handlers().forEach((handler, held) -> assertEquals(EXPECTED.get(handler).stream()
                .filter(name -> name.startsWith("own ")).collect(Collectors.toSet()), held, handler));
        assertEquals(Map.of(), off.causes());
    }

    @Test
    void theCauseOfTheFirstErrorIsWhatTheStartLetsOutAndNoError() {
        assertEquals(Set.of("Failure"), on.causes().get("first Called"));
        assertEquals(Set.of("Checked"), on.causes().get("first Sneaky"));
        assertEquals(Set.of("Failure"), on.causes().get("first Virtual"));
        assertEquals(Set.of("Bare"), on.causes().get("first ByBare"));
        // an Error goes on as it is: no wrapper of an Error or of a wrapper
        assertEquals(Set.of(), on.causes().get("first WithError"));
        assertEquals(Set.of(), on.causes().get("first Outer"));
        // the JVM's own exception is not seen: the error is there all the same
        assertEquals(Set.of(), on.causes().get("first ByJvm"));
    }

    /**
     * Wider than the JVM on purpose: there the cause of the later error has no
     * cause itself.
     */
    @Test
    void theCauseOfTheLaterErrorIsTheFirstOne() {
        on.causes().forEach((error, cause) -> {
            if (error.startsWith("later ")) {
                assertEquals(Set.of("first " + error.substring(6)), cause, error);
            }
        });
    }

    @Test
    void bothErrorsHaveAMessage() {
        assertFalse(on.messages().isEmpty());
        // the call of getMessage has a body only with the JDK
        withJdk.messages().forEach((error, size) -> assertTrue(size > 0, error));
        assertTrue(withJdk.messages().containsKey("getMessage"));
    }

    /**
     * Constructor.newInstance lets the errors of a start out as they are; only
     * what the constructor itself throws comes inside another exception.
     */
    @Test
    void noErrorOfAStartIsInAnInvocationTargetException() {
        assertEquals(Set.of("Checked"), on.wrapped());
        assertEquals(Set.of("Checked"), perObject.wrapped());
    }

    @Test
    void placeholdersOfMembersAreRefused() {
        Throwable refused = assertThrows(RuntimeException.class, () -> Main.main(
                "-cp", "src/test/resources/pta/classstarts", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=implicit-entries:false;class-start-exceptions:true"
                        + ";reflection-inference:string-constant;reflection-members:true"
                        + ";reflection-members-lazy:1"));
        while (refused.getCause() != null && !(refused instanceof ConfigException)) {
            refused = refused.getCause();
        }
        assertTrue(refused.getMessage().startsWith("class-start-exceptions does not work"),
                refused.toString());
    }

    private static void assertSame(Map<String, Set<String>> expected, Map<String, Set<String>> held) {
        StringBuilder wrong = new StringBuilder();
        assertEquals(expected.keySet(), held.keySet());
        expected.forEach((handler, set) -> {
            Set<String> lost = new TreeSet<>(set);
            lost.removeAll(held.get(handler));
            Set<String> more = new TreeSet<>(held.get(handler));
            more.removeAll(set);
            if (!lost.isEmpty() || !more.isEmpty()) {
                wrong.append(handler).append(": lost ").append(lost)
                        .append(", too many ").append(more).append("; ");
            }
        });
        assertEquals("", wrong.toString());
    }

    private static Facts facts(String contexts, boolean isOn, boolean onlyApp) {
        Main.main("-cp", "src/test/resources/pta/classstarts", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=" + String.join(";", contexts,
                        "implicit-entries:false", "only-app:" + onlyApp,
                        "distinguish-string-constants:all", "merge-exception-objects:false",
                        "reflection-inference:string-constant",
                        "reflection-members:true", "proxy-classes:true",
                        "reflection-unresolved-cast-instances:64",
                        "initialize-default-superinterfaces:true",
                        "collect-throw-results:false",
                        "class-start-exceptions:" + isOn));
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> handlers = new TreeMap<>();
        Map<String, Integer> messages = new TreeMap<>();
        for (String name : List.of(MAIN, MAIN + "$Own", MAIN + "$OwnInterface")) {
            JClass cls = Objects.requireNonNull(World.get().getClassHierarchy().getClass(name));
            for (JMethod method : cls.getDeclaredMethods()) {
                if (method.isAbstract() || method.getName().equals("main")) {
                    continue;
                }
                List<Var> caught = method.getIR().stmts()
                        .filter(Catch.class::isInstance)
                        .map(stmt -> ((Catch) stmt).getExceptionRef()).toList();
                for (int i = 0; i < caught.size(); ++i) {
                    handlers.put(caught.size() == 1 ? method.getName() : method.getName() + "#" + i,
                            pta.getPointsToSet(caught.get(i)).stream()
                                    .map(ClassStartExceptionsTest::name)
                                    .filter(Objects::nonNull)
                                    .collect(Collectors.toSet()));
                }
                if (isOn && method.getName().equals("staticCall")) {
                    method.getIR().invokes(false)
                            .filter(call -> call.getInvokeExp() instanceof InvokeInstanceExp exp
                                    && caught.contains(exp.getBase()) && call.getResult() != null)
                            .forEach(call -> messages.put("getMessage",
                                    pta.getPointsToSet(call.getResult()).size()));
                }
            }
        }
        JClass throwable = Objects.requireNonNull(
                World.get().getClassHierarchy().getJREClass("java.lang.Throwable"));
        JField cause = Objects.requireNonNull(throwable.getDeclaredField("cause"));
        JField message = Objects.requireNonNull(throwable.getDeclaredField("detailMessage"));
        Map<String, Set<String>> causes = new TreeMap<>();
        for (Obj obj : pta.getObjects()) {
            String name = name(obj);
            if (name != null && obj.getAllocation() instanceof JClass) {
                causes.put(name, pta.getPointsToSet(obj, cause).stream()
                        .map(ClassStartExceptionsTest::name)
                        .collect(Collectors.toSet()));
                messages.put(name, pta.getPointsToSet(obj, message).size());
            }
        }
        JClass wrapper = Objects.requireNonNull(World.get().getClassHierarchy()
                .getJREClass("java.lang.reflect.InvocationTargetException"));
        JField target = Objects.requireNonNull(wrapper.getDeclaredField("target"));
        Set<String> wrapped = pta.getObjects().stream()
                .filter(obj -> obj.getType().equals(wrapper.getType()) && obj.getContainerMethod()
                        .filter(method -> method.getDeclaringClass().getName().startsWith(MAIN)).isPresent())
                .flatMap(obj -> pta.getPointsToSet(obj, target).stream())
                .map(ClassStartExceptionsTest::name).filter(Objects::nonNull)
                .collect(Collectors.toSet());
        return new Facts(handlers, causes, messages, wrapped);
    }

    /**
     * @return the short name of an exception that a class of the fixture
     * throws or fails with, null for every other object
     */
    private static String name(Obj obj) {
        String type = obj.getType().getName();
        if (obj.getAllocation() instanceof JClass failed) {
            if (!failed.getName().startsWith(MAIN)) {
                return null;
            }
            String cls = failed.getName().substring(MAIN.length() + 1);
            return type.equals(FIRST) ? "first " + cls : type.equals(LATER) ? "later " + cls : null;
        }
        if ((type.equals(FIRST) || type.equals(LATER)) && obj.getContainerMethod()
                .filter(method -> method.getDeclaringClass().getName().startsWith(MAIN)).isPresent()) {
            return "own " + type.substring("java.lang.".length());
        }
        return type.startsWith(MAIN + "$") ? type.substring(MAIN.length() + 1) : null;
    }
}
