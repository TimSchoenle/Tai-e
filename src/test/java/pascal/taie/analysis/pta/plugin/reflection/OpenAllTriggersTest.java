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

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Options {@code reflection-openers-reflective-receivers}
 * ({@link ReceiverOpeners}) and {@code reflection-openers-annotation-members}
 * ({@link AnnotationMemberOpeners}): the two sites that opened every member
 * at proxy scope (fixture {@code reflsound/EmrOpenAllTriggers} with
 * {@link EmrOpenAllPlugin}, s120 fx65).
 */
class OpenAllTriggersTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String SWAP = "<java.util.Collections: void swap(java.lang.Object[],int,int)>";

    private static final String ROTATE1 = "<java.util.Collections: void rotate1(java.util.List,int)>";

    private static final String VALUES =
            "<java.util.concurrent.TimeUnit: java.util.concurrent.TimeUnit[] $values()>";

    private static final String CHECKS_ON = "reflection-encapsulated-methods:jdk-rules;"
            + "reflection-encapsulated-fields-jdk-rules:true";

    private static final String RECEIVERS_ON = ReceiverOpeners.OPTION + ":true";

    private static final String ANNOTATION_ON = AnnotationMemberOpeners.OPTION + ":true";

    private static final String PLUGIN = "plugins:[" + EmrOpenAllPlugin.class.getName() + "]";

    private static final String MAIN = "EmrOpenAllTriggers";

    private static final String RECEIVER_MAIN = "EmrOpenAllReceiver";

    @Test
    void theReflectiveOpenerOpensOnlyItsReceivers() {
        PointerAnalysisResult off = run(RECEIVER_MAIN, CHECKS_ON);
        assertTrue(reaches(off, SWAP), "off: every member opened, swap");
        assertTrue(reaches(off, ROTATE1), "off: every member opened, rotate1");
        PointerAnalysisResult on = run(RECEIVER_MAIN, String.join(";", CHECKS_ON, RECEIVERS_ON));
        assertTrue(reaches(on, SWAP), "on: swap is the receiver, opened by the JDK caller");
        assertFalse(reaches(on, ROTATE1),
                "on: rotate1 is no receiver of the JDK caller; main, its caller, may not open it");
    }

    @Test
    void theAnnotationSiteOpensOnlyTheValidatedShape() {
        PointerAnalysisResult off = run(MAIN, CHECKS_ON + ";" + PLUGIN);
        assertTrue(reaches(off, SWAP), "off: every member opened, swap");
        assertTrue(reaches(off, ROTATE1), "off: every member opened, rotate1");
        PointerAnalysisResult on = run(MAIN, String.join(";", CHECKS_ON, ANNOTATION_ON, PLUGIN));
        assertFalse(reaches(on, SWAP), "on: swap has parameters");
        assertFalse(reaches(on, ROTATE1), "on: rotate1 has parameters");
        assertTrue(mainCalls(on, VALUES), "on: TimeUnit.$values() has the shape, opened");
        assertFalse(mainCalls(run(MAIN, CHECKS_ON), VALUES), "without the site main may not call $values()");
    }

    @Test
    void theAnnotationShapeIsWhatValidateLetsThrough() {
        run(MAIN, CHECKS_ON);
        JClass anno = appClass("EmrAnno");
        JClass shapes = appClass("EmrShapes");
        JClass collections = jreClass("java.util.Collections");
        List<JMethod> lambdas = new ArrayList<>();
        for (JMethod m : appClass("EmrOpenAllTriggers").getDeclaredMethods()) {
            if (m.getName().startsWith("lambda$")) {
                lambdas.add(m);
            }
        }
        assertEquals(1, lambdas.size(), "one lambda body");
        assertTrue(AnnotationMemberOpeners.SHAPE.test(method(anno, "int value()")), "element int value()");
        assertTrue(AnnotationMemberOpeners.SHAPE.test(method(anno, "java.lang.String[] names()")),
                "element String[] names()");
        assertTrue(AnnotationMemberOpeners.SHAPE.test(lambdas.get(0)), "a synthetic static no-arg lambda body");
        assertTrue(AnnotationMemberOpeners.SHAPE.test(method(appClass("EmrAbstract"), "int element()")),
                "a public abstract no-arg method of a class: looser than the validation, kept");
        assertFalse(AnnotationMemberOpeners.SHAPE.test(method(shapes, "java.lang.String withParam(int)")),
                "a parameter");
        assertFalse(AnnotationMemberOpeners.SHAPE.test(method(shapes, "java.lang.String withThrows()")),
                "a throws clause");
        assertFalse(AnnotationMemberOpeners.SHAPE.test(method(shapes, "void returnsVoid()")), "void");
        assertFalse(AnnotationMemberOpeners.SHAPE.test(method(shapes, "int[][] returnsMatrix()")),
                "an array of arrays");
        assertFalse(AnnotationMemberOpeners.SHAPE.test(method(shapes, "java.lang.String byDefault()")),
                "a default method");
        assertFalse(AnnotationMemberOpeners.SHAPE.test(method(collections, "void swap(java.lang.Object[],int,int)")),
                "a private static method with parameters");
        assertFalse(AnnotationMemberOpeners.SHAPE.test(method(collections, "void <init>()")), "a constructor");
    }

    @Test
    void theShapeOpensWaitingCallsAndLaterMembers() {
        run(MAIN, CHECKS_ON);
        JClass collections = jreClass("java.util.Collections");
        JMethod swap = method(collections, "void swap(java.lang.Object[],int,int)");
        JMethod rotate1 = method(collections, "void rotate1(java.util.List,int)");
        JClass caller = appClass("EmrOpenAllTriggers");
        EncapsulatedMethods check = new EncapsulatedMethods();
        List<String> ran = new ArrayList<>();
        assertFalse(check.admits(swap, caller, () -> ran.add("swap")), "swap waits");
        assertFalse(check.admits(rotate1, caller, () -> ran.add("rotate1")), "rotate1 waits");
        Invoke call = mainInvoke("invoke");
        check.openShape(m -> m == swap, call);
        assertEquals(List.of("swap"), ran, "the waiting call of the shape's member ran, the other waits");
        assertEquals(1, check.waitingCount(), "rotate1 still waits");
        assertTrue(check.admits(swap, caller, () -> ran.add("again")), "swap admitted from now on");
        assertFalse(check.admits(rotate1, caller, () -> ran.add("rotate1 again")), "rotate1 not");
        assertEquals(1, check.shapeAdmittedCount(), "swap admitted by the shape");
        assertEquals(0, check.openedCount(), "nothing opened one by one");
        assertFalse(check.isAllOpen(), "not every member");
    }

    @Test
    void theAnnotationSiteAppliesOnlyAtItsPins() {
        run(MAIN, CHECKS_ON);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        assertNull(AnnotationMemberOpeners.of(hierarchy, false), "another JRE");
        AnnotationMemberOpeners rule = AnnotationMemberOpeners.of(hierarchy, true);
        assertNotNull(rule, "the JDK 17.0.21 pins of the tests' JRE (this JRE: " + Runtime.version() + ")");
        JMethod run = Objects.requireNonNull(hierarchy.getMethod(EmrOpenAllPlugin.SITE));
        Invoke setAccessible = run.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("setAccessible"))
                .findFirst().orElseThrow();
        assertTrue(rule.isSite(setAccessible), "AnnotationInvocationHandler$1.run");
        assertFalse(rule.isSite(mainInvoke("invoke")), "another call");
        assertNull(AnnotationMemberOpeners.of(hierarchy, true, AnnotationMemberOpeners.SITES, name -> "0"),
                "no class file has its pin");
    }

    private static PointerAnalysisResult run(String main, String extra) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                "handle-invokedynamic:true",
                extra);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", main,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static boolean reaches(PointerAnalysisResult pta, String callee) {
        return pta.getCallGraph().reachableMethods()
                .anyMatch(m -> m.getSignature().equals(callee));
    }

    /**
     * @return whether main of {@link #MAIN} has a call edge to {@code callee}
     */
    private static boolean mainCalls(PointerAnalysisResult pta, String callee) {
        JMethod main = method(appClass(MAIN), "void main(java.lang.String[])");
        return pta.getCallGraph().getCalleesOfM(main).stream()
                .anyMatch(m -> m.getSignature().equals(callee));
    }

    private static Invoke mainInvoke(String name) {
        JMethod main = method(appClass(MAIN), "void main(java.lang.String[])");
        return main.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals(name)
                        && i.getMethodRef().getDeclaringClass().getName().startsWith("java.lang.reflect."))
                .findFirst().orElseThrow();
    }

    private static JClass jreClass(String name) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getJREClass(name), name);
    }

    private static JClass appClass(String name) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getClass(name), name);
    }

    private static JMethod method(JClass clazz, String subsignature) {
        return Objects.requireNonNull(clazz.getDeclaredMethod(Subsignature.get(subsignature)), subsignature);
    }
}
