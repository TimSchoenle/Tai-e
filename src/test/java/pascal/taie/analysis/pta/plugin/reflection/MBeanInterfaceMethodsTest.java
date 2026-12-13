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
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.util.collection.Sets;

import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * Option {@code reflection-mbean-interface-methods} (fixture
 * {@code reflsound/MBeanIfaceMethods}): the Method parameter of
 * StandardMBeanIntrospector#invokeM2 and of the ConvertingMethod
 * constructor, and so its field {@code method}, keep only member objects of
 * public methods declared by an interface.
 */
class MBeanInterfaceMethodsTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String MAIN = "MBeanIfaceMethods";

    private static final Set<String> KEPT = Set.of(
            "<java.lang.Runnable: void run()>",
            "<MBeanIfaceMethods$Api: void ping()>",
            "<MBeanIfaceMethods$Api: void make()>");

    private static final Set<String> DROPPED = Set.of(
            "<MBeanIfaceMethods$Api: void hidden()>",
            "<java.lang.Object: java.lang.String toString()>",
            "<MBeanIfaceMethods: void work()>");

    @Test
    void offEveryMethodReachesTheThreePlaces() {
        PointerAnalysisResult off = run(false);
        for (Set<String> members : places(off)) {
            assertTrue(members.containsAll(KEPT), members::toString);
            assertTrue(members.containsAll(DROPPED), members::toString);
        }
    }

    @Test
    void onOnlyPublicInterfaceMethodsReachTheThreePlaces() {
        run(false);
        assumeRuleIsOn();
        PointerAnalysisResult on = run(true);
        for (Set<String> members : places(on)) {
            assertEquals(KEPT, members);
        }
    }

    @Test
    void onKeepsNoEdgeTheOffRunLacks() {
        Set<String> off = edges(run(false));
        assumeRuleIsOn();
        Set<String> on = edges(run(true));
        assertTrue(off.containsAll(on));
    }

    @Test
    void eachStandDownHasItsReason() {
        run(false);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        List<Map<String, String>> pins = MBeanInterfaceMethods.PINS;
        assertEquals("the world does not read the JDK the analysis runs on",
                MBeanInterfaceMethods.standDownReason(hierarchy, false, pins));
        List<Map<String, String>> other = List.of(Map.of(MBeanInterfaceMethods.PACKAGE_DIGEST, "0"));
        assertTrue(Objects.requireNonNull(MBeanInterfaceMethods.standDownReason(hierarchy, true, other))
                .startsWith("the class files differ from every pin"));
        String reason = MBeanInterfaceMethods.standDownReason(hierarchy, true, pins);
        assumeTrue(reason == null, "not a pinned JDK: " + reason);
    }

    /**
     * Skips a test of the rule's effect on a JDK whose class files differ from
     * the pins (the rule stands down there); call after a run.
     */
    private static void assumeRuleIsOn() {
        String reason = MBeanInterfaceMethods.standDownReason(World.get().getClassHierarchy(), true,
                MBeanInterfaceMethods.PINS);
        assumeTrue(reason == null, "the rule stands down: " + reason);
    }

    private static PointerAnalysisResult run(boolean on) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                MBeanInterfaceMethods.OPTION + ":" + on);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "--input-classes", MBeanInterfaceMethods.STANDARD + "," + MBeanInterfaceMethods.CONVERTING,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return the members denoted by the member objects of the three places:
     * invokeM2's Method parameter, the ConvertingMethod constructor's
     * parameter, and the field method of every ConvertingMethod object
     */
    private static List<Set<String>> places(PointerAnalysisResult pta) {
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        JMethod invokeM2 = declared(hierarchy, MBeanInterfaceMethods.STANDARD, MBeanInterfaceMethods.INVOKE_M2);
        JMethod constructor = declared(hierarchy, MBeanInterfaceMethods.CONVERTING,
                MBeanInterfaceMethods.CONSTRUCTOR);
        JClass converting = constructor.getDeclaringClass();
        JField field = Objects.requireNonNull(converting.getDeclaredField(MBeanInterfaceMethods.FIELD));
        Set<String> fieldMembers = Sets.newOrderedSet();
        for (Obj obj : pta.getObjects()) {
            if (obj.getType() == converting.getType()) {
                fieldMembers.addAll(members(pta.getPointsToSet(obj, field)));
            }
        }
        assertFalse(fieldMembers.isEmpty(), "no ConvertingMethod object holds a member");
        return List.of(members(pta.getPointsToSet(invokeM2.getIR().getParam(0))),
                members(pta.getPointsToSet(constructor.getIR().getParam(0))), fieldMembers);
    }

    private static JMethod declared(ClassHierarchy hierarchy, String className, String subsignature) {
        JClass c = Objects.requireNonNull(hierarchy.getJREClass(className), className);
        return Objects.requireNonNull(c.getDeclaredMethod(Subsignature.get(subsignature)), subsignature);
    }

    private static Set<String> members(Collection<Obj> objs) {
        return objs.stream()
                .filter(o -> o.getAllocation() instanceof ClassMember)
                .map(o -> ((ClassMember) o.getAllocation()).getSignature())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(e -> e.getCallSite() + " -> " + e.getCallee().getSignature())
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }
}
