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
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.frontend.java.JavaWorldBuilder;
import pascal.taie.frontend.soot.SootWorldBuilder;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.ClassType;

import java.lang.module.ModuleDescriptor;
import java.lang.module.ModuleFinder;
import java.util.List;
import java.util.Objects;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * Option {@code reflection-jdk-by-module} ({@link JdkByModule}): the opener
 * of the fixtures, {@code com.sun.fxjdk.FxjOpener}, is a class of the class
 * path in a {@code com.sun.} package, as {@code com.sun.jna.*} is (s120
 * fx64).
 */
class JdkByModuleTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String SWAP = "<java.util.Collections: void swap(java.lang.Object[],int,int)>";

    private static final String METHODS_ON = "reflection-encapsulated-methods:jdk-rules";

    private static final String FIELDS_ON = "reflection-encapsulated-fields-jdk-rules:true";

    private static final String JDK_ON = JdkByModule.OPTION + ":true";

    private static final String MODULES_ON = ModuleOpeners.OPTION + ":true";

    @Test
    void aClassPathCallerInAComSunPackageDoesNotOpenAPrivateJavaMethod() {
        assertTrue(reaches(run("FxjDirect", METHODS_ON), SWAP), "off");
        assertFalse(reaches(run("FxjDirect", METHODS_ON + ";" + JDK_ON), SWAP), "on");
    }

    /**
     * The array and the reflective call open by the caller's class also
     * under option {@code reflection-openers-module-precise}, which decides
     * only single members.
     */
    @ParameterizedTest
    @ValueSource(strings = {"FxjArray", "FxjReflective"})
    void anArrayOrAReflectiveCallOfAClassPathCallerOpensOnlyWhatItsClassMay(String main) {
        assertTrue(reaches(run(main, METHODS_ON), SWAP), "off");
        assertFalse(reaches(run(main, METHODS_ON + ";" + JDK_ON), SWAP), "on");
        assertTrue(reaches(run(main, METHODS_ON + ";" + MODULES_ON), SWAP), "module-precise, off");
        assertFalse(reaches(run(main, METHODS_ON + ";" + MODULES_ON + ";" + JDK_ON), SWAP),
                "module-precise, on");
    }

    /**
     * Under option {@code reflection-openers-reflective-receivers} the
     * reflective call opens its receiver with the class of the Method.invoke
     * call as caller: that class too counts as a class of the JDK only by
     * this option's rule (merge of s120 fx64 and fx65).
     */
    @Test
    void aReflectiveReceiverOfAClassPathCallerOpensOnlyWhatItsClassMay() {
        String receivers = METHODS_ON + ";" + ReceiverOpeners.OPTION + ":true";
        assertTrue(reaches(run("FxjReflective", receivers), SWAP), "receivers, off");
        assertFalse(reaches(run("FxjReflective", receivers + ";" + JDK_ON), SWAP), "receivers, on");
    }

    @Test
    void aClassPathCallerInAComSunPackageDoesNotOpenAPackagePrivateJavaField() {
        String[] blocker = {"java.lang.Thread", "parkBlocker", "FxjBlocker"};
        assertTrue(holds(run("FxjField", FIELDS_ON), blocker), "off");
        assertFalse(holds(run("FxjField", FIELDS_ON + ";" + JDK_ON), blocker), "on");
    }

    /**
     * {@code sun.reflect.misc.Trampoline} is read from the JRE: without
     * option {@code reflection-trampoline-unnamed} it stays a JDK opener.
     */
    @Test
    void aClassOfTheJreStaysAJdkOpener() {
        String[] blocker = {"java.lang.Thread", "parkBlocker", "EmrBlocker"};
        assertTrue(holds(run("EmrTrampolineField", FIELDS_ON + ";" + JDK_ON), blocker));
    }

    /**
     * A class of the class path in a package of a named module of the JDK
     * ({@code sun.awt}, java.desktop) stays a class of the JDK: the runtime
     * loads that package from its module.
     */
    @Test
    void theOriginAndTheModulePackagesDecide() {
        assumeTrue(ModuleFinder.ofSystem().find("java.desktop").isPresent(), "the test JDK has java.desktop");
        Main.buildWorld("-cp", ROOT, "-cp", DIR, "-cp", ROOT + "/emrmodules",
                "--input-classes", "com.sun.fxjdk.FxjOpener,sun.awt.EmrDesktopOpener,java.util.Collections");
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        JClass opener = Objects.requireNonNull(hierarchy.getClass("com.sun.fxjdk.FxjOpener"));
        JClass desktop = Objects.requireNonNull(hierarchy.getClass("sun.awt.EmrDesktopOpener"));
        JClass collections = Objects.requireNonNull(hierarchy.getJREClass("java.util.Collections"));
        assertTrue(opener.isApplication() && desktop.isApplication(), "class path");
        assertFalse(collections.isApplication(), "JRE");
        JdkByModule rule = Objects.requireNonNull(JdkByModule.of(JavaWorldBuilder.class, true, true));
        assertFalse(rule.isJdk(opener), "class path, package of no module");
        assertTrue(rule.isJdk(desktop), "class path, package of java.desktop");
        assertTrue(rule.isJdk(collections), "JRE");
        assertFalse(JdkByModule.of(List.of(ModuleDescriptor.newModule("m").packages(Set.of("p")).build()))
                .isJdk(desktop), "descriptors without sun.awt");
    }

    @Test
    void theRuleStandsDownWithoutTheJavaFrontendTheCurrentJreOrTheFieldRules() {
        assertNotNull(JdkByModule.of(JavaWorldBuilder.class, true, true), "Java frontend, current JRE");
        assertNull(JdkByModule.of(JavaWorldBuilder.class, false, true), "another JRE");
        assertNull(JdkByModule.of(SootWorldBuilder.class, true, true), "Soot frontend");
        assertNull(JdkByModule.of(null, true, true), "no builder");
        assertNull(JdkByModule.of(JavaWorldBuilder.class, true, false), "plain encapsulated fields");
    }

    private static PointerAnalysisResult run(String main, String extra) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                "handle-invokedynamic:true",
                "reflection-trampoline-bounce:true")
                + (extra.isEmpty() ? "" : ";" + extra);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", main,
                "--input-classes", MethodUtilRelay.UTIL,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static boolean reaches(PointerAnalysisResult pta, String callee) {
        return pta.getCallGraph().reachableMethods()
                .anyMatch(m -> m.getSignature().equals(callee));
    }

    /**
     * @return whether instance field {@code c[0]#c[1]} of any base holds an
     * object of class {@code c[2]}
     */
    private static boolean holds(PointerAnalysisResult pta, String[] c) {
        JField field = Objects.requireNonNull(Objects.requireNonNull(
                World.get().getClassHierarchy().getJREClass(c[0])).getDeclaredField(c[1]));
        return pta.getObjects().stream()
                .filter(base -> base.getType() instanceof ClassType type
                        && World.get().getTypeSystem().isSubtype(field.getDeclaringClass().getType(), type))
                .flatMap(base -> pta.getPointsToSet(base, field).stream())
                .anyMatch(obj -> obj.getType().getName().equals(c[2]));
    }
}
