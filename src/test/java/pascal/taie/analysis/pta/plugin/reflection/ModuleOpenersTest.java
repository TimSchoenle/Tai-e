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
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.ClassType;

import java.lang.module.ModuleDescriptor;
import java.util.List;
import java.util.Objects;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-openers-module-precise} ({@link ModuleOpeners}).
 * The openers of the fixtures are classes of java.desktop and java.base
 * (compiled with {@code --patch-module}, see
 * {@code pta/emrmodules-src/EmrModules.java}).
 */
class ModuleOpenersTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/emrmodules";

    private static final String SWAP = "<java.util.Collections: void swap(java.lang.Object[],int,int)>";

    private static final String REGISTER = "<java.lang.ClassLoader: boolean registerAsParallelCapable()>";

    private static final String METHODS_ON = "reflection-encapsulated-methods:jdk-rules";

    private static final String FIELDS_ON = "reflection-encapsulated-fields-jdk-rules:true";

    private static final String MODULES_ON = ModuleOpeners.OPTION + ":true";

    @Test
    void aJdkCallerOfAnotherModuleDoesNotOpenAPrivateMethodOfJavaBase() {
        assertTrue(reaches(run("EmrModules", METHODS_ON), SWAP), "off");
        assertFalse(reaches(run("EmrModules", METHODS_ON + ";" + MODULES_ON), SWAP), "on");
    }

    @Test
    void aJdkCallerOfAnotherModuleDoesNotOpenAPackagePrivateFieldOfJavaBase() {
        assertTrue(holdsBlocker(run("EmrModules", FIELDS_ON), "sun.awt.EmrDesktopOpener"), "off");
        assertFalse(holdsBlocker(run("EmrModules", FIELDS_ON + ";" + MODULES_ON),
                "sun.awt.EmrDesktopOpener"), "on");
    }

    @Test
    void aJdkCallerOfAnotherModuleOpensAProtectedStaticMethodOfASuperclass() {
        // ClassLoader subclasses of the JDK call it directly: check the reflective edge of EmrProtected
        PointerAnalysisResult pta = run("EmrProtected", METHODS_ON + ";" + MODULES_ON);
        assertTrue(pta.getCallGraph().edges()
                .anyMatch(e -> e.getCallSite().getContainer().getDeclaringClass().getName().equals("EmrProtected")
                        && e.getCallee().getSignature().equals(REGISTER)));
    }

    @Test
    void aCallerOfJavaBaseOpensAPrivateMethodAndFieldInItsOwnModule() {
        assertTrue(reaches(run("EmrBase", METHODS_ON + ";" + MODULES_ON), SWAP), "method");
        assertTrue(holdsBlocker(run("EmrBase", FIELDS_ON + ";" + MODULES_ON),
                "sun.nio.ch.EmrBaseOpener"), "field");
    }

    @Test
    void theDescriptorsDecideWhoOpens() {
        ModuleOpeners check = ModuleOpeners.of(List.of(
                ModuleDescriptor.newModule("m.base").packages(Set.of("java.lang")).build(),
                ModuleDescriptor.newModule("m.a").packages(Set.of("q.a", "q.b"))
                        .opens(Set.of(), "q.a", Set.of("m.b")).build(),
                ModuleDescriptor.newModule("m.b").packages(Set.of("p.b")).build(),
                ModuleDescriptor.newModule("m.c").packages(Set.of("p.c")).build(),
                ModuleDescriptor.newModule("m.d").packages(Set.of("q.d")).opens("q.d").build(),
                ModuleDescriptor.newOpenModule("m.e").packages(Set.of("q.e")).build()));
        assertTrue(check.opensAny("unnamed.p", "q.e"), "open module, unnamed caller");
        assertTrue(check.opensAny("p.c", "q.e"), "open module, named caller");
        assertTrue(check.opensAny("p.b", "q.a"), "qualified opens to the caller's module");
        assertFalse(check.opensAny("p.c", "q.a"), "qualified opens to another module");
        assertFalse(check.opensAny("p.b", "q.b"), "package not opened");
        assertTrue(check.opensAny("q.b", "q.a"), "same module");
        assertTrue(check.opensAny("java.lang", "q.b"), "the module of java.lang");
        assertFalse(check.opensAny("unnamed.p", "q.b"), "unnamed caller, package not opened");
        assertFalse(check.opensAny("unnamed.p", "q.a"), "unnamed caller, qualified opens");
        assertTrue(check.opensAny("unnamed.p", "q.d"), "unqualified opens");
        assertTrue(check.opensAny("p.c", "q.unknown"), "package of no module");
    }

    @Test
    void theSystemModulesAreRead() {
        assertNull(ModuleOpeners.of(false), "another JRE");
        ModuleOpeners check = ModuleOpeners.of(true);
        assertNotNull(check);
        assertFalse(check.opensAny("sun.awt", "java.util"), "java.desktop -> java.base");
        assertTrue(check.opensAny("sun.nio.ch", "java.util"), "java.base -> java.base");
        assertTrue(check.opensAny("sun.nio.ch", "java.awt"), "java.base -> java.desktop");
        assertTrue(check.opensAny("sun.tools.jconsole", "javax.swing.plaf.basic"),
                "qualified opens of java.desktop to jdk.jconsole");
        assertFalse(check.opensAny("com.sun.jndi.ldap", "javax.swing.plaf.basic"),
                "java.naming -> java.desktop");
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
     * @return whether Thread.parkBlocker of any base holds an object of
     * {@code className}
     */
    private static boolean holdsBlocker(PointerAnalysisResult pta, String className) {
        JField field = Objects.requireNonNull(Objects.requireNonNull(
                World.get().getClassHierarchy().getJREClass("java.lang.Thread"))
                .getDeclaredField("parkBlocker"));
        return pta.getObjects().stream()
                .filter(base -> base.getType() instanceof ClassType type
                        && World.get().getTypeSystem().isSubtype(field.getDeclaringClass().getType(), type))
                .flatMap(base -> pta.getPointsToSet(base, field).stream())
                .anyMatch(obj -> obj.getType().getName().equals(className));
    }
}
