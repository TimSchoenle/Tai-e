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
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-openers-site-members} ({@link OpenerSiteMembers};
 * fixture {@code reflsound/EmrSiteMembers} with {@link EmrSiteMembersPlugin},
 * s120 fx63).
 */
class OpenerSiteMembersTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String SWAP = "<java.util.Collections: void swap(java.lang.Object[],int,int)>";

    private static final String NO_ARG = "<java.util.Collections: void <init>()>";

    private static final String METHODS_ON = "reflection-encapsulated-methods:jdk-rules";

    private static final String SITES_ON = OpenerSiteMembers.OPTION + ":true";

    private static final String PLUGIN = "plugins:[" + EmrSiteMembersPlugin.class.getName() + "]";

    @Test
    void theExternalizableSiteOpensOnlyANoArgConstructor() {
        PointerAnalysisResult off = run(METHODS_ON + ";" + PLUGIN);
        assertTrue(reaches(off, SWAP), "off: the site opens swap");
        assertTrue(reaches(off, NO_ARG), "off: the site opens the no-arg constructor");
        PointerAnalysisResult on = run(String.join(";", METHODS_ON, SITES_ON, PLUGIN));
        assertFalse(reaches(on, SWAP), "on: swap is no constructor without parameters");
        assertTrue(reaches(on, NO_ARG), "on: the site still opens the no-arg constructor");
    }

    @Test
    void theFactorySiteOpensOnlyAPublicNoArgConstructor() {
        EmrSiteMembersPlugin.target = EmrSiteMembersPlugin.FACTORY_SITE;
        try {
            PointerAnalysisResult off = run(METHODS_ON + ";" + PLUGIN);
            assertTrue(reaches(off, SWAP), "off: the site opens swap");
            assertTrue(reaches(off, NO_ARG), "off: the site opens the private no-arg constructor");
            PointerAnalysisResult on = run(String.join(";", METHODS_ON, SITES_ON, PLUGIN));
            assertFalse(reaches(on, SWAP), "on: swap is no constructor");
            assertFalse(reaches(on, NO_ARG), "on: the no-arg constructor is not public");
        } finally {
            EmrSiteMembersPlugin.target = EmrSiteMembersPlugin.SITE;
        }
    }

    @Test
    void theShapesAdmitWhatTheLookupsReturn() {
        run(METHODS_ON);
        ClassHierarchy h = World.get().getClassHierarchy();
        JClass collections = jreClass("java.util.Collections");
        JMethod noArg = method(collections, "void <init>()");
        JMethod swap = method(collections, "void swap(java.lang.Object[],int,int)");
        JMethod provider = method(appClass("EmrProvider"), "EmrProvider provider()");
        JMethod providerInt = method(appClass("EmrProvider"), "EmrProvider provider(int)");
        JMethod instanceProvider = method(appClass("EmrProviderInstance"), "EmrProviderInstance provider()");
        JMethod withArgs = method(appClass("EmrProviderInstance"), "void <init>(int)");
        JMethod values = method(appClass("EmrEnum"), "EmrEnum[] values()");
        JMethod valueOf = method(appClass("EmrEnum"), "EmrEnum valueOf(java.lang.String)");
        JMethod objectInit = method(jreClass("java.lang.Object"), "void <init>()");
        JMethod hiddenProvider = method(appClass("EmrHidden"), "EmrHidden provider()");
        JMethod hiddenValues = method(appClass("EmrHidden"), "java.lang.Object[] values()");
        JMethod valuesInt = method(appClass("EmrEnum"), "EmrEnum[] values(int)");
        JMethod publicWithArgs = method(appClass("EmrPublicCtor"), "void <init>(int)");

        assertTrue(OpenerSiteMembers.Shape.PROVIDER.admits(provider, h), "public static provider()");
        assertFalse(OpenerSiteMembers.Shape.PROVIDER.admits(providerInt, h), "provider(int)");
        assertFalse(OpenerSiteMembers.Shape.PROVIDER.admits(instanceProvider, h), "instance provider()");
        assertFalse(OpenerSiteMembers.Shape.PROVIDER.admits(hiddenProvider, h), "package-private provider()");
        assertFalse(OpenerSiteMembers.Shape.PROVIDER.admits(swap, h), "swap");

        assertTrue(OpenerSiteMembers.Shape.NO_ARG_CONSTRUCTOR.admits(noArg, h), "private no-arg constructor");
        assertFalse(OpenerSiteMembers.Shape.NO_ARG_CONSTRUCTOR.admits(withArgs, h), "constructor(int)");
        assertFalse(OpenerSiteMembers.Shape.NO_ARG_CONSTRUCTOR.admits(values, h), "a method without parameters");

        assertFalse(OpenerSiteMembers.Shape.PUBLIC_NO_ARG_CONSTRUCTOR.admits(noArg, h), "private constructor");
        assertFalse(OpenerSiteMembers.Shape.PUBLIC_NO_ARG_CONSTRUCTOR.admits(publicWithArgs, h),
                "public constructor(int)");
        assertFalse(OpenerSiteMembers.Shape.PUBLIC_NO_ARG_CONSTRUCTOR.admits(provider, h),
                "a public method without parameters");
        assertTrue(OpenerSiteMembers.Shape.PUBLIC_NO_ARG_CONSTRUCTOR.admits(objectInit, h), "Object()");

        assertTrue(OpenerSiteMembers.Shape.PUBLIC_NO_ARG_VALUES.admits(values, h), "values()");
        assertFalse(OpenerSiteMembers.Shape.PUBLIC_NO_ARG_VALUES.admits(valueOf, h), "valueOf(String)");
        assertFalse(OpenerSiteMembers.Shape.PUBLIC_NO_ARG_VALUES.admits(valuesInt, h), "values(int)");
        assertFalse(OpenerSiteMembers.Shape.PUBLIC_NO_ARG_VALUES.admits(hiddenValues, h), "package-private values()");

        JField field = Objects.requireNonNull(jreClass("java.lang.Thread").getDeclaredField("parkBlocker"));
        for (OpenerSiteMembers.Shape shape : List.of(OpenerSiteMembers.Shape.PROVIDER,
                OpenerSiteMembers.Shape.NO_ARG_CONSTRUCTOR, OpenerSiteMembers.Shape.PUBLIC_NO_ARG_CONSTRUCTOR,
                OpenerSiteMembers.Shape.PUBLIC_NO_ARG_VALUES)) {
            assertFalse(shape.admits(field, h), shape + " admits no field");
        }
    }

    @Test
    void theSitesApplyOnlyAtTheirPins() {
        run(METHODS_ON);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        assertNull(OpenerSiteMembers.of(hierarchy, false), "another JRE");
        OpenerSiteMembers rule = OpenerSiteMembers.of(hierarchy, true);
        assertNotNull(rule, "the JDK 17.0.21 pins of the tests' JRE (this JRE: " + Runtime.version() + ")");
        assertNotNull(rule.siteOf(setAccessibleOf(EmrSiteMembersPlugin.SITE)), "ObjectStreamClass");
        assertNotNull(rule.siteOf(setAccessibleOf(EmrSiteMembersPlugin.FACTORY_SITE)), "ReflectionFactory");
        assertNull(OpenerSiteMembers.of(hierarchy, true, OpenerSiteMembers.SITES, name -> "0"),
                "no class file has its pin");
        String osc = "java.io.ObjectStreamClass";
        OpenerSiteMembers.Site pinned = OpenerSiteMembers.SITES.stream()
                .filter(s -> s.className().equals(osc)).findFirst().orElseThrow();
        String oscDigest = pinned.pins().get(osc).iterator().next();
        assertNull(OpenerSiteMembers.of(hierarchy, true, List.of(new OpenerSiteMembers.Site(osc,
                pinned.subsignature(), pinned.shape(), Map.of(osc, Set.of(oscDigest), "java.lang.Class",
                        Set.of("1")))), name -> name.equals(osc) ? oscDigest : "0"),
                "a further class file without its pin");
        assertNull(OpenerSiteMembers.of(hierarchy, true, List.of(new OpenerSiteMembers.Site(
                "java.util.Collections", "void swap(java.lang.Object[],int,int)",
                OpenerSiteMembers.Shape.NO_ARG_CONSTRUCTOR, Map.of("java.util.Collections", Set.of("0")))),
                name -> "0"), "a method without setAccessible");
    }

    private static PointerAnalysisResult run(String extra) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                "handle-invokedynamic:true",
                extra);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", "EmrSiteMembers",
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static boolean reaches(PointerAnalysisResult pta, String callee) {
        return pta.getCallGraph().reachableMethods()
                .anyMatch(m -> m.getSignature().equals(callee));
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

    private static Invoke setAccessibleOf(String signature) {
        JMethod method = Objects.requireNonNull(World.get().getClassHierarchy().getMethod(signature), signature);
        return method.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("setAccessible"))
                .findFirst().orElseThrow();
    }
}
