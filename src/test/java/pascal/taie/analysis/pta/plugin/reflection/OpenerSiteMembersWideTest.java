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
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-openers-site-members-wide}
 * ({@link OpenerSiteMembers#WIDE_SITES}).
 */
class OpenerSiteMembersWideTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String COLLECTIONS_INIT = "<java.util.Collections: void <init>()>";

    private static final String SER_INIT = "<java.time.Ser: void <init>()>";

    private static final String SWAP = "<java.util.Collections: void swap(java.lang.Object[],int,int)>";

    private static final String WRITE_OBJECT = "<java.util.ArrayList: void writeObject(java.io.ObjectOutputStream)>";

    private static final String METHODS_ON = "reflection-encapsulated-methods:jdk-rules";

    private static final String SITES_ON = OpenerSiteMembers.OPTION + ":true";

    private static final String WIDE_ON = OpenerSiteMembers.WIDE_OPTION + ":true";

    private static final String PLUGIN = "plugins:[" + EmrSiteMembersPlugin.class.getName() + "]";

    @Test
    void theExternalizableSiteTakesOnlyExternalizableClasses() {
        feed(EmrSiteMembersPlugin.SITE, List.of(COLLECTIONS_INIT, SER_INIT));
        try {
            PointerAnalysisResult base = run(String.join(";", METHODS_ON, SITES_ON, PLUGIN));
            assertTrue(reaches(base, COLLECTIONS_INIT), "base: the site opens Collections()");
            assertTrue(reaches(base, SER_INIT), "base: the site opens Ser()");
            PointerAnalysisResult wide = run(String.join(";", METHODS_ON, SITES_ON, WIDE_ON, PLUGIN));
            assertFalse(reaches(wide, COLLECTIONS_INIT), "wide: Collections is not Externalizable");
            assertTrue(reaches(wide, SER_INIT), "wide: the site still opens Ser()");
        } finally {
            feed(EmrSiteMembersPlugin.SITE, EmrSiteMembersPlugin.MEMBERS);
        }
    }

    @Test
    void thePrivateMethodSiteTakesOnlyReadWriteObject() {
        feed(EmrSiteMembersPlugin.PRIVATE_METHOD_SITE, List.of(WRITE_OBJECT, SWAP));
        try {
            PointerAnalysisResult base = run(String.join(";", METHODS_ON, SITES_ON, PLUGIN));
            assertTrue(reaches(base, WRITE_OBJECT), "base: the site opens writeObject");
            assertTrue(reaches(base, SWAP), "base: the site opens swap");
            PointerAnalysisResult wide = run(String.join(";", METHODS_ON, SITES_ON, WIDE_ON, PLUGIN));
            assertTrue(reaches(wide, WRITE_OBJECT), "wide: the site still opens writeObject");
            assertFalse(reaches(wide, SWAP), "wide: swap is no writeObject, readObject or readObjectNoData");
        } finally {
            feed(EmrSiteMembersPlugin.SITE, EmrSiteMembersPlugin.MEMBERS);
        }
    }

    @Test
    void theWideShapesAdmitWhatTheLookupsReturn() {
        run(METHODS_ON);
        ClassHierarchy h = World.get().getClassHierarchy();
        JMethod annoValue = method("EssAnno", "java.lang.String value()");
        JMethod annoOther = method("EssAnno", "int other()");
        JMethod plainValue = method("EssPlain", "java.lang.String value()");
        JMethod ifaceValue = method("EssValueIface", "java.lang.String value()");
        JMethod recordInit = method("EssRec", "void <init>(int)");
        JMethod extInit = method("EssExt", "void <init>()");
        JMethod extInitInt = method("EssExt", "void <init>(int)");
        JMethod collectionsInit = Objects.requireNonNull(h.getMethod(COLLECTIONS_INIT));
        JMethod serInit = Objects.requireNonNull(h.getMethod(SER_INIT));
        JMethod enumValues = method("EssEnum", "EssEnum[] values()");
        JMethod ifaceValues = method("EssValues", "java.lang.Object values()");
        JMethod plainValues = method("EssPlain", "java.lang.Object values()");
        JMethod writeObject = method("EssSer", "void writeObject(java.io.ObjectOutputStream)");
        JMethod readObject = method("EssSer", "void readObject(java.io.ObjectInputStream)");
        JMethod noData = method("EssSer", "void readObjectNoData()");
        JMethod writeObjectInt = method("EssSer", "void writeObject(int)");
        JMethod notSerWriteObject = method("EssNotSer", "void writeObject(java.io.ObjectOutputStream)");
        JMethod writeReplace = method("EssSer", "java.lang.Object writeReplace()");
        JMethod staticResolve = method("EssSer", "java.lang.Object readResolve()");
        JMethod stringResolve = method("EssNotSer", "java.lang.String readResolve()");
        JField suid = field("EssSer", "serialVersionUID");
        JField notSerSuid = field("EssNotSer", "serialVersionUID");
        JField spf = field("EssSer", "serialPersistentFields");
        JField notSerSpf = field("EssNotSer", "serialPersistentFields");
        JField jfrTracing = field("EssSer", "jfrTracing");

        admits(OpenerSiteMembers.Shape.ANNOTATION_VALUE, h, List.of(annoValue),
                List.of(annoOther, plainValue, ifaceValue));
        admits(OpenerSiteMembers.Shape.RECORD_CONSTRUCTOR, h, List.of(recordInit), List.of(extInit));
        admits(OpenerSiteMembers.Shape.EXTERNALIZABLE_NO_ARG_CONSTRUCTOR, h, List.of(extInit, serInit),
                List.of(extInitInt, collectionsInit, recordInit));
        admits(OpenerSiteMembers.Shape.EXTERNALIZABLE_PUBLIC_NO_ARG_CONSTRUCTOR, h, List.of(extInit, serInit),
                List.of(extInitInt, collectionsInit));
        admits(OpenerSiteMembers.Shape.ENUM_VALUES, h, List.of(enumValues, ifaceValues), List.of(plainValues));
        admits(OpenerSiteMembers.Shape.SERIAL_PRIVATE_METHOD, h, List.of(writeObject, readObject, noData),
                List.of(writeObjectInt, notSerWriteObject, writeReplace));
        admits(OpenerSiteMembers.Shape.SERIAL_PRIVATE_VOID_METHOD, h, List.of(writeObject, readObject, noData),
                List.of(writeObjectInt, notSerWriteObject));
        admits(OpenerSiteMembers.Shape.INHERITABLE_REPLACE_RESOLVE, h, List.of(writeReplace, staticResolve),
                List.of(stringResolve, noData));
        admits(OpenerSiteMembers.Shape.REPLACE_RESOLVE_INSTANCE, h, List.of(writeReplace),
                List.of(staticResolve, stringResolve));
        admits(OpenerSiteMembers.Shape.SERIAL_VERSION_UID, h, List.of(suid), List.of(notSerSuid, spf));
        admits(OpenerSiteMembers.Shape.PRIVATE_SERIAL_PERSISTENT_FIELDS, h, List.of(spf), List.of(notSerSpf, suid));
        admits(OpenerSiteMembers.Shape.STATIC_SERIAL_PERSISTENT_FIELDS, h, List.of(spf, notSerSpf), List.of(suid));
        admits(OpenerSiteMembers.Shape.JFR_TRACING_FIELD, h, List.of(jfrTracing), List.of(suid));
        admits(OpenerSiteMembers.Shape.CONSTRUCTOR, h, List.of(extInitInt, recordInit), List.of(noData));
        admits(OpenerSiteMembers.Exact.of(SWAP), h, List.of(Objects.requireNonNull(h.getMethod(SWAP))),
                List.of(collectionsInit));

        // the checks the JDK code makes after the setAccessible do not narrow the shape
        JMethod looseReadObject = method("EssSerLoose", "int readObject(java.io.ObjectInputStream)");
        JMethod looseNoData = method("EssSerLoose", "void readObjectNoData()");
        JField looseSuid = field("EssSerLoose", "serialVersionUID");
        JMethod abstractReplace = method("EssAbsReplace", "java.lang.Object writeReplace()");
        JMethod privateResolve = method("EssAbsReplace", "java.lang.Object readResolve()");
        admits(OpenerSiteMembers.Shape.SERIAL_PRIVATE_METHOD, h, List.of(looseReadObject, looseNoData), List.of());
        admits(OpenerSiteMembers.Shape.SERIAL_PRIVATE_VOID_METHOD, h, List.of(),
                List.of(looseReadObject, looseNoData));
        admits(OpenerSiteMembers.Shape.INHERITABLE_REPLACE_RESOLVE, h, List.of(abstractReplace, privateResolve),
                List.of());
        admits(OpenerSiteMembers.Shape.REPLACE_RESOLVE_INSTANCE, h, List.of(privateResolve),
                List.of(abstractReplace));
        admits(OpenerSiteMembers.Shape.SERIAL_VERSION_UID, h, List.of(), List.of(looseSuid));

        // an Exact shape ignores the return type and names a member of the JDK
        admits(OpenerSiteMembers.Exact.of("<java.util.Collections: int swap(java.lang.Object[],int,int)>"), h,
                List.of(Objects.requireNonNull(h.getMethod(SWAP))), List.of());
        for (OpenerSiteMembers.Site site : OpenerSiteMembers.WIDE_SITES) {
            if (site.shape() instanceof OpenerSiteMembers.Exact exact
                    && (exact.className().equals("java.io.OptionalDataException")
                    || exact.className().equals("java.io.ObjectStreamClass"))) {
                JClass declaring = Objects.requireNonNull(h.getJREClass(exact.className()));
                assertTrue(declaring.getDeclaredMethods().stream().anyMatch(m -> exact.admits(m, h)),
                        exact + " names a member of the JDK");
            }
        }
        for (OpenerSiteMembers.Shape shape : OpenerSiteMembers.Shape.values()) {
            boolean fieldShape = shape.admits(suid, h) || shape.admits(spf, h) || shape.admits(jfrTracing, h);
            boolean methodShape = shape.admits(extInit, h) || shape.admits(noData, h) || shape.admits(writeReplace, h)
                    || shape.admits(enumValues, h) || shape.admits(annoValue, h) || shape.admits(recordInit, h);
            assertFalse(fieldShape && methodShape, shape + " admits fields and methods");
        }
    }

    @Test
    void theWideSitesApplyOnlyAtTheirPins() {
        run(METHODS_ON);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        assertNull(OpenerSiteMembers.of(hierarchy, false, false, true), "another JRE");
        OpenerSiteMembers rule = OpenerSiteMembers.of(hierarchy, true, false, true);
        assertNotNull(rule, "the JDK 17.0.21 pins of the tests' JRE (this JRE: " + Runtime.version() + ")");
        String osc = "<java.io.ObjectStreamClass: ";
        String rf = "<jdk.internal.reflect.ReflectionFactory: ";
        List<String> applied = List.of(EmrSiteMembersPlugin.SITE, EmrSiteMembersPlugin.FACTORY_SITE,
                EmrSiteMembersPlugin.PRIVATE_METHOD_SITE,
                osc + "java.lang.reflect.Method getInheritableMethod"
                        + "(java.lang.Class,java.lang.String,java.lang.Class[],java.lang.Class)>",
                osc + "java.lang.Long getDeclaredSUID(java.lang.Class)>",
                osc + "java.io.ObjectStreamField[] getDeclaredSerialFields(java.lang.Class)>",
                rf + "java.lang.invoke.MethodHandle getReplaceResolveForSerialization"
                        + "(java.lang.Class,java.lang.String)>",
                rf + "java.lang.reflect.Constructor newOptionalDataExceptionForSerialization()>",
                rf + "boolean hasStaticInitializerForSerialization(java.lang.Class)>");
        for (String site : applied) {
            assertNotNull(rule.siteOf(setAccessibleOf(site)), site);
        }
        OpenerSiteMembers.Site privateMethod = OpenerSiteMembers.WIDE_SITES.stream()
                .filter(s -> s.subsignature().contains("getPrivateMethod")).findFirst().orElseThrow();
        String oscName = "java.io.ObjectStreamClass";
        // the constructor calls getPrivateMethod: in JDK 25 itself, in JDK 17 by the action ObjectStreamClass$2
        boolean calledByAction = Objects.requireNonNull(hierarchy.getJREClass(oscName + "$2")).getDeclaredMethods().stream()
                .filter(m -> !m.isAbstract())
                .flatMap(m -> m.getIR().invokes(false))
                .anyMatch(i -> i.getMethodRef().getName().equals("getPrivateMethod"));
        assertEquals(Runtime.version().feature() < 25, calledByAction, "the caller of getPrivateMethod");
        assertEquals(calledByAction, OpenerSiteMembers.of(hierarchy, true, List.of(new OpenerSiteMembers.Site(oscName,
                        privateMethod.subsignature(), privateMethod.shape(),
                        Map.of(oscName, privateMethod.pins().get(oscName)), true)),
                        OpenerSiteMembersWideTest::digestOfOsc) == null,
                "the site stands down exactly if ObjectStreamClass$2 calls getPrivateMethod, as it is not pinned");
        assertNotNull(OpenerSiteMembers.of(hierarchy, true, List.of(new OpenerSiteMembers.Site(oscName,
                        privateMethod.subsignature(), privateMethod.shape(),
                        Map.of(oscName, privateMethod.pins().get(oscName)), false)),
                        OpenerSiteMembersWideTest::digestOfOsc),
                "the same site without the caller check applies");
        String rfName = "jdk.internal.reflect.ReflectionFactory";
        OpenerSiteMembers.Site factory = OpenerSiteMembers.WIDE_SITES.stream()
                .filter(s -> s.subsignature().contains("newConstructorForExternalization")).findFirst().orElseThrow();
        String rfDigest = OpenerSiteMembers.REFLECTION_FACTORY_17;
        assertNull(OpenerSiteMembers.of(hierarchy, true, List.of(new OpenerSiteMembers.Site(rfName,
                        factory.subsignature(), factory.shape(), factory.pins(), true)),
                        name -> name.equals(rfName) ? rfDigest : "0"),
                "a caller-bound site of a public method");
        assertNull(OpenerSiteMembers.of(hierarchy, true, OpenerSiteMembers.WIDE_SITES, name -> "0"),
                "no class file has its pin");

        OpenerSiteMembers both = Objects.requireNonNull(OpenerSiteMembers.of(hierarchy, true, true, true));
        OpenerSiteMembers.Applied external = Objects.requireNonNull(
                both.siteOf(setAccessibleOf(EmrSiteMembersPlugin.SITE)));
        assertFalse(external.admits(Objects.requireNonNull(hierarchy.getMethod(COLLECTIONS_INIT))),
                "base + wide: the getExternalizableConstructor site takes the wide shape");
        assertTrue(external.admits(Objects.requireNonNull(hierarchy.getMethod(SER_INIT))), "Ser() still");
        assertNull(OpenerSiteMembers.of(hierarchy, true, false, false), "neither option: no site");
        String eventControl = Runtime.version().feature() < 25
                ? "6000c7134ff4a9c9cc06fc085e18a962391ab06f7b51eb0ca5ba8c09b8e0d440"
                : "26615a422c27101df460c3d8fcd62c965f9503b0643f45a688a86ad4933e157d";
        assertEquals(eventControl, OpenerSiteMembers.sha256InImage("jdk.jfr.internal.EventControl"),
                "a class file of module jdk.jfr, JDK 17.0.21 or 25.0.5 (this JRE: " + Runtime.version() + ")");
    }

    private static String digestOfOsc(String name) {
        return name.equals("java.io.ObjectStreamClass")
                ? OpenerSiteMembers.OBJECT_STREAM_CLASS_17 : "0";
    }

    private static void admits(OpenerSiteMembers.MemberShape shape, ClassHierarchy h,
                               List<? extends ClassMember> yes, List<? extends ClassMember> no) {
        for (ClassMember member : yes) {
            assertTrue(shape.admits(member, h), shape + " admits " + member);
        }
        for (ClassMember member : no) {
            assertFalse(shape.admits(member, h), shape + " rejects " + member);
        }
    }

    private static void feed(String target, List<String> members) {
        EmrSiteMembersPlugin.target = target;
        EmrSiteMembersPlugin.members = members;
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
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", "EmrSiteShapes",
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static boolean reaches(PointerAnalysisResult pta, String callee) {
        return pta.getCallGraph().reachableMethods()
                .anyMatch(m -> m.getSignature().equals(callee));
    }

    private static JClass appClass(String name) {
        return Objects.requireNonNull(World.get().getClassHierarchy().getClass(name), name);
    }

    private static JMethod method(String className, String subsignature) {
        return Objects.requireNonNull(appClass(className).getDeclaredMethod(Subsignature.get(subsignature)),
                subsignature);
    }

    private static JField field(String className, String name) {
        return Objects.requireNonNull(appClass(className).getDeclaredField(name), name);
    }

    private static Invoke setAccessibleOf(String signature) {
        JMethod method = Objects.requireNonNull(World.get().getClassHierarchy().getMethod(signature), signature);
        return method.getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("setAccessible"))
                .findFirst().orElseThrow();
    }
}
