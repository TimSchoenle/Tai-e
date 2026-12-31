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

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;

import java.io.IOException;
import java.net.URI;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.NoSuchFileException;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * Options {@code reflection-encapsulated-methods:jdk-rules},
 * {@code reflection-trampoline-unnamed} and
 * {@code reflection-getters-model-return-named} (fixture
 * {@code reflsound/EncapsulatedMethodRules}, s120 fx55; Emr* fixtures).
 */
class EncapsulatedMethodsTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String SWAP = "<java.util.Collections: void swap(java.lang.Object[],int,int)>";

    private static final String SET_SIGNERS = "<java.lang.Class: void setSigners(java.lang.Object[])>";

    private static final String GET_DECLARED_METHOD =
            "java.lang.reflect.Method getDeclaredMethod(java.lang.String,java.lang.Class[])";

    private static final String EMPTY_NAVIGABLE_MAP =
            "<java.util.Collections: java.util.NavigableMap emptyNavigableMap()>";

    private static final String COLLECTIONS_INIT = "<java.util.Collections: void <init>()>";

    private static final String PEEK =
            "<java.util.concurrent.ForkJoinTask: java.util.concurrent.ForkJoinTask peekNextLocalTask()>";

    private static final String FIELD_SET_ACCESSIBLE = "<java.lang.reflect.Field: void setAccessible(boolean)>";

    private static final String METHODS_ON = "reflection-encapsulated-methods:jdk-rules";

    private static final String UNNAMED_ON = "reflection-trampoline-unnamed:true";

    private static final String NAMED_ON = "reflection-getters-model-return:true;"
            + "reflection-getters-model-return-named:true";

    private static final String FIELDS_ON = "reflection-encapsulated-fields-jdk-rules:true";

    private static final String PINNED_JDK = "the JDK the tests run on is not one of the pinned"
            + " builds of reflection-trampoline-unnamed (17.0.21, 25.0.5): its class files differ";

    @Test
    void aCallerOutsideTheJdkDoesNotOpenAPrivateMethodOfAJavaClass() {
        assertTrue(reaches(run("EncapsulatedMethodRules", ""), SWAP), "off");
        assertFalse(reaches(run("EncapsulatedMethodRules", METHODS_ON), SWAP), "on");
    }

    /**
     * Collections.emptyNavigableMap is reached only through the reflective
     * call: the check must let it through.
     */
    @Test
    void aPublicMemberIsNotAffected() {
        assertTrue(reaches(run("EmrPublic", METHODS_ON), EMPTY_NAVIGABLE_MAP));
    }

    @Test
    void anOpenerWhoseCallerIsUnknownOpensEveryMethod() {
        assertTrue(reaches(run("EmrUnseen", METHODS_ON), SWAP));
    }

    /**
     * Constructor.newInstance of the private constructor of Collections:
     * held while not opened, released when an unseen opener opens every
     * member.
     */
    @Test
    void aConstructorNewInstanceIsHeldUntilItsConstructorIsOpened() {
        assertTrue(reaches(run("EmrCtor", ""), COLLECTIONS_INIT), "off");
        assertFalse(reaches(run("EmrCtor", METHODS_ON), COLLECTIONS_INIT), "on, not opened");
        assertTrue(reaches(run("EmrCtorOpened", METHODS_ON), COLLECTIONS_INIT), "on, opened");
    }

    /**
     * The protected static ForkJoinTask.peekNextLocalTask, invoked by
     * a class that is no subclass of ForkJoinTask: held unless a subclass made
     * it accessible, by setAccessible(boolean) or with an array.
     */
    @Test
    void aSubclassOpensAProtectedStaticMethodOfAPublicJavaSuperclass() {
        assertTrue(reaches(run("EmrHeld", ""), PEEK), "off");
        assertFalse(reaches(run("EmrHeld", METHODS_ON), PEEK), "on, not opened");
        assertTrue(reaches(run("EmrOpenOne", METHODS_ON), PEEK), "on, setAccessible(boolean)");
    }

    @Test
    void aSubclassOpensTheProtectedStaticMethodsOfItsJavaSuperclassesWithAnArray() {
        assertTrue(reaches(run("EmrOpenAll", METHODS_ON), PEEK));
    }

    /**
     * A caller that is no subclass of ForkJoinTask opens peekNextLocalTask
     * neither alone nor with an array.
     */
    @Test
    void aCallerThatIsNoSubclassDoesNotOpenAProtectedStaticMethod() {
        assertFalse(reaches(run("EmrNotSubclass", METHODS_ON), PEEK));
    }

    /**
     * No red-before half: in the JDK 17 world of the tests the body of
     * {@code getDeclaredMethod} returns no Method object (its
     * {@code getDeclaredMethods0} array carries none), so without the named
     * hold neither EmrOsc nor an own helper of two receivers reaches more
     * than the constant-named methods. The full-scope probe's
     * ObjectStreamClass writer rows are the evidence of the merge.
     */
    @Test
    void theObjectStreamClassOpenerOpensOnlyItsConstantNamedMethods() {
        assertFalse(reaches(run("EmrOsc", METHODS_ON + ";" + NAMED_ON), SWAP));
    }

    @Test
    void theNamedHoldCoversGetDeclaredMethod() {
        run("EmrPublic", "");
        JClass clazz = Objects.requireNonNull(World.get().getClassHierarchy().getJREClass("java.lang.Class"));
        List<String> named = GetterReturnHold.subsignatures(true);
        assertTrue(named.contains(GET_DECLARED_METHOD), "with");
        assertFalse(GetterReturnHold.subsignatures(false).contains(GET_DECLARED_METHOD), "without");
        assertTrue(named.stream().allMatch(s -> clazz.getDeclaredMethod(Subsignature.get(s)) != null),
                "every getter is a method of java.lang.Class");
    }

    /**
     * The off state registers no handler of Method or Constructor
     * setAccessible(boolean), as before the option; the Field one stays.
     */
    @Test
    void theMethodAndConstructorOpenersAreHandledOnlyWithTheOption() {
        run("EmrPublic", "plugins:[" + SolverProbe.class.getName() + "]");
        Solver solver = SolverProbe.solver;
        ReflectiveActionModel off = model(solver, null);
        assertFalse(off.handles(ReflectiveActionModel.METHOD_SET_ACCESSIBLE), "off, Method");
        assertFalse(off.handles(ReflectiveActionModel.CONSTRUCTOR_SET_ACCESSIBLE), "off, Constructor");
        assertTrue(off.handles(FIELD_SET_ACCESSIBLE), "off, Field");
        ReflectiveActionModel on = model(solver, new EncapsulatedMethods());
        assertTrue(on.handles(ReflectiveActionModel.METHOD_SET_ACCESSIBLE), "on, Method");
        assertTrue(on.handles(ReflectiveActionModel.CONSTRUCTOR_SET_ACCESSIBLE), "on, Constructor");
    }

    /**
     * Class.setSigners is native in JDK 17 (the tests' JDK; no field
     * {@code signers}): its call edge stands for the store.
     */
    @Test
    void theTrampolineDoesNotReachThePackagePrivateSetSigners() {
        assertTrue(reaches(run("EmrSigners", ""), SET_SIGNERS), "off");
        assertFalse(reaches(run("EmrSigners", METHODS_ON), SET_SIGNERS), "methods on");
        assertFalse(reaches(run("EmrSigners", String.join(";", METHODS_ON, UNNAMED_ON, NAMED_ON)),
                SET_SIGNERS), "all on");
    }

    @Test
    void theTrampolineOpensNoFieldItCallsSetAccessibleOn() throws IOException {
        String[] blocker = {"java.lang.Thread", "parkBlocker", "EmrBlocker"};
        assertTrue(holds(run("EmrTrampolineField", FIELDS_ON), blocker), "unnamed off");
        assumeTrue(runsOnAPinnedJdk(), PINNED_JDK);
        assertFalse(holds(run("EmrTrampolineField", FIELDS_ON + ";" + UNNAMED_ON), blocker),
                "unnamed on");
    }

    /**
     * Each stand-down has its reason (the text of its log line) and returns
     * no trampoline; on a JDK of the pins the rule is on.
     */
    @Test
    void theUnnamedTrampolineStandsDownWithItsReason() throws IOException {
        run("EmrPublic", "");
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        List<Map<String, String>> pins = TrampolineUnnamed.PINS;
        assertEquals("neither reflection-encapsulated-fields nor reflection-encapsulated-methods is on",
                TrampolineUnnamed.standDownReason(hierarchy, false, true, true, pins));
        assertEquals("the rule of reflection-trampoline-bounce is off",
                TrampolineUnnamed.standDownReason(hierarchy, true, false, true, pins));
        assertEquals("the world reads no JDK image",
                TrampolineUnnamed.standDownReason(hierarchy, true, true, false, pins));
        assertNull(TrampolineUnnamed.of(hierarchy, false, true, true), "no opener check");
        assumeTrue(hierarchy.getJREClass(TrampolineUnnamed.TRAMPOLINE) != null,
                "the world has no " + TrampolineUnnamed.TRAMPOLINE);
        List<Map<String, String>> other = List.of(Map.of(
                TrampolineUnnamed.TRAMPOLINE, "0", MethodUtilRelay.UTIL, "0"));
        assertTrue(Objects.requireNonNull(TrampolineUnnamed.standDownReason(hierarchy, true, true, true, other))
                .startsWith("the class files differ from every pin"), "other pins");
        assertNull(TrampolineUnnamed.of(hierarchy, true, true, true, other), "other pins");
        assumeTrue(runsOnAPinnedJdk(), PINNED_JDK);
        assertNull(TrampolineUnnamed.standDownReason(hierarchy, true, true, true, pins), "pinned JDK");
        assertNotNull(TrampolineUnnamed.of(hierarchy, true, true, true), "pins of JDK 17.0.21 and 25.0.5");
    }

    private static ReflectiveActionModel model(Solver solver, @Nullable EncapsulatedMethods methods) {
        return new ReflectiveActionModel(solver, new MetaObjHelper(solver),
                new TypeMatcher(solver.getTypeSystem(), false, null, null, null), Set.of(),
                null, null, null, null, JdkMemberFilter.of(solver.getHierarchy()),
                null, methods, null, null, null, null, null, null, null, null, null, null, field -> { });
    }

    /**
     * @return whether the class files of the trampoline and MethodUtil of
     * the JDK the tests run on are one of the pinned pairs (digests taken
     * here, not by the rule under test)
     */
    private static boolean runsOnAPinnedJdk() throws IOException {
        Map<String, String> digests;
        try {
            digests = Map.of(
                    TrampolineUnnamed.TRAMPOLINE, sha256InImage(TrampolineUnnamed.TRAMPOLINE),
                    MethodUtilRelay.UTIL, sha256InImage(MethodUtilRelay.UTIL));
        } catch (NoSuchFileException e) {
            // a JDK without the trampoline or MethodUtil is no pinned build
            return false;
        }
        return TrampolineUnnamed.PINS.contains(digests);
    }

    private static String sha256InImage(String className) throws IOException {
        String file = "/modules/java.base/" + className.replace('.', '/') + ".class";
        byte[] bytes = Files.readAllBytes(FileSystems.getFileSystem(URI.create("jrt:/")).getPath(file));
        try {
            return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes));
        } catch (NoSuchAlgorithmException e) {
            throw new IllegalStateException("every JDK has SHA-256", e);
        }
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

    @Test
    void theResultNamesWhatNothingOpenedAndWhatOpenedAll() {
        Set<Decisions.Decision> held = run("EncapsulatedMethodRules", METHODS_ON).getResult(Decisions.KEY);
        assertTrue(held.contains(new Decisions.Decision("method-not-opened", null, null, SWAP)), held.toString());
        Set<Decisions.Decision> opened = run("EmrUnseen", METHODS_ON).getResult(Decisions.KEY);
        assertTrue(opened.stream().anyMatch(one -> one.kind().equals("methods-all-opened") && one.place() != null),
                opened.toString());
        assertTrue(opened.stream().noneMatch(one -> one.kind().equals("method-not-opened")), opened.toString());
    }

    private static boolean reaches(PointerAnalysisResult pta, String callee) {
        return pta.getCallGraph().reachableMethods()
                .anyMatch(m -> m.getSignature().equals(callee));
    }

    /**
     * @return whether instance field {@code c[0]#c[1]} of any base holds an
     * object of class {@code c[2]} or an array of it
     */
    private static boolean holds(PointerAnalysisResult pta, String[] c) {
        JField field = Objects.requireNonNull(World.get().getClassHierarchy().getJREClass(c[0]))
                .getDeclaredField(c[1]);
        return pta.getObjects().stream()
                .filter(base -> base.getType() instanceof ClassType type
                        && World.get().getTypeSystem().isSubtype(field.getDeclaringClass().getType(), type))
                .flatMap(base -> pta.getPointsToSet(base, field).stream())
                .anyMatch(obj -> isOf(obj, c[2]));
    }

    private static boolean isOf(Obj obj, String className) {
        String name = obj.getType() instanceof ArrayType array
                ? array.baseType().getName() : obj.getType().getName();
        return name.equals(className);
    }

    /** Keeps the solver of the last run. */
    public static class SolverProbe implements Plugin {

        static Solver solver;

        @Override
        public void setSolver(Solver solver) {
            SolverProbe.solver = solver;
        }
    }
}
