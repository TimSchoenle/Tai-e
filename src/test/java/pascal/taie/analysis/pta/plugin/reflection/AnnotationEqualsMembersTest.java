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

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.config.ConfigException;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * Option {@code reflection-annotation-equals-members}, against the analysis
 * without it and against a run of the same program: the JDK's own handler of
 * annotations is made for an annotation type, a class and an interface, and
 * compares itself with an object of each. The constructor refuses the last
 * two, which the analysis does not see.
 */
class AnnotationEqualsMembersTest {

    private static final String SOURCE = """
            package a;

            import java.lang.annotation.Annotation;
            import java.lang.reflect.Constructor;
            import java.lang.reflect.InvocationHandler;
            import java.lang.reflect.InvocationTargetException;
            import java.util.LinkedHashMap;
            import java.util.Map;

            public class Start {
                public @interface Tag { int value(); int other(); }

                public static class Base {
                    public int other() { ran("Base.other"); return 2; }
                }

                public static class ByHand extends Base implements Tag {
                    public int value() { ran("ByHand.value"); return 1; }
                    public int unasked() { ran("ByHand.unasked"); return 3; }
                    public Class<? extends Annotation> annotationType() { return Tag.class; }
                }

                public static class Plain {
                    public void plain() { ran("Plain.plain"); }
                    public static void still() { ran("Plain.still"); }
                }

                public interface Face { void face(); }

                public static class Faced implements Face {
                    public void face() { ran("Faced.face"); }
                }

                public static void main(String[] args) throws Exception {
                    Constructor<?> init = Class.forName("sun.reflect.annotation.AnnotationInvocationHandler")
                            .getDeclaredConstructor(Class.class, Map.class);
                    init.setAccessible(true);
                    compare(init, Tag.class, new ByHand());
                    compare(init, Plain.class, new Plain());
                    compare(init, Face.class, new Faced());
                }

                static void compare(Constructor<?> init, Class<?> type, Object other) throws Exception {
                    Map<String, Object> values = new LinkedHashMap<>();
                    values.put("value", 1);
                    values.put("other", 2);
                    InvocationHandler handler;
                    try {
                        handler = (InvocationHandler) init.newInstance(type, values);
                    } catch (InvocationTargetException e) {
                        System.out.println("refused");
                        return;
                    }
                    try {
                        handler.invoke(null, Object.class.getMethod("equals", Object.class), new Object[]{other});
                    } catch (Throwable e) {
                        throw new AssertionError(e);
                    }
                }

                static void ran(String method) { System.out.println(method); }
            }
            """;

    private static final Set<String> MEMBERS = Set.of("Base.other", "ByHand.value");

    private static final Set<String> OTHERS = Set.of("Plain.plain", "Plain.still", "Faced.face");

    private static final String EQUALS = "<sun.reflect.annotation.AnnotationInvocationHandler:"
            + " java.lang.Boolean equalsImpl(java.lang.Object,java.lang.Object)>";

    @TempDir
    private static Path dir;

    private static final Map<Boolean, Seen> SEEN = new HashMap<>();

    /**
     * What a solve gives at the {@code Method.invoke} of {@code equalsImpl}.
     *
     * @param targets the methods of the program it calls
     * @param leftOut the methods of the program the rule refused there
     */
    private record Seen(Set<String> targets, Set<String> leftOut) {
    }

    @BeforeAll
    static void solve() throws IOException {
        Path file = dir.resolve("Start.java");
        Files.writeString(file, SOURCE);
        assertEquals(0, ToolProvider.getSystemJavaCompiler()
                .run(null, null, null, "-nowarn", "-Xlint:none", "-d", dir.toString(), file.toString()));
        for (boolean on : new boolean[]{false, true}) {
            solve("string-constant", on);
            PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
            JMethod equals = Objects.requireNonNull(hierarchy().getJREMethod(EQUALS));
            Set<String> targets = pta.getCallGraph().getCalleesOfM(equals).stream()
                    .filter(AnnotationEqualsMembersTest::isOfProgram)
                    .map(AnnotationEqualsMembersTest::shortName)
                    .collect(Collectors.toCollection(TreeSet::new));
            Set<String> leftOut = pta.<LeftOut>getResult(LeftOut.KEY).rows().stream()
                    .filter(row -> row.rule().equals(AnnotationEqualsMembers.OPTION))
                    .peek(row -> assertEquals(equals, row.method()))
                    .flatMap(row -> row.names().stream())
                    .filter(name -> name.startsWith("<a.Start"))
                    .collect(Collectors.toCollection(TreeSet::new));
            SEEN.put(on, new Seen(targets, leftOut));
        }
    }

    @AfterAll
    static void reset() {
        World.reset();
    }

    private static void solve(String inference, boolean on) {
        Main.main("-cp", dir.toString(), "-m", "a.Start", "-a", PointerAnalysis.ID
                + "=implicit-entries:false;only-app:false;distinguish-string-constants:all;"
                + "reflection-members:true;reflection-inference:" + inference + ";"
                + AnnotationEqualsMembers.OPTION + ":" + on);
    }

    private static ClassHierarchy hierarchy() {
        return World.get().getClassHierarchy();
    }

    private static boolean isOfProgram(JMethod method) {
        return method.getDeclaringClass().getName().startsWith("a.");
    }

    private static String shortName(JMethod method) {
        String name = method.getDeclaringClass().getName();
        return name.substring(name.indexOf('$') + 1) + "." + method.getName();
    }

    /** The digest of this JVM's own JDK, which the world reads. */
    private static void assumeIsPinned() {
        assumeTrue(AnnotationEqualsMembers.of(hierarchy(), true, AnnotationEqualsMembers::digestInImage) != null,
                "pins only for JDK 25.0.5 and 17.0.21: " + Runtime.version());
    }

    private static Seen on() {
        assumeIsPinned();
        return Objects.requireNonNull(SEEN.get(true));
    }

    /** The plant of the rule: without it, the call meets every method without parameters. */
    @Test
    void withoutTheOptionEveryMethodIsCalled() {
        Seen off = Objects.requireNonNull(SEEN.get(false));
        assertTrue(off.targets().containsAll(MEMBERS), off.targets().toString());
        assertTrue(off.targets().containsAll(OTHERS), off.targets().toString());
        assertEquals(Set.of(), off.leftOut());
    }

    @Test
    void onlyTheMembersOfAnAnnotationAreCalled() {
        assertEquals(MEMBERS, on().targets());
    }

    /** A member runs the body its object has, here one that the class inherits. */
    @Test
    void theRunCallsNothingThatIsRefused() throws Exception {
        Path java = Path.of(System.getProperty("java.home"), "bin", "java");
        Process run = new ProcessBuilder(java.toString(), "-Xmx64m",
                "--add-opens", "java.base/sun.reflect.annotation=ALL-UNNAMED",
                "-cp", dir.toString(), "a.Start").redirectErrorStream(true).start();
        List<String> lines = new String(run.getInputStream().readAllBytes(), StandardCharsets.UTF_8).lines().toList();
        assertEquals(0, run.waitFor(), lines.toString());
        assertEquals(List.of("ByHand.value", "Base.other", "refused", "refused"),
                lines.stream().sorted((a, b) -> Boolean.compare(a.equals("Base.other") || a.equals("refused"),
                        b.equals("Base.other") || b.equals("refused"))).toList());
        assertTrue(on().targets().containsAll(lines.stream().filter(line -> !line.equals("refused")).toList()));
    }

    @Test
    void theResultNamesEachRefusedMethod() {
        assertTrue(on().leftOut().containsAll(Set.of("<a.Start$Plain: void plain()>",
                "<a.Start$Plain: void still()>", "<a.Start$Face: void face()>")), on().leftOut().toString());
        assertTrue(on().leftOut().stream().noneMatch(name -> name.startsWith("<a.Start$Tag")), on().leftOut().toString());
    }

    @Test
    void theMembersOfAnAnnotationTypeAreItsAbstractMethods() {
        assertTrue(AnnotationEqualsMembers.isAnnotationMember(method("a.Start$Tag", "value")));
        assertFalse(AnnotationEqualsMembers.isAnnotationMember(method("a.Start$ByHand", "value")), "a class");
        assertFalse(AnnotationEqualsMembers.isAnnotationMember(method("a.Start$Face", "face")), "an interface");
        assertFalse(AnnotationEqualsMembers.isAnnotationMember(
                method("java.lang.annotation.Annotation", "annotationType")), "no annotation type itself");
    }

    private static JMethod method(String className, String name) {
        JClass type = Objects.requireNonNull(hierarchy().getClass(className), className);
        return type.getDeclaredMethods().stream().filter(m -> m.getName().equals(name)).findFirst().orElseThrow();
    }

    /** A JDK of other code: the rule is off and says why. */
    @Test
    void anotherJdkTurnsTheRuleOff() {
        assertNull(AnnotationEqualsMembers.of(hierarchy(), true, () -> "0"));
        assertEquals("the class files of /modules/java.base/sun/reflect/annotation differ from every pin: 0",
                AnnotationEqualsMembers.standDownReason(true, () -> "0"));
        assertNull(AnnotationEqualsMembers.of(hierarchy(), true, () -> {
            throw new IOException("unreadable");
        }));
        assertNull(AnnotationEqualsMembers.of(hierarchy(), false,
                () -> AnnotationEqualsMembers.PINS.iterator().next()));
        assertNotNull(AnnotationEqualsMembers.of(hierarchy(), true,
                () -> AnnotationEqualsMembers.PINS.iterator().next()));
    }

    @Test
    void theOptionNeedsStringConstantInference() {
        assertThrows(ConfigException.class, () -> solve("solar", true));
    }
}
