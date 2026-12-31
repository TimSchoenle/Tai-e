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
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.SplitsFixture;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.MergedArrayClasses;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.regex.Pattern;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflective-array-merge-classes}: the class object that stands
 * for the classes of merged arrays ({@link MergedArrayClasses}).
 */
@Timeout(value = 300, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
class MergedArrayClassesTest {

    private static final String MERGE = "reflection-get-class-uses:true;reflective-array-merge:0;";

    private static final String ON = MERGE + "reflective-array-merge-classes:true;";

    private static final List<String> PROGRAM = List.of("GetClassUses", "GetClassLib");

    /**
     * Whoever reads the class of a class object without {@link CSObjs} must
     * know the object, and stands here once that is so. The last one models
     * another platform, where arrays are not merged.
     */
    private static final Set<String> READERS = Set.of("CSObjs.java", "ServiceUses.java", "GsonReadClosure.java",
            "CheckedClassArguments.java", "ServiceLoaderModel.java", "OtherMiscModel.java");

    @TempDir
    static Path classes;

    private static SplitsFixture fixture;

    @BeforeAll
    static void compile() {
        fixture = new SplitsFixture(classes, "src/test/resources/pta/getclass/");
    }

    private static PointerAnalysisResult solve(String options) {
        Main.main(fixture.arguments("GetClassUses", "cs:ci;only-app:false;"
                + "reflection-inference:string-constant;" + options));
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return per variable of the program and its library what it holds, the
     * class object of merged arrays as the classes of its members
     */
    private static Map<String, Set<String>> held(PointerAnalysisResult pta) {
        Map<Obj, Set<ArrayType>> members = pta.getResult(MergedArrayClasses.KEY, Map.of());
        Map<String, Set<String>> held = new TreeMap<>();
        for (String name : PROGRAM) {
            Stream.concat(Stream.of(World.get().getClassHierarchy().getClass(name)),
                            World.get().getClassHierarchy().getDirectInnerClassesOf(
                                    World.get().getClassHierarchy().getClass(name)).stream())
                    .flatMap((JClass c) -> c.getDeclaredMethods().stream())
                    .filter(m -> !m.isAbstract() && !m.isNative())
                    .flatMap(m -> m.getIR().getVars().stream())
                    .forEach(v -> held.put(v.getMethod() + "/" + v.getName(), pta.getPointsToSet(v).stream()
                            .flatMap(o -> members.containsKey(o)
                                    ? members.get(o).stream().map(type -> "class " + type)
                                    : Stream.of(text(o)))
                            .collect(Collectors.toCollection(TreeSet::new))));
        }
        return held;
    }

    private static String text(Obj obj) {
        return obj.getAllocation() instanceof ClassLiteral literal
                ? "class " + literal.getTypeValue() : obj.toString();
    }

    private static Invoke getClassOfDeepen() {
        JMethod deepen = World.get().getClassHierarchy().getClass("GetClassLib").getDeclaredMethod("deepen");
        return deepen.getIR().invokes(false)
                .filter(call -> call.getMethodRef().getName().equals("getClass"))
                .findFirst().orElseThrow();
    }

    /**
     * The classes come back to {@code Array.newInstance}, so every member but
     * the first joins after the object is there: a handler that was not told
     * the later members would make fewer arrays.
     */
    @Test
    void everyVariableHoldsWhatItHeldWithOneClassPerArray() {
        PointerAnalysisResult apart = solve(MERGE);
        Map<String, Set<String>> before = held(apart);
        Set<String> calls = apart.getCallGraph().edges().map(Object::toString).collect(Collectors.toSet());
        Set<String> open = apart.getResult(UnresolvedReflection.KEY, Set.<Invoke>of()).stream()
                .map(Invoke::toString).collect(Collectors.toSet());
        assertFalse(apart.hasResult(MergedArrayClasses.KEY));

        PointerAnalysisResult pta = solve(ON);
        assertEquals(before, held(pta));
        assertEquals(calls, pta.getCallGraph().edges().map(Object::toString).collect(Collectors.toSet()));
        assertEquals(open, pta.getResult(UnresolvedReflection.KEY, Set.<Invoke>of()).stream()
                .map(Invoke::toString).collect(Collectors.toSet()));
        assertEquals(Set.of(), MergedArrayClasses.unread());
    }

    @Test
    void oneObjectStandsForTheClassesOfAllDimensions() {
        PointerAnalysisResult pta = solve(ON);
        Map<Obj, Set<ArrayType>> members = pta.getResult(MergedArrayClasses.KEY);
        List<Obj> given = pta.getPointsToSet(getClassOfDeepen().getResult()).stream()
                .filter(MergedArrayClasses::isMerged).toList();
        assertFalse(given.isEmpty());
        Set<Integer> dimensions = given.stream().flatMap(obj -> members.get(obj).stream())
                .map(ArrayType::dimensions).collect(Collectors.toSet());
        // the array of four is left out and reported, as without the option
        assertEquals(Set.of(2, 3), dimensions.stream().filter(n -> n > 1).collect(Collectors.toSet()));
        assertEquals(pta.getObjects().stream().filter(MergedArrayClasses::isMerged).collect(Collectors.toSet()),
                members.keySet());
    }

    /**
     * Who asks for the one type of the object is told by name; the other
     * questions have an answer.
     */
    @Test
    void whoDoesNotKnowTheObjectIsNamed() {
        PointerAnalysisResult pta = solve(ON);
        CSObj merged = pta.getCSObjects().stream()
                .filter(obj -> MergedArrayClasses.isMerged(obj.getObject())).findFirst().orElseThrow();
        assertEquals("java.lang.Object", CSObjs.toClass(merged).getName());
        assertEquals("java.lang.Object[]", CSObjs.toTypeOrArray(merged).getName());
        assertEquals(Set.of(), MergedArrayClasses.unread());
        CSObjs.toType(merged);
        assertEquals(Set.of(MergedArrayClassesTest.class.getName()), MergedArrayClasses.unread());
    }

    @Test
    void noOneElseReadsTheClassOfAnObject() throws IOException {
        Pattern read = Pattern.compile("getAllocation\\(\\)\\s*instanceof\\s+ClassLiteral"
                + "|\\(ClassLiteral\\)\\s*\\w+(\\.\\w+\\(\\))*\\.getAllocation\\(\\)");
        Set<String> found = new TreeSet<>();
        try (Stream<Path> sources = Files.walk(Path.of("src/main/java/pascal/taie/analysis/pta"))) {
            for (Path source : sources.filter(path -> path.toString().endsWith(".java")).toList()) {
                String text = Files.readString(source);
                if (read.matcher(text).find()
                        || text.contains("getAllocation()") && text.contains("instanceof ClassLiteral cls")) {
                    found.add(source.getFileName().toString());
                }
            }
        }
        assertEquals(new TreeSet<>(READERS), found);
    }

    @Test
    void theOptionNeedsTheMergeAndTheAnswers() {
        for (String options : List.of("reflective-array-merge-classes:true;reflective-array-merge:0;",
                "reflective-array-merge-classes:true;reflection-get-class-uses:true;")) {
            Throwable refused = assertThrows(Throwable.class, () -> solve(options));
            while (refused.getCause() != null) {
                refused = refused.getCause();
            }
            assertTrue(refused.getMessage().contains("reflective-array-merge-classes needs"), refused.toString());
        }
    }
}
