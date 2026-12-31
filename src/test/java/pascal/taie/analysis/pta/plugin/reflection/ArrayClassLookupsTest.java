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
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.SplitsFixture;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.MapBasedCSManager;
import pascal.taie.analysis.pta.core.heap.MergedArrayClasses;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;

import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Method lookups on array classes ({@link ArrayClassLookups}): every call
 * keeps the answer of a class and a name that come after the first array
 * class was asked.
 */
class ArrayClassLookupsTest {

    private static final String MERGE = "reflection-get-class-uses:true;reflective-array-merge:0;";

    private static final String MERGED_CLASSES = MERGE + "reflective-array-merge-classes:true;";

    @TempDir
    static Path classes;

    private static SplitsFixture fixture;

    @BeforeAll
    static void compile() {
        fixture = new SplitsFixture(classes, "src/test/resources/pta/arraylookups/");
    }

    private static PointerAnalysisResult solve(String options) {
        Main.main(fixture.arguments("ArrayLookups", "cs:ci;only-app:false;"
                + "reflection-inference:string-constant;" + options));
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static JMethod method(String name) {
        return World.get().getClassHierarchy().getClass("Lookups").getDeclaredMethod(name);
    }

    private static Invoke lookupIn(String name, String api) {
        return method(name).getIR().invokes(false)
                .filter(call -> call.getMethodRef().getName().equals(api))
                .findFirst().orElseThrow();
    }

    private static Set<String> found(PointerAnalysisResult pta, String name, String api) {
        return pta.getPointsToSet(lookupIn(name, api).getResult()).stream()
                .map(obj -> obj.getAllocation().toString()).collect(Collectors.toCollection(TreeSet::new));
    }

    /**
     * @return per variable of the program what it holds, the class object of
     * merged arrays as the classes of its members
     */
    private static Map<String, Set<String>> held(PointerAnalysisResult pta) {
        Map<Obj, Set<ArrayType>> members = pta.getResult(MergedArrayClasses.KEY, Map.of());
        Map<String, Set<String>> held = new TreeMap<>();
        for (String name : List.of("Lookups", "ArrayLookups")) {
            JClass program = World.get().getClassHierarchy().getClass(name);
            program.getDeclaredMethods().stream().flatMap(m -> m.getIR().getVars().stream())
                    .forEach(v -> held.put(v.getMethod() + "/" + v.getName(), pta.getPointsToSet(v).stream()
                            .flatMap(obj -> members.containsKey(obj)
                                    ? members.get(obj).stream().map(type -> "class " + type)
                                    : Stream.of(obj.getAllocation() instanceof ClassLiteral literal
                                    ? "class " + literal.getTypeValue() : obj.toString()))
                            .collect(Collectors.toCollection(TreeSet::new))));
        }
        return held;
    }

    /**
     * Only classes of arrays come to the first lookup, so no other class can
     * give what an array class was not asked for.
     */
    @Test
    void aLateNameAndALateArrayClassAreAnswered() {
        for (String options : List.of(MERGE, MERGED_CLASSES)) {
            PointerAnalysisResult pta = solve(options);
            assertEquals(Set.of("<java.lang.Object: java.lang.String toString()>",
                    "<java.lang.Object: int hashCode()>",
                    "<java.lang.Object: java.lang.Class getClass()>"), found(pta, "find", "getMethod"), options);
            assertEquals(Set.of("<java.lang.Object: void notify()>",
                    "<java.lang.Object: java.lang.String toString()>",
                    "<ArrayLookups$Text: java.lang.String toString()>"),
                    found(pta, "findDeclared", "getDeclaredMethod"), options);
        }
    }

    /**
     * The classes asked stay as they are: only the lookup skips the repeats.
     */
    @Test
    void everyVariableAndCallIsTheSameWithMergedClasses() {
        PointerAnalysisResult apart = solve(MERGE);
        Map<String, Set<String>> before = held(apart);
        Set<String> calls = apart.getCallGraph().edges().map(Object::toString).collect(Collectors.toSet());
        Set<String> open = open(apart);
        Set<String> asked = before.get(method("find") + "/"
                + method("find").getIR().getParam(0).getName());
        assertTrue(asked.stream().filter(type -> type.endsWith("]")).count() > 1, asked::toString);

        PointerAnalysisResult pta = solve(MERGED_CLASSES);
        assertEquals(before, held(pta));
        assertEquals(calls, pta.getCallGraph().edges().map(Object::toString).collect(Collectors.toSet()));
        assertEquals(open, open(pta));
    }

    private static Set<String> open(PointerAnalysisResult pta) {
        return pta.getResult(UnresolvedReflection.KEY, Set.<Invoke>of()).stream()
                .map(Invoke::toString).collect(Collectors.toSet());
    }

    @Test
    void aNameIsAskedOncePerCall() {
        solve(MERGE);
        ArrayClassLookups lookups = new ArrayClassLookups();
        MapBasedCSManager manager = new MapBasedCSManager();
        CSCallSite one = manager.getCSCallSite(new TrieContext.Factory<>().getEmptyContext(),
                lookupIn("find", "getMethod"));
        CSCallSite other = manager.getCSCallSite(new TrieContext.Factory<>().getEmptyContext(),
                lookupIn("findDeclared", "getDeclaredMethod"));
        assertEquals(List.of("a", "b"), lookups.unasked(one, List.of("a", "b")));
        assertEquals(List.of("c"), lookups.unasked(one, List.of("b", "c", "a")));
        assertEquals(List.of(), lookups.unasked(one, List.of("a", "b", "c")));
        assertEquals(List.of("a"), lookups.unasked(other, List.of("a")));
    }
}
