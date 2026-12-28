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
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.VoidType;

import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;

/**
 * The class objects of the primitive types on {@code PrimitiveClasses},
 * whose main method checks each value in a real JVM.
 */
class PrimitiveClassesTest {

    private static final Map<String, String> CLASSES = Map.of(
            "booleanType", "boolean", "byteType", "byte", "charType", "char",
            "shortType", "short", "intType", "int", "longType", "long",
            "floatType", "float", "doubleType", "double", "voidType", "void");

    private static final Map<String, String> OBJECTS = Map.of(
            "intArray", "int[]", "longArrayArray", "long[][]", "grown", "byte[]",
            "called", "PrimitiveClasses$Target");

    private static PointerAnalysisResult solve(String options) {
        Main.main("-cp", "src/test/resources/pta/reflsound", "-m", "PrimitiveClasses", "-a",
                "pta=cs:ci;implicit-entries:false;only-app:false;"
                        + "reflection-inference:string-constant;" + options);
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return the objects that reach the parameter of the method
     */
    private static Set<Obj> given(PointerAnalysisResult pta, String method) {
        JClass program = Objects.requireNonNull(
                World.get().getClassHierarchy().getClass("PrimitiveClasses"));
        JMethod sink = Objects.requireNonNull(program.getDeclaredMethod(method));
        return pta.getPointsToSet(sink.getIR().getParam(0));
    }

    @Test
    void eachTypeFieldHoldsTheClassOfItsName() {
        PointerAnalysisResult pta = solve("");
        CLASSES.forEach((method, name) -> assertEquals(Set.of(name),
                given(pta, method).stream()
                        .map(o -> ((ClassLiteral) o.getAllocation()).getTypeValue().getName())
                        .collect(Collectors.toSet()), method));
        assertEquals(Set.of(), unanswered(pta));
    }

    @Test
    void arraysAndMethodsAreFoundByThem() {
        PointerAnalysisResult pta = solve("");
        OBJECTS.forEach((method, type) -> assertEquals(Set.of(type),
                given(pta, method).stream().map(o -> o.getType().getName())
                        .collect(Collectors.toSet()), method));
    }

    /**
     * With {@code distinguish-string-constants:null} all constants are one
     * unknown text.
     */
    @Test
    void aCallWithAnUnknownNameIsReported() {
        PointerAnalysisResult pta = solve("distinguish-string-constants:null;");
        assertEquals(Set.of("java.lang.Boolean", "java.lang.Byte", "java.lang.Character",
                "java.lang.Short", "java.lang.Integer", "java.lang.Long", "java.lang.Float",
                "java.lang.Double", "java.lang.Void"), unanswered(pta));
    }

    @Test
    void anotherNameIsNoPrimitiveType() {
        solve("");
        assertSame(VoidType.VOID, OthersModel.primitiveType("void"));
        assertEquals("int", String.valueOf(OthersModel.primitiveType("int")));
        assertNull(OthersModel.primitiveType("integer"));
        assertNull(OthersModel.primitiveType(null));
    }

    /**
     * @return the classes with a reported call of getPrimitiveClass
     */
    private static Set<String> unanswered(PointerAnalysisResult pta) {
        Set<Invoke> calls = pta.getResult(UnresolvedReflection.KEY);
        return calls.stream()
                .filter(call -> !call.isDynamic()
                        && call.getMethodRef().getName().equals("getPrimitiveClass"))
                .map(call -> call.getContainer().getDeclaringClass().getName())
                .collect(Collectors.toSet());
    }
}
