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

package pascal.taie.frontend.java;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.ir.IR;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.InstanceOf;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Monitor;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Nop;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.ir.stmt.Throw;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.BytecodeDescriptors;

import java.io.IOException;
import java.io.InputStream;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The bytecode index of a statement is the place of its instruction in the
 * class file, read back from the bytes of the class file, and a cast is marked
 * as inserted if no cast stands there.
 */
public class BytecodeIndexTest {

    /**
     * All bodies of the classes of {@code java.lang} and {@code java.util}.
     * Among them are bodies with an instruction put in front, with merges on
     * the operand stack and with inserted casts.
     */
    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void theInstructionOfAStatementStandsAtItsIndex(boolean ssa) throws IOException {
        String[] args = {"-cp", "src/test/resources/world", "-m", "CollectionTest"};
        Main.buildWorld(ssa ? new String[]{args[0], args[1], args[2], args[3], "--ssa"} : args);
        List<JClass> classes = World.get().getClassHierarchy().allClasses()
                .filter(c -> c.getName().startsWith("java.util.") || c.getName().startsWith("java.lang."))
                .filter(c -> !c.isPhantom())
                .toList();
        int statements = 0;
        int inserted = 0;
        for (JClass clazz : classes) {
            CodeOfClassFile file = read(clazz);
            for (JMethod method : clazz.getDeclaredMethods()) {
                if (!method.isAbstract() && !method.isNative()) {
                    check(method, file);
                    statements += method.getIR().getStmts().size();
                    inserted += (int) method.getIR().stmts()
                            .filter(s -> s instanceof Cast cast && cast.isInserted()).count();
                }
            }
        }
        assertTrue(statements > 50_000, statements + " statements in " + classes.size() + " classes");
        assertTrue(inserted > 0, "no inserted cast");
    }

    /**
     * The body given to a native method has no instructions, so no cast in it
     * is made by the program.
     */
    @Test
    void theCastsOfANativeModelAreInserted() {
        Main.buildWorld("-cp", "src/test/resources/world", "-m", "CollectionTest");
        JMethod copy = World.get().getClassHierarchy().getJREMethod("<java.lang.System:"
                + " void arraycopy(java.lang.Object,int,java.lang.Object,int,int)>");
        List<Boolean> inserted = copy.getIR().stmts()
                .filter(s -> s instanceof Cast)
                .map(s -> ((Cast) s).isInserted()).toList();
        assertEquals(List.of(true, true), inserted);
    }

    private static CodeOfClassFile read(JClass clazz) throws IOException {
        String name = clazz.getName().replace('.', '/') + ".class";
        try (InputStream in = ClassLoader.getSystemResourceAsStream(name)) {
            return new CodeOfClassFile(in.readAllBytes());
        }
    }

    private static void check(JMethod method, CodeOfClassFile file) {
        String key = method.getName() + BytecodeDescriptors.toBytecodeDescriptor(method);
        IR ir = method.getIR();
        Set<Integer> calls = new HashSet<>();
        for (Stmt stmt : ir.getStmts()) {
            int index = stmt.getBytecodeIndex();
            if (index == -1) {
                // the constants kept in front of a body, and its entry block
                assertTrue(stmt instanceof AssignLiteral || stmt instanceof Nop,
                        () -> "no index: " + stmt + " of " + method);
                continue;
            }
            int operation = file.operation(key, index);
            String place = stmt + " of " + method + " at " + index + ": " + operation;
            if (stmt instanceof Invoke invoke) {
                assertTrue(calls.add(index), () -> "two calls: " + place);
                if (invoke.isDynamic()) {
                    assertEquals(186, operation, place);
                } else {
                    assertTrue(in(operation, 182, 185), place);
                    assertEquals(invoke.getMethodRef().getName(), file.member(key, index), place);
                }
            } else if (stmt instanceof LoadField load) {
                assertTrue(operation == 178 || operation == 180, place);
                assertEquals(load.getFieldRef().getName(), file.member(key, index), place);
            } else if (stmt instanceof StoreField store) {
                assertTrue(operation == 179 || operation == 181, place);
                assertEquals(store.getFieldRef().getName(), file.member(key, index), place);
            } else {
                assertTrue(fits(stmt, operation), place);
            }
        }
    }

    /**
     * Whether a statement can be made of an instruction (JVM Spec. 7).
     */
    private static boolean fits(Stmt stmt, int operation) {
        if (stmt instanceof Cast cast) {
            // an inserted cast stands where its value is used
            return cast.isInserted() != (operation == 192 || in(operation, 133, 147));
        } else if (stmt instanceof New) {
            return in(operation, 187, 189) || operation == 197;
        } else if (stmt instanceof LoadArray) {
            return in(operation, 46, 53);
        } else if (stmt instanceof StoreArray) {
            return in(operation, 79, 86);
        } else if (stmt instanceof InstanceOf) {
            return operation == 193;
        } else if (stmt instanceof If) {
            return in(operation, 153, 166) || in(operation, 198, 199);
        } else if (stmt instanceof Goto) {
            return operation == 167 || operation == 200;
        } else if (stmt instanceof SwitchStmt) {
            return in(operation, 170, 171);
        } else if (stmt instanceof Return) {
            return in(operation, 172, 177);
        } else if (stmt instanceof Throw) {
            return operation == 191;
        } else if (stmt instanceof Monitor) {
            return in(operation, 194, 195);
        }
        return true;
    }

    private static boolean in(int operation, int first, int last) {
        return first <= operation && operation <= last;
    }
}
