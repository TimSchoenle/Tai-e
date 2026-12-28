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

package pascal.taie.frontend.java.ir;

import org.junit.jupiter.api.Test;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.ClassVisitor;
import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.Label;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Opcodes;

import java.util.Arrays;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Which instructions of a body have a bytecode index.
 */
class IndexedMethodNodeTest {

    @Test
    void aLabelHasTheIndexOfTheNextInstruction() {
        IndexedMethodNode body = read(method -> {
            Label end = new Label();
            method.visitIntInsn(Opcodes.SIPUSH, 1000);
            method.visitJumpInsn(Opcodes.IFEQ, end);
            method.visitInsn(Opcodes.NOP);
            method.visitLabel(end);
            method.visitInsn(Opcodes.RETURN);
        });
        assertArrayEquals(new int[]{0, 3, 6, 7, 7}, body.indexOfElements());
    }

    /**
     * The instructions of a subroutine are copied to each of its calls.
     */
    @Test
    void aBodyWithASubroutineHasNoIndex() {
        IndexedMethodNode body = read(method -> {
            Label subroutine = new Label();
            method.visitJumpInsn(Opcodes.JSR, subroutine);
            method.visitJumpInsn(Opcodes.JSR, subroutine);
            method.visitInsn(Opcodes.RETURN);
            method.visitLabel(subroutine);
            method.visitVarInsn(Opcodes.ASTORE, 0);
            method.visitVarInsn(Opcodes.RET, 0);
        });
        int[] indexes = body.indexOfElements();
        assertEquals(body.instructions.size(), indexes.length);
        assertEquals(0, Arrays.stream(indexes).filter(i -> i != -1).count());
    }

    private interface Code {
        void writeTo(MethodVisitor method);
    }

    private static IndexedMethodNode read(Code code) {
        ClassWriter writer = new ClassWriter(0);
        writer.visit(Opcodes.V1_4, Opcodes.ACC_PUBLIC, "Made", null, "java/lang/Object", null);
        MethodVisitor method = writer.visitMethod(Opcodes.ACC_STATIC, "m", "()V", null, null);
        method.visitCode();
        code.writeTo(method);
        method.visitMaxs(1, 1);
        method.visitEnd();
        writer.visitEnd();
        IndexedMethodNode[] body = new IndexedMethodNode[1];
        IndexedMethodNode.Reader reader =
                new IndexedMethodNode.Reader(new ClassReader(writer.toByteArray()));
        reader.accept(new ClassVisitor(Opcodes.ASM9) {
            @Override
            public MethodVisitor visitMethod(int access, String name, String descriptor,
                                             String signature, String[] exceptions) {
                body[0] = new IndexedMethodNode(access, name, descriptor, signature, exceptions);
                reader.enter(body[0]);
                return body[0];
            }
        }, 0);
        return body[0];
    }
}
