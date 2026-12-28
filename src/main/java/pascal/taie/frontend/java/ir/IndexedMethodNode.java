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

import org.objectweb.asm.ClassReader;
import org.objectweb.asm.Label;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.commons.JSRInlinerAdapter;
import org.objectweb.asm.tree.AbstractInsnNode;

import java.util.Arrays;

/**
 * A method body that knows the bytecode index of each of its instructions.
 */
final class IndexedMethodNode extends JSRInlinerAdapter {

    /**
     * Reads a class and tells the body being read where its next instruction
     * stands in the class file.
     */
    static final class Reader extends ClassReader {

        private IndexedMethodNode body;

        @SuppressWarnings("deprecation") // the only access to the bytes of a reader
        Reader(ClassReader reader) {
            super(reader.b);
        }

        void enter(IndexedMethodNode body) {
            this.body = body;
        }

        @Override
        protected void readBytecodeInstructionOffset(int bytecodeOffset) {
            body.addIndex(bytecodeOffset);
        }
    }

    /**
     * The bytecode indexes of the instructions, in their order.
     */
    private int[] indexes = new int[16];

    private int count;

    private boolean hasSubroutine;

    IndexedMethodNode(int access, String name, String descriptor,
                      String signature, String[] exceptions) {
        super(Opcodes.ASM9, null, access, name, descriptor, signature, exceptions);
    }

    private void addIndex(int bytecodeIndex) {
        if (count == indexes.length) {
            indexes = Arrays.copyOf(indexes, 2 * count);
        }
        indexes[count++] = bytecodeIndex;
    }

    @Override
    public void visitJumpInsn(int opcode, Label label) {
        hasSubroutine |= opcode == Opcodes.JSR;
        super.visitJumpInsn(opcode, label);
    }

    /**
     * To be called before the body is changed.
     *
     * @return the bytecode index of every element of the instruction list. A
     * label, a frame and a line number have the index of the next
     * instruction, or -1 if none follows. All are -1 in a body with
     * subroutines, whose instructions no longer are those of the class file.
     */
    int[] indexOfElements() {
        int[] result = new int[instructions.size()];
        Arrays.fill(result, -1);
        if (!hasSubroutine) {
            int element = 0;
            int real = 0;
            for (AbstractInsnNode insn : instructions) {
                if (real < count) {
                    result[element] = indexes[real];
                }
                if (insn.getOpcode() != -1) {
                    real++;
                }
                element++;
            }
            if (real != count) {
                throw new IllegalStateException(name + desc + " has " + real
                        + " instructions, but " + count + " were read");
            }
        }
        return result;
    }
}
