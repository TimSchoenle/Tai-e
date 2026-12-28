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

import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import pascal.taie.util.collection.Sets;

import java.util.Set;

/**
 * Gives a method body an entry block that no jump leads to.
 * <p>
 * The parameters are defined on entry to the method. When a jump leads back
 * to the first instruction (javac compiles {@code do { ... } while (c)} at
 * the start of a method to that), the first block is a loop header and the
 * entry block at once: it has no edge that brings in the definitions of the
 * entry, so a value the loop writes into a parameter is never merged with
 * the parameter and the loop body reads the first value only. A {@code nop}
 * before the first instruction is an entry block of its own.
 */
final class EntryBlock {

    private EntryBlock() {
    }

    /**
     * Puts a {@code nop} in front of {@code instructions} if a jump or a
     * switch leads to the first instruction; else changes nothing.
     *
     * @return whether the {@code nop} was put there
     */
    static boolean separate(InsnList instructions) {
        Set<LabelNode> targets = Sets.newSet();
        for (AbstractInsnNode insn : instructions) {
            if (insn instanceof JumpInsnNode jump) {
                targets.add(jump.label);
            } else if (insn instanceof TableSwitchInsnNode table) {
                targets.add(table.dflt);
                targets.addAll(table.labels);
            } else if (insn instanceof LookupSwitchInsnNode lookup) {
                targets.add(lookup.dflt);
                targets.addAll(lookup.labels);
            }
        }
        for (AbstractInsnNode insn = instructions.getFirst();
             insn != null && insn.getOpcode() == -1; insn = insn.getNext()) {
            if (insn instanceof LabelNode label && targets.contains(label)) {
                instructions.insert(new InsnNode(Opcodes.NOP));
                return true;
            }
        }
        return false;
    }
}
