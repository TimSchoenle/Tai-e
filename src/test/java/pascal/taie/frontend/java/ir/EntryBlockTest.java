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
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertSame;

/**
 * When {@link EntryBlock} puts an instruction in front of a body.
 */
class EntryBlockTest {

    private final LabelNode first = new LabelNode();

    private final LabelNode second = new LabelNode();

    @Test
    void aJumpToTheFirstInstruction() {
        assertSeparated(body(new JumpInsnNode(Opcodes.GOTO, first)));
    }

    @Test
    void aSwitchToTheFirstInstruction() {
        assertSeparated(body(new TableSwitchInsnNode(0, 0, second, first)));
        assertSeparated(body(new TableSwitchInsnNode(0, 0, first, second)));
        assertSeparated(body(new LookupSwitchInsnNode(second, new int[]{7}, new LabelNode[]{first})));
        assertSeparated(body(new LookupSwitchInsnNode(first, new int[]{7}, new LabelNode[]{second})));
    }

    /**
     * Also when a label nothing jumps to stands first.
     */
    @Test
    void nothingLeadsToTheFirstInstruction() {
        for (AbstractInsnNode last : new AbstractInsnNode[]{new InsnNode(Opcodes.RETURN),
                new JumpInsnNode(Opcodes.GOTO, second),
                new TableSwitchInsnNode(0, 0, second, second)}) {
            InsnList body = body(last);
            int size = body.size();
            EntryBlock.separate(body);
            assertEquals(size, body.size());
            assertSame(first, body.getFirst());
        }
    }

    private InsnList body(AbstractInsnNode last) {
        InsnList body = new InsnList();
        body.add(first);
        body.add(new InsnNode(Opcodes.ICONST_0));
        body.add(second);
        body.add(new InsnNode(Opcodes.ICONST_1));
        body.add(last);
        return body;
    }

    private void assertSeparated(InsnList body) {
        int size = body.size();
        EntryBlock.separate(body);
        assertEquals(size + 1, body.size());
        assertEquals(Opcodes.NOP, body.getFirst().getOpcode());
        assertSame(first, body.get(1));
        body.clear();
    }
}
