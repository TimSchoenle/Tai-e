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

import java.io.ByteArrayInputStream;
import java.io.DataInputStream;
import java.io.IOException;
import java.util.HashMap;
import java.util.Map;

/**
 * The bytes of the method bodies of a class file (JVM Spec. 4), read without
 * the library the frontend uses.
 */
final class CodeOfClassFile {

    /**
     * By name and descriptor of the method.
     */
    private final Map<String, byte[]> bodies = new HashMap<>();

    private final Object[] constants;

    CodeOfClassFile(byte[] classFile) throws IOException {
        DataInputStream in = new DataInputStream(new ByteArrayInputStream(classFile));
        in.skipNBytes(8);
        constants = new Object[in.readUnsignedShort()];
        for (int i = 1; i < constants.length; i++) {
            int tag = in.readUnsignedByte();
            switch (tag) {
                case 1 -> constants[i] = in.readUTF();
                case 3, 4 -> in.skipNBytes(4);
                case 5, 6 -> {
                    in.skipNBytes(8);
                    i++;
                }
                case 7, 8, 16, 19, 20 -> in.skipNBytes(2);
                case 15 -> in.skipNBytes(3);
                // references to members, and name and type
                case 9, 10, 11, 12, 17, 18 -> constants[i] =
                        new int[]{in.readUnsignedShort(), in.readUnsignedShort()};
                default -> throw new IOException("unknown constant " + tag);
            }
        }
        in.skipNBytes(6);
        in.skipNBytes(2L * in.readUnsignedShort());
        readMembers(in); // fields
        readMembers(in);
    }

    private void readMembers(DataInputStream in) throws IOException {
        for (int count = in.readUnsignedShort(); count > 0; count--) {
            in.skipNBytes(2);
            String key = (String) constants[in.readUnsignedShort()]
                    + constants[in.readUnsignedShort()];
            for (int attributes = in.readUnsignedShort(); attributes > 0; attributes--) {
                Object name = constants[in.readUnsignedShort()];
                byte[] content = in.readNBytes(in.readInt());
                if (name.equals("Code")) {
                    DataInputStream code = new DataInputStream(new ByteArrayInputStream(content));
                    code.skipNBytes(4);
                    bodies.put(key, code.readNBytes(code.readInt()));
                }
            }
        }
    }

    /**
     * @return the operation at a bytecode index of a method.
     */
    int operation(String method, int index) {
        return bodies.get(method)[index] & 0xff;
    }

    /**
     * @return the name of the field or method that the instruction at a
     * bytecode index refers to.
     */
    String member(String method, int index) {
        byte[] body = bodies.get(method);
        int reference = (body[index + 1] & 0xff) << 8 | body[index + 2] & 0xff;
        int nameAndType = ((int[]) constants[reference])[1];
        return (String) constants[((int[]) constants[nameAndType])[0]];
    }
}
