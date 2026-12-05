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

package pascal.taie.frontend.java.closedworld;

import org.objectweb.asm.ClassReader;
import org.objectweb.asm.ClassVisitor;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Opcodes;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

/**
 * Reads the names of classes that a class file may load by a constant string:
 * the string constants ({@code ldc}) of each method that calls
 * {@code Class.forName} or a {@code loadClass(String...)}, when the string is
 * a binary class name. Such a class is named by no constant pool class entry
 * (e.g., {@code sun.reflect.misc.Trampoline}, which {@code MethodUtil} loads
 * by name), so the closure of the class references misses it.
 * <p>
 * It reads per method, not per call, so a method that calls one of them may
 * name other classes by its other strings too; the closed world then holds a
 * class more than it needs, never one less. A string that reaches the call
 * from another method is not read.
 */
final class ForNameConstants {

    private static final String CLASS = "java/lang/Class";

    private static final String FOR_NAME = "forName";

    private static final String LOAD_CLASS = "loadClass";

    private static final String LOAD_CLASS_RESULT = ")Ljava/lang/Class;";

    private ForNameConstants() {
    }

    /**
     * @return the class names (dotted) that the methods of the class in
     * {@code reader} may load by a constant string, in their order
     */
    static List<String> read(ClassReader reader) {
        Set<String> names = Sets.newLinkedSet();
        reader.accept(new ClassVisitor(Opcodes.ASM9) {
            @Override
            public MethodVisitor visitMethod(int access, String name, String descriptor,
                                             String signature, String[] exceptions) {
                return new MethodReader(names);
            }
        }, ClassReader.SKIP_DEBUG | ClassReader.SKIP_FRAMES);
        return List.copyOf(names);
    }

    /**
     * @return whether the call loads a class by a name
     */
    static boolean loadsByName(String owner, String name, String descriptor) {
        if (CLASS.equals(owner) && FOR_NAME.equals(name)) {
            return descriptor.contains("Ljava/lang/String;");
        }
        return LOAD_CLASS.equals(name) && descriptor.startsWith("(Ljava/lang/String;")
                && descriptor.endsWith(LOAD_CLASS_RESULT);
    }

    /**
     * @return whether {@code text} is a binary class name: Java identifiers
     * joined by dots (no array descriptor, no slash)
     */
    static boolean isBinaryName(String text) {
        if (text.isEmpty()) {
            return false;
        }
        for (String part : text.split("\\.", -1)) {
            if (part.isEmpty() || !Character.isJavaIdentifierStart(part.charAt(0))) {
                return false;
            }
            for (int i = 1; i < part.length(); i++) {
                if (!Character.isJavaIdentifierPart(part.charAt(i))) {
                    return false;
                }
            }
        }
        return true;
    }

    private static final class MethodReader extends MethodVisitor {

        private final Set<String> names;

        private final List<String> strings = new ArrayList<>();

        private boolean loads;

        private MethodReader(Set<String> names) {
            super(Opcodes.ASM9);
            this.names = names;
        }

        @Override
        public void visitLdcInsn(Object value) {
            if (value instanceof String text && isBinaryName(text)) {
                strings.add(text);
            }
        }

        @Override
        public void visitMethodInsn(int opcode, String owner, String name,
                                    String descriptor, boolean isInterface) {
            loads |= loadsByName(owner, name, descriptor);
        }

        @Override
        public void visitEnd() {
            if (loads) {
                names.addAll(strings);
            }
        }
    }
}
