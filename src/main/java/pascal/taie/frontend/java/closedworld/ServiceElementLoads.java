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

import org.jspecify.annotations.Nullable;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.ClassVisitor;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Label;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Opcodes;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.language.classes.ClassSource;

import java.util.Collection;
import java.util.List;

/**
 * The classes that load the services they take from a collection: a method
 * of theirs casts the result of a call on an object of package java.util to
 * {@code Class} and calls {@code ServiceLoader.load} or
 * {@code loadInstalled} ({@code load((Class) iterator.next())}).
 * <p>
 * Read from the class files while the world is built: the frontend drops the
 * class file of a class once it builds the IR of one of its methods, and
 * rules of the pointer analysis read class files later. The answer only
 * decides where the analysis is split
 * ({@code ServiceLoaderSiteSelector}), so a class too few or too many
 * changes the precision, never the soundness.
 */
public final class ServiceElementLoads {

    /**
     * The key of {@link #in} in the world, with option
     * {@link ServiceProviders#SITE_CONTEXTS_OPTION}.
     */
    public static final String RESULT_KEY = "service-element-loads";

    private static final String COLLECTION_PACKAGE = "java/util/";

    private static final String CLASS = "java/lang/Class";

    private ServiceElementLoads() {
    }

    /**
     * @return the names of these classes of {@code world}, sorted
     */
    public static List<String> in(Collection<ClassSource> world) {
        return world.parallelStream()
                .filter(source -> source instanceof AsmClassSource asm
                        && ModuleUses.refersToLoad(asm.reader()) && loadsAnElement(asm.reader()))
                .map(ClassSource::className).sorted().toList();
    }

    private static boolean loadsAnElement(ClassReader reader) {
        boolean[] found = new boolean[1];
        reader.accept(new ClassVisitor(Opcodes.ASM9) {
            @Override
            public MethodVisitor visitMethod(int access, String name, String descriptor,
                                             @Nullable String signature, String @Nullable [] exceptions) {
                return new ElementLoad(found);
            }
        }, ClassReader.SKIP_DEBUG | ClassReader.SKIP_FRAMES);
        return found[0];
    }

    /**
     * Sets {@code found} when the method has both a cast and a load.
     */
    private static final class ElementLoad extends MethodVisitor {

        private final boolean[] found;

        /** Whether the instruction before is a call on a java.util object. */
        private boolean afterCollectionCall;

        private boolean castsAnElement;

        private boolean loads;

        private ElementLoad(boolean[] found) {
            super(Opcodes.ASM9);
            this.found = found;
        }

        @Override
        public void visitMethodInsn(int opcode, String owner, String name, String descriptor,
                                    boolean isInterface) {
            afterCollectionCall = opcode != Opcodes.INVOKESTATIC && opcode != Opcodes.INVOKESPECIAL
                    && owner.startsWith(COLLECTION_PACKAGE);
            loads |= ModuleUses.isLoad(owner, name, descriptor);
        }

        @Override
        public void visitTypeInsn(int opcode, String type) {
            castsAnElement |= afterCollectionCall && opcode == Opcodes.CHECKCAST && type.equals(CLASS);
            afterCollectionCall = false;
        }

        @Override
        public void visitEnd() {
            found[0] |= castsAnElement && loads;
        }

        @Override
        public void visitInsn(int opcode) {
            afterCollectionCall = false;
        }

        @Override
        public void visitVarInsn(int opcode, int varIndex) {
            afterCollectionCall = false;
        }

        @Override
        public void visitFieldInsn(int opcode, String owner, String name, String descriptor) {
            afterCollectionCall = false;
        }

        @Override
        public void visitLdcInsn(Object value) {
            afterCollectionCall = false;
        }

        @Override
        public void visitJumpInsn(int opcode, Label label) {
            afterCollectionCall = false;
        }

        @Override
        public void visitInvokeDynamicInsn(String name, String descriptor, Handle bootstrap,
                                           Object... arguments) {
            afterCollectionCall = false;
        }
    }
}
