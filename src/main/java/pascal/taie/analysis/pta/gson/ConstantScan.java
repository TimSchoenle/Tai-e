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

package pascal.taie.analysis.pta.gson;

import org.objectweb.asm.ClassReader;
import org.objectweb.asm.Handle;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.Literal;
import pascal.taie.ir.exp.MethodHandle;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.proginfo.FieldRef;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.FieldStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.BytecodeDescriptors;
import pascal.taie.language.type.Type;

import java.util.List;

/**
 * Reads the method references, method handle constants and string
 * constants of a class (option {@code gson-read-closure}): from the
 * constant pool of its class file while the class still has it (no method
 * body is read), else from the IR of its methods (the frontend drops the
 * class file once it builds the IR of a method of the class).
 */
final class ConstantScan {

    /**
     * Receives the constants of a class; owners are internal names.
     */
    interface Visitor {

        void methodRef(String owner, String name, String desc);

        void methodHandle(String owner, String name, String desc);

        void string(String value);

        /**
         * Receives the internal name of a Class constant and the descriptor
         * of a NameAndType (also the name and type of an invokedynamic, so
         * the functional interface a lambda implements) or MethodType
         * constant; from the IR: class literals and the method type of each
         * invokedynamic. Ignored unless overridden.
         */
        default void typeText(String text) {
        }

        /**
         * Receives a Fieldref constant; from the IR: the field of each field
         * load and store and of each field method handle constant (in the
         * constant pool such a handle goes to {@link #methodHandle}).
         * Ignored unless overridden.
         */
        default void fieldRef(String owner, String name) {
        }
    }

    private ConstantScan() {
    }

    static void scan(JClass c, Visitor visitor) {
        if (c.getClassSource() instanceof AsmClassSource source) {
            scanPool(source.reader(), visitor);
        } else {
            for (JMethod m : c.getDeclaredMethods()) {
                if (!m.isAbstract() && !m.isNative()) {
                    scanIR(m, visitor);
                }
            }
        }
    }

    private static void scanPool(ClassReader reader, Visitor visitor) {
        char[] buf = new char[reader.getMaxStringLength()];
        int count = reader.getItemCount();
        for (int i = 1; i < count; ++i) {
            int offset = reader.getItem(i);
            if (offset == 0) {
                // the second slot of a long or double
                continue;
            }
            int tag = reader.readByte(offset - 1);
            switch (tag) {
                case 9 -> { // Fieldref (JVMS 4.4.2)
                    String owner = reader.readClass(offset, buf);
                    int nameAndType = reader.getItem(reader.readUnsignedShort(offset + 2));
                    visitor.fieldRef(owner, reader.readUTF8(nameAndType, buf));
                }
                case 10, 11 -> { // Methodref, InterfaceMethodref (JVMS 4.4.2)
                    String owner = reader.readClass(offset, buf);
                    int nameAndType = reader.getItem(reader.readUnsignedShort(offset + 2));
                    visitor.methodRef(owner, reader.readUTF8(nameAndType, buf),
                            reader.readUTF8(nameAndType + 2, buf));
                }
                case 15 -> { // MethodHandle (JVMS 4.4.8)
                    if (reader.readConst(i, buf) instanceof Handle handle) {
                        visitor.methodHandle(handle.getOwner(), handle.getName(), handle.getDesc());
                    }
                }
                case 8 -> { // String (JVMS 4.4.3)
                    if (reader.readConst(i, buf) instanceof String value) {
                        visitor.string(value);
                    }
                }
                case 7, 16 -> // Class (JVMS 4.4.1), MethodType (JVMS 4.4.9)
                        visitor.typeText(reader.readUTF8(offset, buf));
                case 12 -> // NameAndType (JVMS 4.4.6): the descriptor
                        visitor.typeText(reader.readUTF8(offset + 2, buf));
                default -> {
                }
            }
        }
    }

    private static void scanIR(JMethod m, Visitor visitor) {
        for (Stmt stmt : m.getIR().getStmts()) {
            if (stmt instanceof Invoke invoke) {
                InvokeExp exp = invoke.getInvokeExp();
                if (exp instanceof InvokeDynamic indy) {
                    visitor.typeText(descriptor(indy.getMethodType().getParamTypes(),
                            indy.getMethodType().getReturnType()));
                    visitHandle(indy.getBootstrapMethodHandle(), visitor);
                    indy.getBootstrapArgs().forEach(arg -> visitLiteral(arg, visitor));
                } else {
                    MethodRef ref = exp.getMethodRef();
                    visitor.methodRef(internalName(ref.getDeclaringClass()), ref.getName(),
                            descriptor(ref.getParameterTypes(), ref.getReturnType()));
                }
            } else if (stmt instanceof FieldStmt<?, ?> access) {
                FieldRef ref = access.getFieldRef();
                visitor.fieldRef(internalName(ref.getDeclaringClass()), ref.getName());
            } else if (stmt instanceof AssignLiteral assign) {
                visitLiteral(assign.getRValue(), visitor);
            }
        }
    }

    private static void visitLiteral(Literal literal, Visitor visitor) {
        if (literal instanceof StringLiteral string) {
            visitor.string(string.getString());
        } else if (literal instanceof ClassLiteral type) {
            visitor.typeText(BytecodeDescriptors.toBytecodeDescriptor(type.getTypeValue()));
        } else if (literal instanceof MethodHandle handle) {
            visitHandle(handle, visitor);
        }
    }

    /**
     * Passes a method handle constant of a method to
     * {@link Visitor#methodHandle} and one of a field to
     * {@link Visitor#fieldRef}.
     */
    private static void visitHandle(MethodHandle handle, Visitor visitor) {
        if (handle.isMethodRef()) {
            MethodRef ref = handle.getMethodRef();
            visitor.methodHandle(internalName(ref.getDeclaringClass()), ref.getName(),
                    descriptor(ref.getParameterTypes(), ref.getReturnType()));
        } else if (handle.isFieldRef()) {
            FieldRef ref = handle.getFieldRef();
            visitor.fieldRef(internalName(ref.getDeclaringClass()), ref.getName());
        }
    }

    static String internalName(JClass c) {
        return c.getName().replace('.', '/');
    }

    static String descriptor(List<Type> params, Type ret) {
        StringBuilder sb = new StringBuilder("(");
        params.forEach(t -> sb.append(BytecodeDescriptors.toBytecodeDescriptor(t)));
        return sb.append(')').append(BytecodeDescriptors.toBytecodeDescriptor(ret)).toString();
    }

    static String descriptor(JMethod m) {
        return descriptor(m.getParamTypes(), m.getReturnType());
    }
}
