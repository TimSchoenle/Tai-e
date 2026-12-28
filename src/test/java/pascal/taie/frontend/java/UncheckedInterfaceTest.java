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

import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Opcodes;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * The verifier treats an interface as {@code Object}: a class file may pass,
 * store and return any object, and an array of any reference type, where the
 * descriptor names an interface or an array of it. The value gets there
 * without a cast, so the cast the front end adds must not take it away.
 * <p>
 * Each case passes an {@code Object[]} as {@code Face[]} or an {@code Other},
 * which is no {@code Face}, as {@code Face}, on one way to its own method
 * {@code use}. The class is generated, as javac adds casts at most of these
 * places, and it is run on the real machine first.
 */
public class UncheckedInterfaceTest {

    private static final String MAIN = "Unchecked";

    private static final String FACE = "Unchecked$Face";

    private static final String ITEM = "Unchecked$Item";

    private static final String OTHER = "Unchecked$Other";

    private static final String OBJECT = "java/lang/Object";

    @TempDir
    static Path classes;

    @ParameterizedTest
    @CsvSource({
            "argument, true", "argument, false",
            "staticField, true", "staticField, false",
            "instanceField, true", "instanceField, false",
            "returned, true", "returned, false",
    })
    void theValueArrives(String way, boolean array) throws Exception {
        write(way, array);
        try (URLClassLoader loader = new URLClassLoader(new URL[]{classes.toUri().toURL()}, null)) {
            // the real machine verifies the class and calls the method in use
            Class.forName(MAIN, true, loader).getMethod("main", String[].class)
                    .invoke(null, (Object) new String[0]);
        }
        for (boolean ssa : new boolean[]{false, true}) {
            List<String> args = new ArrayList<>(List.of("-cp", classes.toString(), "-m", MAIN,
                    "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;only-app:true"));
            if (ssa) {
                args.add("--ssa");
            }
            Main.main(args.toArray(String[]::new));
            assertEquals(Set.of(array ? "<" + ITEM + ": void hit()>"
                            : "<" + OTHER + ": java.lang.String toString()>"),
                    called(), "ssa " + ssa);
        }
    }

    /**
     * @return what the call in {@code use} calls.
     */
    private static Set<String> called() {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN));
        Invoke call = Objects.requireNonNull(main.getDeclaredMethod("use")).getIR().invokes(false)
                .findFirst().orElseThrow();
        return pta.getCallGraph().getCalleesOf(call).stream()
                .map(JMethod::getSignature)
                .collect(Collectors.toSet());
    }

    private static void write(String way, boolean array) throws Exception {
        define(FACE, Opcodes.ACC_INTERFACE | Opcodes.ACC_ABSTRACT, face ->
                face.visitMethod(Opcodes.ACC_PUBLIC | Opcodes.ACC_ABSTRACT, "hit", "()V", null, null).visitEnd());
        define(ITEM, Opcodes.ACC_SUPER, item -> {
            constructor(item);
            MethodVisitor hit = item.visitMethod(Opcodes.ACC_PUBLIC, "hit", "()V", null, null);
            end(hit, Opcodes.RETURN);
        }, FACE);
        define(OTHER, Opcodes.ACC_SUPER, other -> {
            constructor(other);
            MethodVisitor text = other.visitMethod(Opcodes.ACC_PUBLIC, "toString", "()Ljava/lang/String;", null, null);
            text.visitLdcInsn("other");
            end(text, Opcodes.ARETURN);
        });
        String type = (array ? "[" : "") + "L" + FACE + ";";
        define(MAIN, Opcodes.ACC_SUPER, main -> {
            constructor(main);
            main.visitField(Opcodes.ACC_STATIC, "shared", type, null, null).visitEnd();
            main.visitField(0, "own", type, null, null).visitEnd();
            use(main, type, array);
            MethodVisitor back = main.visitMethod(Opcodes.ACC_STATIC, "back", "()" + type, null, null);
            value(back, array);
            end(back, Opcodes.ARETURN);
            way(main, way, type, array);
        });
    }

    /**
     * {@code main}: the value goes to {@code use} on one way.
     */
    private static void way(ClassWriter main, String way, String type, boolean array) {
        MethodVisitor run = main.visitMethod(Opcodes.ACC_PUBLIC | Opcodes.ACC_STATIC,
                "main", "([Ljava/lang/String;)V", null, null);
        switch (way) {
            case "argument" -> value(run, array);
            case "staticField" -> {
                value(run, array);
                run.visitFieldInsn(Opcodes.PUTSTATIC, MAIN, "shared", type);
                run.visitFieldInsn(Opcodes.GETSTATIC, MAIN, "shared", type);
            }
            case "instanceField" -> {
                create(run, MAIN);
                run.visitInsn(Opcodes.DUP);
                value(run, array);
                run.visitFieldInsn(Opcodes.PUTFIELD, MAIN, "own", type);
                run.visitFieldInsn(Opcodes.GETFIELD, MAIN, "own", type);
            }
            case "returned" -> run.visitMethodInsn(Opcodes.INVOKESTATIC, MAIN, "back", "()" + type, false);
            default -> throw new IllegalArgumentException(way);
        }
        run.visitMethodInsn(Opcodes.INVOKESTATIC, MAIN, "use", "(" + type + ")V", false);
        end(run, Opcodes.RETURN);
    }

    /**
     * {@code use}: calls {@code hit} on the element of the array, or
     * {@code toString} on the object.
     */
    private static void use(ClassWriter main, String type, boolean array) {
        MethodVisitor use = main.visitMethod(Opcodes.ACC_STATIC, "use", "(" + type + ")V", null, null);
        use.visitVarInsn(Opcodes.ALOAD, 0);
        if (array) {
            use.visitInsn(Opcodes.ICONST_0);
            use.visitInsn(Opcodes.AALOAD);
            use.visitMethodInsn(Opcodes.INVOKEINTERFACE, FACE, "hit", "()V", true);
        } else {
            use.visitMethodInsn(Opcodes.INVOKEVIRTUAL, OBJECT, "toString", "()Ljava/lang/String;", false);
            use.visitInsn(Opcodes.POP);
        }
        end(use, Opcodes.RETURN);
    }

    /**
     * Pushes an {@code Object[]} with an {@code Item}, or an {@code Other}.
     */
    private static void value(MethodVisitor method, boolean array) {
        if (array) {
            method.visitInsn(Opcodes.ICONST_1);
            method.visitTypeInsn(Opcodes.ANEWARRAY, OBJECT);
            method.visitInsn(Opcodes.DUP);
            method.visitInsn(Opcodes.ICONST_0);
            create(method, ITEM);
            method.visitInsn(Opcodes.AASTORE);
        } else {
            create(method, OTHER);
        }
    }

    private static void create(MethodVisitor method, String type) {
        method.visitTypeInsn(Opcodes.NEW, type);
        method.visitInsn(Opcodes.DUP);
        method.visitMethodInsn(Opcodes.INVOKESPECIAL, type, "<init>", "()V", false);
    }

    private static void constructor(ClassWriter type) {
        MethodVisitor init = type.visitMethod(0, "<init>", "()V", null, null);
        init.visitVarInsn(Opcodes.ALOAD, 0);
        init.visitMethodInsn(Opcodes.INVOKESPECIAL, OBJECT, "<init>", "()V", false);
        end(init, Opcodes.RETURN);
    }

    private static void end(MethodVisitor method, int opcode) {
        method.visitInsn(opcode);
        method.visitMaxs(0, 0);
        method.visitEnd();
    }

    private interface Content {

        void addTo(ClassWriter type);
    }

    private static void define(String name, int access, Content content, String... interfaces) throws Exception {
        ClassWriter type = new ClassWriter(ClassWriter.COMPUTE_MAXS);
        type.visit(Opcodes.V17, access | Opcodes.ACC_PUBLIC, name, null, OBJECT, interfaces);
        content.addTo(type);
        type.visitEnd();
        Files.write(classes.resolve(name + ".class"), type.toByteArray());
    }
}
