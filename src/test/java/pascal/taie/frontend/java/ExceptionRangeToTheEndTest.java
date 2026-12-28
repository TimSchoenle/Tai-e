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
import org.objectweb.asm.Label;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Opcodes;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.exception.CatchAnalysis;
import pascal.taie.backend.bytecode.ClassFileDumper;
import pascal.taie.ir.IR;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.Throw;
import pascal.taie.language.classes.JClass;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * An exception range that ends with the code covers the last instruction too.
 * No compiler known here puts a handler in front of such a range, so the class
 * is written by hand:
 * <pre>
 *     goto begin
 *   handler:
 *     print the text; return
 *   begin:
 *     new IllegalStateException
 *     [System.nanoTime()]
 *     athrow        // the range covers this, and the call if there is one
 * </pre>
 */
public class ExceptionRangeToTheEndTest {

    @TempDir
    Path original;

    @TempDir
    Path written;

    @ParameterizedTest
    @CsvSource({"false, false", "false, true", "true, false", "true, true"})
    void theLastInstructionIsCovered(boolean more, boolean ssa) throws IOException {
        Files.write(original.resolve("Ends.class"), endsWithACoveredThrow(more));
        assertEquals("caught", run(original));

        String[] args = {"-acp", original.toString(), "-m", "Ends", "--ssa"};
        Main.buildWorld(ssa ? args : List.of(args).subList(0, 4).toArray(String[]::new));
        JClass clazz = World.get().getClassHierarchy().getClass("Ends");
        IR ir = clazz.getDeclaredMethod("main").getIR();
        Stmt thrown = ir.stmts().filter(s -> s instanceof Throw).findFirst().orElseThrow();
        assertEquals(1, ir.getExceptionEntries().size());
        assertEquals(ir.getExceptionEntries(),
                CatchAnalysis.getPotentialCatchers(ir).get(thrown));
        for (int i = 0; i < ir.getStmts().size(); i++) {
            assertEquals(i, ir.getStmt(i).getIndex());
        }

        if (!ssa) {
            ClassFileDumper.dump(clazz, written, Opcodes.V17);
            assertEquals("caught", run(written));
        }
    }

    private static byte[] endsWithACoveredThrow(boolean more) {
        ClassWriter writer = new ClassWriter(ClassWriter.COMPUTE_FRAMES | ClassWriter.COMPUTE_MAXS);
        writer.visit(Opcodes.V17, Opcodes.ACC_PUBLIC, "Ends", null, "java/lang/Object", null);
        MethodVisitor main = writer.visitMethod(Opcodes.ACC_PUBLIC | Opcodes.ACC_STATIC,
                "main", "([Ljava/lang/String;)V", null, null);
        String exception = "java/lang/IllegalStateException";
        Label begin = new Label();
        Label handler = new Label();
        Label covered = new Label();
        Label end = new Label();
        main.visitTryCatchBlock(covered, end, handler, exception);
        main.visitCode();
        main.visitJumpInsn(Opcodes.GOTO, begin);
        main.visitLabel(handler);
        main.visitInsn(Opcodes.POP);
        main.visitFieldInsn(Opcodes.GETSTATIC, "java/lang/System", "out", "Ljava/io/PrintStream;");
        main.visitLdcInsn("caught");
        main.visitMethodInsn(Opcodes.INVOKEVIRTUAL, "java/io/PrintStream", "print",
                "(Ljava/lang/String;)V", false);
        main.visitInsn(Opcodes.RETURN);
        main.visitLabel(begin);
        main.visitTypeInsn(Opcodes.NEW, exception);
        main.visitInsn(Opcodes.DUP);
        main.visitMethodInsn(Opcodes.INVOKESPECIAL, exception, "<init>", "()V", false);
        main.visitLabel(covered);
        if (more) {
            main.visitMethodInsn(Opcodes.INVOKESTATIC, "java/lang/System", "nanoTime", "()J", false);
            main.visitInsn(Opcodes.POP2);
        }
        main.visitInsn(Opcodes.ATHROW);
        main.visitLabel(end);
        main.visitMaxs(0, 0);
        main.visitEnd();
        writer.visitEnd();
        return writer.toByteArray();
    }

    private static String run(Path classPath) throws IOException {
        Process process = new ProcessBuilder(
                Path.of(System.getProperty("java.home"), "bin", "java").toString(),
                "-cp", classPath.toString(), "Ends").redirectErrorStream(true).start();
        return new String(process.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    }
}
