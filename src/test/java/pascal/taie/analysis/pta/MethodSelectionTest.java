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

package pascal.taie.analysis.pta;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.ClassVisitor;
import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Opcodes;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.graph.callgraph.CallGraphBuilder;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;

/**
 * Method selection (JVM Spec. 5.4.5, 5.4.6, invokespecial) of fixture {@code pta/dispatch},
 * which javac compiles and the JVM runs: the analysis reaches exactly the methods
 * that the run selects.
 */
class MethodSelectionTest {

    private static final Path SOURCES = Path.of("src/test/resources/pta/dispatch");

    private static final String MAIN = "MethodSelection";

    @TempDir
    Path classes;

    @BeforeEach
    void compile() throws IOException {
        List<String> args = new ArrayList<>(List.of(
                "-nowarn", "-Xlint:none", "--release", "17", "-d", classes.toString()));
        try (Stream<Path> files = Files.walk(SOURCES)) {
            files.filter(f -> f.toString().endsWith(".java")).map(Path::toString).forEach(args::add);
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(
                null, null, null, args.toArray(String[]::new)));
        rewrite(MAIN + "$Diamond", "d", null, 0, false);
        rewrite(MAIN + "$SuperCaller", null, null, 0, true);
        rewrite(MAIN + "$StaticHiderBase", null, "d", Opcodes.ACC_PUBLIC | Opcodes.ACC_STATIC, false);
        rewrite(MAIN + "$StaticTop", null, "m", Opcodes.ACC_PRIVATE, false);
        rewrite(MAIN + "$StaticMiddle", null, "m", Opcodes.ACC_STATIC, false);
        rewrite(MAIN + "$StaticCaller", null, null, 0, true);
    }

    /**
     * Makes classes that javac does not: without method {@code removed}, with the access
     * flags {@code access} of method {@code changed}, or with the calls of {@code SuperMiddle.m}
     * and {@code StaticMiddle.m} naming {@code SuperTop.m} and {@code StaticTop.m}.
     */
    private void rewrite(String name, @Nullable String removed, @Nullable String changed,
                         int access, boolean renameSuper) throws IOException {
        Path file = classes.resolve(name + ".class");
        ClassWriter writer = new ClassWriter(0);
        int[] changes = new int[1];
        new ClassReader(Files.readAllBytes(file)).accept(new ClassVisitor(Opcodes.ASM9, writer) {
            @Override
            public @Nullable MethodVisitor visitMethod(
                    int oldAccess, String method, String descriptor, String signature, String[] exceptions) {
                if (method.equals(removed)) {
                    changes[0]++;
                    return null;
                }
                int newAccess = oldAccess;
                if (method.equals(changed)) {
                    changes[0]++;
                    newAccess = access;
                }
                MethodVisitor next = super.visitMethod(
                        newAccess, method, descriptor, signature, exceptions);
                return new MethodVisitor(Opcodes.ASM9, next) {
                    @Override
                    public void visitMethodInsn(
                            int opcode, String owner, String callee, String type, boolean isInterface) {
                        boolean renamed = renameSuper && callee.equals("m")
                                && owner.endsWith("Middle");
                        if (renamed) {
                            changes[0]++;
                        }
                        super.visitMethodInsn(opcode, renamed ? owner.replace("Middle", "Top") : owner,
                                callee, type, isInterface);
                    }
                };
            }
        }, 0);
        assertEquals(1, changes[0], name);
        Files.write(file, writer.toByteArray());
    }

    private Set<String> execute() throws Exception {
        URL[] path = {classes.toUri().toURL()};
        Set<String> seen = new TreeSet<>();
        try (URLClassLoader loader = new URLClassLoader(path, ClassLoader.getPlatformClassLoader())) {
            Class<?> main = loader.loadClass(MAIN);
            main.getMethod("main", String[].class).invoke(null, (Object) new String[0]);
            for (Class<?> c : List.of(main, loader.loadClass("p.MethodSelectionHit"))) {
                for (Object name : (Collection<?>) c.getField("SEEN").get(null)) {
                    seen.add(name.toString());
                }
            }
        }
        return seen;
    }

    /**
     * @return the names that the reached methods record.
     */
    private static Set<String> reached(CallGraph<Invoke, JMethod> callGraph) {
        Set<String> names = new TreeSet<>();
        callGraph.reachableMethods()
                .filter(m -> m.getDeclaringClass().isApplication() && !m.isAbstract())
                .forEach(m -> m.getIR().invokes(true)
                        .filter(i -> i.isStatic() && i.getMethodRef().getName().equals("hit"))
                        .forEach(i -> names.add(((StringLiteral) i.getInvokeExp().getArg(0)
                                .getConstValue()).getString())));
        return names;
    }

    @ParameterizedTest
    @ValueSource(strings = {
            "cs:ci;call-batching:batched", "cs:ci;call-batching:per-object", "cs:1-obj"})
    void pointerAnalysisReachesWhatTheJvmSelects(String options) throws Exception {
        Set<String> expected = execute();
        assertEquals(24, expected.size(), expected.toString());
        Main.main("-cp", classes.toString(), "-m", MAIN,
                "-a", "pta=implicit-entries:false;handle-invokedynamic:true;" + options + ";");
        PointerAnalysisResult result = World.get().getResult(PointerAnalysis.ID);
        assertEquals(expected, reached(result.getCallGraph()));
    }

    /**
     * A private method is the only callee of its call, whatever the subclasses declare;
     * CHA has no lambda or reflection model, so only single edges are checked.
     */
    @Test
    void classHierarchyAnalysisSelectsTheSameCallees() {
        Main.main("-cp", classes.toString(), "-m", MAIN, "-a", "cg=algorithm:cha;");
        CallGraph<Invoke, JMethod> callGraph = World.get().getResult(CallGraphBuilder.ID);
        assertEquals(Set.of("PrivateBase.f"), calleesFrom(callGraph, MAIN + "$PrivateBase", "call"));
        assertEquals(Set.of("NestBase.f"), calleesFrom(callGraph, MAIN, "nestmate"));
        assertEquals(Set.of("SuperMiddle.m"), calleesFrom(callGraph, MAIN + "$SuperCaller", "call"));
        assertEquals(Set.of("InterfacePrivate.f"), calleesFrom(callGraph, MAIN, "interfacePrivate"));
    }

    private static Set<String> calleesFrom(
            CallGraph<Invoke, JMethod> callGraph, String className, String method) {
        JClass jclass = World.get().getClassHierarchy().getClass(className);
        assertNotNull(jclass);
        Set<String> names = new TreeSet<>();
        callGraph.getCalleesOfM(jclass.getDeclaredMethod(method)).forEach(callee -> {
            String owner = callee.getDeclaringClass().getSimpleName();
            names.add(owner.substring(owner.indexOf('$') + 1) + "." + callee.getName());
        });
        return names;
    }

    /**
     * The answers for a package-private method and for the method of the same subsignature that
     * does not override it are kept apart, whichever is asked first.
     */
    @Test
    void packagePrivateAnswersAreNotShared() {
        for (boolean baseFirst : new boolean[]{true, false}) {
            Main.buildWorld("-cp", classes.toString(), "-m", MAIN);
            ClassHierarchy hierarchy = World.get().getClassHierarchy();
            JClass subClass = hierarchy.getClass("q.OtherPackage$SamePackageMiddle");
            JClass top = hierarchy.getClass("p.PackageBase$SamePackage");
            assertNotNull(subClass);
            assertNotNull(top);
            JMethod packagePrivate = top.getDeclaredMethod("m");
            JMethod publicMethod = subClass.getDeclaredMethod("m");
            assertNotNull(packagePrivate);
            assertNotNull(publicMethod);
            for (JMethod m : baseFirst ? List.of(packagePrivate, publicMethod)
                    : List.of(publicMethod, packagePrivate)) {
                assertEquals(m, hierarchy.dispatch(subClass, m.getRef()));
            }
        }
    }

    /**
     * A reference through an interface resolves past the private methods of its superinterfaces.
     */
    @Test
    void privateMethodsOfSuperinterfacesDoNotResolve() {
        Main.buildWorld("-cp", classes.toString(), "-m", MAIN);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        JClass both = hierarchy.getClass(MAIN + "$SkipsPrivateInterface");
        JClass publicAgain = hierarchy.getClass(MAIN + "$PublicAgain");
        assertNotNull(both);
        assertNotNull(publicAgain);
        JMethod expected = publicAgain.getDeclaredMethod("e");
        assertNotNull(expected);
        MethodRef ref = MethodRef.get(
                both, "e", List.of(), expected.getReturnType(), false);
        assertEquals(expected, ref.resolveNullable());
        assertEquals(expected, hierarchy.dispatch(both, ref));
    }
}
