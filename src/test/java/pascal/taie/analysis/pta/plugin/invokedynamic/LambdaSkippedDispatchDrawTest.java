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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JClassLoader;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.VoidType;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The two conditions of {@link ReceiverTypeIndexes} under which a dispatch
 * left out draws no identity hash code first, on a fixture with the JRE and
 * its implicit entries, with the indexes as they are.
 */
class LambdaSkippedDispatchDrawTest {

    @AfterEach
    void reset() {
        World.reset();
        Probe.solver = null;
    }

    @Test
    void aVoidReferenceIsHashedBeforeTheFirstDispatchLeftOut() {
        Probe.skipped = 0;
        Probe.hashedVoidRef = null;
        Probe.OTHER_LOADERS.clear();
        Main.main("-java", "8", "-cp", "src/test/resources/pta/lambda",
                "-m", "LambdaBothCallTypes",
                "-a", "pta=cs:ci;implicit-entries:true;only-app:false;"
                        + "handle-invokedynamic:true;"
                        + "plugins:[" + Probe.class.getName() + "];");
        assertTrue(Probe.skipped > 0, "no dispatch was left out");
        assertTrue(Probe.hashedVoidRef != null,
                "no void reference was hashed before the first dispatch left out");
        assertEquals(1, World.get().getClassHierarchy().getClassLoaders().size());
        assertEquals(List.of(), Probe.OTHER_LOADERS);
    }

    /**
     * Sets indexes that read, before the first dispatch left out, whether a
     * void reference of a reachable method was hashed.
     */
    public static class Probe implements Plugin {

        /**
         * The references with a type of a loader other than the default.
         */
        static final List<String> OTHER_LOADERS = new ArrayList<>();

        private static @Nullable Solver solver;

        private static int skipped;

        private static @Nullable MethodRef hashedVoidRef;

        @Override
        public void setSolver(Solver solver) {
            Probe.solver = solver;
        }

        @Override
        public void onStart() {
            ClassHierarchy hierarchy = World.get().getClassHierarchy();
            JClass object = Objects.requireNonNull(hierarchy.getJREClass(ClassNames.OBJECT));
            set("ownTypeIndexes", new OwnCallTypeIndexes(hierarchy, object, null) {
                @Override
                ReceiverTypeIndexes.@Nullable Slots slotsFor(
                        ReceiverGroups<Type, ?> groups, JClass declaringClass) {
                    return record(groups, super.slotsFor(groups, declaringClass));
                }
            });
            set("typeIndexes", new ReceiverTypeIndexes(hierarchy, object, null) {
                @Override
                @Nullable
                Slots slotsFor(ReceiverGroups<Type, ?> groups, JClass declaringClass) {
                    return record(groups, super.slotsFor(groups, declaringClass));
                }
            });
        }

        @Override
        public void onFinish() {
            JClassLoader loader = World.get().getClassHierarchy().getDefaultClassLoader();
            forEachRef(ref -> {
                List<Type> types = new ArrayList<>(ref.getParameterTypes());
                types.add(ref.getReturnType());
                for (Type type : types) {
                    Type t = type instanceof ArrayType array ? array.baseType() : type;
                    if (t instanceof ClassType c && loaderOf(c) != loader) {
                        OTHER_LOADERS.add(ref.toString());
                    }
                }
            });
        }

        private static ReceiverTypeIndexes.@Nullable Slots record(
                ReceiverGroups<Type, ?> groups, ReceiverTypeIndexes.@Nullable Slots slots) {
            if (slots != null && slots.count() < groups.keyCount() && skipped++ == 0) {
                forEachRef(ref -> {
                    if (ref.getReturnType() == VoidType.VOID
                            && (int) field(ref, "cachedHash") != 0) {
                        hashedVoidRef = ref;
                    }
                });
            }
            return slots;
        }

        /**
         * Visits the references of the calls of the reachable methods; hashes
         * none of them.
         */
        private static void forEachRef(java.util.function.Consumer<MethodRef> action) {
            solver.getCallGraph().reachableMethods()
                    .map(csMethod -> csMethod.getMethod())
                    .filter(method -> !method.isAbstract() && !method.isNative())
                    .forEach(method -> method.getIR().invokes(false)
                            .forEach(invoke -> action.accept(invoke.getMethodRef())));
        }

        private static Object loaderOf(ClassType type) {
            return field(type, "loader");
        }

        private static void set(String name, Object value) {
            try {
                Field f = LambdaAnalysis.class.getDeclaredField(name);
                f.setAccessible(true);
                f.set(lambdaAnalysis(), value);
            } catch (ReflectiveOperationException e) {
                throw new AssertionError("cannot set " + name, e);
            }
        }

        private static LambdaAnalysis lambdaAnalysis() {
            for (Object plugin : (List<?>) field(field(solver, "plugin"), "allPlugins")) {
                if (plugin instanceof LambdaAnalysis lambda) {
                    return lambda;
                }
            }
            throw new AssertionError("no LambdaAnalysis");
        }

        private static Object field(Object owner, String name) {
            for (Class<?> c = owner.getClass(); c != null; c = c.getSuperclass()) {
                try {
                    Field f = c.getDeclaredField(name);
                    f.setAccessible(true);
                    return f.get(owner);
                } catch (NoSuchFieldException e) {
                    // declared in a superclass
                } catch (IllegalAccessException e) {
                    throw new AssertionError("cannot read " + name, e);
                }
            }
            throw new AssertionError("no field " + name);
        }
    }
}
