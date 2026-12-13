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

package pascal.taie.analysis.pta.plugin.reflection;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.VoidType;

import java.io.IOException;
import java.net.URI;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.function.Predicate;

/**
 * Option {@code reflection-openers-annotation-members}: the
 * {@code AccessibleObject.setAccessible(AccessibleObject[], boolean)} call of
 * {@code sun.reflect.annotation.AnnotationInvocationHandler.computeMemberMethods()}
 * makes accessible only methods of the shape
 * {@code validateAnnotationMethods} lets through, so the array handler of
 * {@link ReflectiveActionModel} opens every member of that shape there
 * ({@link EncapsulatedMethods#openShape}) instead of every member, and no
 * field. JDK 25.0.5 source:
 * <pre>
 * final Method[] methods = type.getDeclaredMethods();
 * validateAnnotationMethods(methods);
 * AccessibleObject.setAccessible(methods, true);
 * return methods;
 * </pre>
 * {@code getDeclaredMethods} returns a new {@code Method[]} (a copy), so the
 * array holds Method objects only and no other code reaches it before the
 * call. {@code validateAnnotationMethods} throws an
 * {@code AnnotationFormatError} unless every element either is synthetic,
 * static or private, and without parameters (skipped), or has the modifiers
 * {@code PUBLIC | ABSTRACT} exactly, is no default method, has no
 * parameters and no exception types, and returns neither {@code void} nor an
 * array of arrays (and further return type and name rules, which the shape
 * does not test: a looser shape only opens more). So every member the call
 * makes accessible has {@link #SHAPE}. In JDK 17 the same body is
 * {@code run()} of the {@code PrivilegedAction}
 * {@code AnnotationInvocationHandler$1}.
 * <p>
 * The site applies only when the world reads the JDK the analysis runs on,
 * the class files of the site's class and of
 * {@code AnnotationInvocationHandler} (the validation) have one of the
 * site's SHA-256 pins each (JDK 25.0.5; JDK 17.0.21, the tests run), and the
 * method has exactly one {@code setAccessible(AccessibleObject[], boolean)}
 * call, whose array is the argument of its one
 * {@code validateAnnotationMethods} call; otherwise the rule stands down
 * (logged) and the call opens every member as without the option.
 */
final class AnnotationMemberOpeners {

    private static final Logger logger = LoggerFactory.getLogger(AnnotationMemberOpeners.class);

    /** The option that turns the rule on. */
    static final String OPTION = "reflection-openers-annotation-members";

    private static final String HANDLER = "sun.reflect.annotation.AnnotationInvocationHandler";

    private static final String SET_ACCESSIBLE_ARRAY =
            "void setAccessible(java.lang.reflect.AccessibleObject[],boolean)";

    private static final String VALIDATE = "validateAnnotationMethods";

    /**
     * The members {@code validateAnnotationMethods} lets through: synthetic,
     * static or private, without parameters; or public and abstract (and not
     * static, private or protected), without
     * parameters and exception types, returning neither {@code void} nor an
     * array of arrays.
     */
    static final Predicate<JMethod> SHAPE = new Predicate<>() {
        @Override
        public boolean test(JMethod m) {
            if (m.isConstructor() || m.isStaticInitializer() || m.getParamCount() != 0) {
                return false;
            }
            if (isSynthetic(m) && (m.isStatic() || m.isPrivate())) {
                return true;
            }
            return m.isPublic() && m.isAbstract() && !m.isStatic() && !m.isPrivate()
                    && !m.isProtected()
                    && m.getExceptions().isEmpty() && isElementReturn(m.getReturnType());
        }

        @Override
        public String toString() {
            return "validateAnnotationMethods";
        }
    };

    /**
     * A modelled site: the method with the {@code setAccessible} call, and
     * the SHA-256 pins of the class files its shape rests on, by class name.
     */
    record Site(String className, String subsignature, Map<String, Set<String>> pins) {
    }

    private static final String HANDLER_25 =
            "a196ad9326c283e066d798764db526edf4d8796ff9a671f14c644b4378ad32a3";

    private static final String HANDLER_17 =
            "f7300fb2750dcb77c6c833ccf4355680f4b69a55c8e33b32b94c2f31f1de2c73";

    private static final String HANDLER_ACTION_17 =
            "c971e2b72f2678bb8c0bccf8af27c916f7310c3b0825ef40cd6bb78d93c8d3a3";

    /** The modelled sites: JDK 25.0.5 and JDK 17.0.21. */
    static final List<Site> SITES = List.of(
            new Site(HANDLER, "java.lang.reflect.Method[] computeMemberMethods()",
                    Map.of(HANDLER, Set.of(HANDLER_25))),
            new Site(HANDLER + "$1", "java.lang.reflect.Method[] run()",
                    Map.of(HANDLER + "$1", Set.of(HANDLER_ACTION_17), HANDLER, Set.of(HANDLER_17))));

    /** The {@code setAccessible} call of the applied site. */
    private final Invoke call;

    private AnnotationMemberOpeners(Invoke call) {
        this.call = call;
    }

    /**
     * @param currentJre whether the world reads the JDK the analysis runs on
     * @return the rule at the site of {@link #SITES} that applies, or
     * {@code null} (logged) when none applies
     */
    static @Nullable AnnotationMemberOpeners of(ClassHierarchy hierarchy, boolean currentJre) {
        return of(hierarchy, currentJre, SITES, AnnotationMemberOpeners::sha256OfCurrentJre);
    }

    /**
     * {@link #of(ClassHierarchy, boolean)} over {@code sites}, with
     * {@code digest} giving the SHA-256 of a class file by class name (or
     * {@code null} when it cannot be read).
     */
    static @Nullable AnnotationMemberOpeners of(ClassHierarchy hierarchy, boolean currentJre,
                                               List<Site> sites,
                                               Function<String, @Nullable String> digest) {
        if (!currentJre) {
            logger.info("Reflection openers annotation members: stands down,"
                    + " the world does not read the JDK the analysis runs on");
            return null;
        }
        for (Site site : sites) {
            JClass clazz = hierarchy.getJREClass(site.className());
            if (clazz == null) {
                continue;
            }
            String reason = check(clazz, site, digest);
            if (reason != null) {
                logger.info("Reflection openers annotation members: {}#{} not applied, {}",
                        site.className(), site.subsignature(), reason);
                continue;
            }
            JMethod method = clazz.getDeclaredMethod(Subsignature.get(site.subsignature()));
            Invoke setAccessible = onlyCall(method, AnnotationMemberOpeners::isSetAccessibleArray);
            Invoke validate = onlyCall(method, i -> i.getMethodRef().getName().equals(VALIDATE));
            if (setAccessible == null || validate == null) {
                logger.info("Reflection openers annotation members: {}#{} not applied,"
                        + " not one setAccessible(AccessibleObject[], boolean) and one {} call",
                        site.className(), site.subsignature(), VALIDATE);
                continue;
            }
            Var array = setAccessible.getInvokeExp().getArg(0);
            if (validate.getInvokeExp().getArgCount() != 1 || validate.getInvokeExp().getArg(0) != array) {
                logger.info("Reflection openers annotation members: {}#{} not applied,"
                        + " the validated array is not the one made accessible",
                        site.className(), site.subsignature());
                continue;
            }
            logger.info("Reflection openers annotation members: on at {}", setAccessible);
            return new AnnotationMemberOpeners(setAccessible);
        }
        logger.info("Reflection openers annotation members: stands down, no site applies");
        return null;
    }

    /**
     * @return why {@code site} of {@code clazz} does not apply by its pins
     * and method, or {@code null} when they hold
     */
    private static @Nullable String check(JClass clazz, Site site,
                                          Function<String, @Nullable String> digest) {
        for (Map.Entry<String, Set<String>> pin : site.pins().entrySet()) {
            String sha = digest.apply(pin.getKey());
            if (sha == null) {
                return "the class file of " + pin.getKey() + " cannot be read";
            }
            if (!pin.getValue().contains(sha)) {
                return "the class file of " + pin.getKey() + " differs from every pin (" + sha + ")";
            }
        }
        JMethod method = clazz.getDeclaredMethod(Subsignature.get(site.subsignature()));
        if (method == null || method.isAbstract() || method.isNative()) {
            return "the method is not in the class";
        }
        return null;
    }

    private static @Nullable Invoke onlyCall(@Nullable JMethod method, Predicate<Invoke> test) {
        if (method == null) {
            return null;
        }
        List<Invoke> calls = method.getIR().invokes(false).filter(test).toList();
        return calls.size() == 1 ? calls.get(0) : null;
    }

    private static boolean isSetAccessibleArray(Invoke invoke) {
        return invoke.isStatic()
                && invoke.getMethodRef().getDeclaringClass().getName().equals("java.lang.reflect.AccessibleObject")
                && invoke.getMethodRef().getSubsignature().toString().equals(SET_ACCESSIBLE_ARRAY);
    }

    /**
     * @return whether {@code invoke} is the {@code setAccessible} call of
     * the applied site
     */
    boolean isSite(Invoke invoke) {
        return invoke == call;
    }

    private static boolean isSynthetic(JMethod method) {
        return Modifier.hasSynthetic(method.getModifiers());
    }

    /**
     * @return whether {@code type} may be the return type of an element that
     * {@code validateAnnotationMethods} lets through: not {@code void}, and
     * not an array of arrays
     */
    private static boolean isElementReturn(Type type) {
        if (type instanceof VoidType) {
            return false;
        }
        return !(type instanceof ArrayType array) || array.dimensions() == 1;
    }

    /**
     * @return the SHA-256 of the class file of {@code className} in
     * {@code java.base} of the JDK the analysis runs on, or {@code null}
     * when it cannot be read
     */
    private static @Nullable String sha256OfCurrentJre(String className) {
        String file = "/modules/java.base/" + className.replace('.', '/') + ".class";
        try {
            return RelayHoldersOwnNew.sha256(Files.readAllBytes(
                    FileSystems.getFileSystem(URI.create("jrt:/")).getPath(file)));
        } catch (IOException e) {
            logger.info("Reflection openers annotation members: {} cannot be read from jrt:/: {}",
                    className, e.getMessage());
            return null;
        }
    }
}
