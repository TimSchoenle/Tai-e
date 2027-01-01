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
import pascal.taie.World;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.config.ConfigException;
import pascal.taie.config.JdkImage;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.DirectoryStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Map;
import java.util.Set;

/**
 * Option {@code reflection-annotation-equals-members}: the
 * {@code Method.invoke} of
 * {@code sun.reflect.annotation.AnnotationInvocationHandler.equalsImpl}, by
 * which an annotation compares itself with an object that is not made by the
 * JDK, gets a target only from a Method object that denotes a member of an
 * annotation type: public, abstract, not synthetic and without parameters.
 * The test is on the denoted method; the dispatch on the receiver stays as it
 * is, so the body the receiver's class has for the member runs, wherever it is
 * declared.
 * <p>
 * The code of JDK 25.0.5 and of JDK 17.0.21 says so:
 * <ul>
 * <li>the Method objects are the elements of what {@code getMemberMethods()}
 * returns: the field {@code memberMethods}, which only this method writes, or
 * what {@code computeMemberMethods()} returns;</li>
 * <li>that is {@code type.getDeclaredMethods()} once
 * {@code validateAnnotationMethods} has thrown for every element that is
 * neither public, abstract and without parameters nor synthetic, static or
 * private; and {@code equalsImpl} skips a synthetic one;</li>
 * <li>{@code type} is an annotation type. The constructor throws for any
 * other class. The only other write is {@code UnsafeAccessor.setType}, which
 * only {@code readObject} calls, after {@code AnnotationType.getInstance} of
 * the same class, whose constructor throws for any other class.</li>
 * </ul>
 * Not seen by this: a write of the two fields through reflection, a method
 * handle or Unsafe by other code. Both are private, and no class outside of
 * {@code java.base} may open them unless its command line says so.
 * <p>
 * Stands down, with one log line naming the reason, unless the world reads a
 * JDK image in which the class files of the package
 * {@code sun.reflect.annotation} are together those of a pinned JDK. The
 * package is pinned whole: it holds every body above, and only its classes can
 * name the two writers. A method of a phantom class is kept, as nothing is
 * known of it.
 */
final class AnnotationEqualsMembers {

    private static final Logger logger = LoggerFactory.getLogger(AnnotationEqualsMembers.class);

    static final String OPTION = "reflection-annotation-equals-members";

    private static final String HANDLER = "sun.reflect.annotation.AnnotationInvocationHandler";

    private static final String EQUALS = "java.lang.Boolean equalsImpl(java.lang.Object,java.lang.Object)";

    private static final String PACKAGE_DIR = "/modules/java.base/sun/reflect/annotation";

    /** The digests of the package in JDK 25.0.5 and JDK 17.0.21 ({@link #digestInImage}). */
    static final Set<String> PINS = Set.of(
            "34f7ca92ee267f2f66311f345459c98790984b6c0e4a5f4a5362b610303e9701",
            "17d3a2a62dd1cea2a6e88bcbc71a478c3d30cea61eebfad6877f27e4540bc56b");

    /** Gives the digest of the package's class files. */
    @FunctionalInterface
    interface Digest {
        String get() throws IOException;
    }

    /** {@code equalsImpl}; the pinned body has one {@code Method.invoke}. */
    private final JMethod equals;

    private AnnotationEqualsMembers(JMethod equals) {
        this.equals = equals;
    }

    /**
     * Reads the option.
     *
     * @return the rule, or {@code null} when the option is off or the rule
     * stands down (logged)
     * @throws ConfigException if the option is on without string-constant
     *                         inference, whose Method.invoke handler is the
     *                         one that applies the rule (Solar has its own)
     */
    static @Nullable AnnotationEqualsMembers forSolver(Solver solver) {
        if (!solver.getOptions().getBoolean(OPTION)) {
            return null;
        }
        if (!"string-constant".equals(solver.getOptions().getString("reflection-inference"))) {
            throw new ConfigException(OPTION + " needs reflection-inference:string-constant");
        }
        return of(solver.getHierarchy(), JdkImage.isReadBy(World.get().getOptions()),
                AnnotationEqualsMembers::digestInImage);
    }

    /**
     * @param readsImage whether the world reads a JDK image
     * @return the rule, or {@code null} when it stands down (logged with its
     * reason) or the world has no such class (logged without the words
     * "stands down": there is no call to guard)
     */
    static @Nullable AnnotationEqualsMembers of(ClassHierarchy hierarchy, boolean readsImage, Digest digest) {
        JClass handler = hierarchy.getJREClass(HANDLER);
        if (readsImage && handler == null) {
            logger.info("{}: {} is not in the world, no call to guard", OPTION, HANDLER);
            return null;
        }
        String reason = standDownReason(readsImage, digest);
        JMethod equals = handler == null ? null : handler.getDeclaredMethod(Subsignature.get(EQUALS));
        if (reason == null && equals == null) {
            reason = HANDLER + " has no " + EQUALS;
        }
        if (reason != null) {
            logger.info("{} stands down: {}", OPTION, reason);
            return null;
        }
        logger.info("{}: on, Method.invoke in {} gets only members of annotation types", OPTION, equals);
        return new AnnotationEqualsMembers(equals);
    }

    /**
     * @return why the rule stands down (the text of its log line), or
     * {@code null} when the JDK's code is the one it was read in
     */
    static @Nullable String standDownReason(boolean readsImage, Digest digest) {
        if (!readsImage) {
            return "the world reads no JDK image";
        }
        String found;
        try {
            found = digest.get();
        } catch (IOException e) {
            return PACKAGE_DIR + " cannot be read from the JDK image: " + e.getMessage();
        }
        return PINS.contains(found) ? null
                : "the class files of " + PACKAGE_DIR + " differ from every pin: " + found;
    }

    /**
     * @return whether the {@code Method.invoke} call {@code invoke} gets no
     * target from a Method object that denotes {@code target}
     */
    boolean drops(Invoke invoke, JMethod target) {
        return invoke.getContainer() == equals && !isAnnotationMember(target);
    }

    static boolean isAnnotationMember(JMethod method) {
        JClass declaring = method.getDeclaringClass();
        return declaring.isPhantom()
                || Modifier.hasAnnotation(declaring.getModifiers())
                && method.isPublic() && method.isAbstract() && method.getParamCount() == 0
                && !Modifier.hasSynthetic(method.getModifiers());
    }

    /**
     * @return the SHA-256 over the name and the SHA-256 of every class file of
     * the package, in the order of the names, in the JDK image the world reads
     */
    static String digestInImage() throws IOException {
        Map<String, String> files = Maps.newOrderedMap();
        try (DirectoryStream<Path> classes = Files.newDirectoryStream(
                JdkImage.ofWorld().getPath(PACKAGE_DIR), "*.class")) {
            for (Path file : classes) {
                files.put(String.valueOf(file.getFileName()),
                        RelayHoldersOwnNew.sha256(Files.readAllBytes(file)));
            }
        }
        StringBuilder lines = new StringBuilder();
        files.forEach((name, sha) -> lines.append(name).append(' ').append(sha).append('\n'));
        return RelayHoldersOwnNew.sha256(lines.toString().getBytes(StandardCharsets.UTF_8));
    }
}
