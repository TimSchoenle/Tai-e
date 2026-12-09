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
import org.objectweb.asm.ClassReader;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassSource;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.nio.charset.StandardCharsets;
import java.util.Iterator;
import java.util.List;
import java.util.stream.Stream;

/**
 * Option {@code reflection-dmh-no-reflective}: {@code Method.invoke} and
 * {@code Constructor.newInstance} get no target declared by
 * {@code java.lang.invoke.DirectMethodHandle} or
 * {@code DirectMethodHandle$Holder}.
 * <p>
 * Premise (owner, S118-P6): no {@code Method.invoke} or
 * {@code Constructor.newInstance} in the client process targets a method of
 * {@code java.lang.invoke.DirectMethodHandle} or
 * {@code java.lang.invoke.DirectMethodHandle$Holder}.
 * <p>
 * The rule stands down, with one log line naming the reference, when a class
 * outside the JDK refers to {@code DirectMethodHandle} (its nested classes
 * included): a constant of its class file whose text holds the class name in
 * internal ({@code java/lang/invoke/DirectMethodHandle}) or binary
 * ({@code java.lang.invoke.DirectMethodHandle}) form. Every class constant,
 * member reference (through its class constant), descriptor and string
 * constant that names the class or a member of it is such a constant. The
 * classes of packages {@code java.}, {@code jdk.} and {@code sun.} that are
 * not application classes count as the JDK's. A class whose class file is no longer at hand (the frontend
 * releases it once the class's IR is built) cannot be read, and stands the
 * rule down too.
 */
final class DmhReflectiveTargets {

    private static final Logger logger = LoggerFactory.getLogger(DmhReflectiveTargets.class);

    static final String DMH = "java.lang.invoke.DirectMethodHandle";

    static final String HOLDER = DMH + "$Holder";

    private static final List<String> JDK_PACKAGES = List.of("java.", "jdk.", "sun.");

    private static final int CONSTANT_UTF8 = 1;

    private final @Nullable JClass dmh;

    private final @Nullable JClass holder;

    private DmhReflectiveTargets(@Nullable JClass dmh, @Nullable JClass holder) {
        this.dmh = dmh;
        this.holder = holder;
    }

    /**
     * @return the rule, or {@code null} when it stands down (logged)
     */
    static @Nullable DmhReflectiveTargets of(ClassHierarchy hierarchy) {
        String reference = findReference(hierarchy.allClasses(), DMH);
        if (reference != null) {
            logger.info("reflection-dmh-no-reflective stands down: {}", reference);
            return null;
        }
        logger.info("reflection-dmh-no-reflective: no class outside the JDK refers to {}", DMH);
        return new DmhReflectiveTargets(hierarchy.getJREClass(DMH), hierarchy.getJREClass(HOLDER));
    }

    /**
     * @return whether {@code target} is declared by
     * {@code DirectMethodHandle} or {@code DirectMethodHandle$Holder}
     */
    boolean drops(JMethod target) {
        JClass declaring = target.getDeclaringClass();
        return declaring == dmh || declaring == holder;
    }

    /**
     * @return the first reference to {@code className} by a class outside
     * the JDK, as a text for the log, or {@code null} if there is none
     */
    static @Nullable String findReference(Stream<JClass> classes, String className) {
        byte[] binary = className.getBytes(StandardCharsets.US_ASCII);
        byte[] internal = className.replace('.', '/').getBytes(StandardCharsets.US_ASCII);
        for (Iterator<JClass> it = classes.iterator(); it.hasNext(); ) {
            JClass clazz = it.next();
            if (!isJdk(clazz) && !clazz.isPhantom()) {
                String reference = findReference(clazz, binary, internal);
                if (reference != null) {
                    return reference;
                }
            }
        }
        return null;
    }

    private static @Nullable String findReference(JClass clazz, byte[] binary, byte[] internal) {
        ClassSource source = clazz.getClassSource();
        if (!(source instanceof AsmClassSource asm)) {
            return "the class file of " + clazz + " cannot be read (" + source + ")";
        }
        ClassReader reader = asm.reader();
        for (int i = 1; i < reader.getItemCount(); ++i) {
            int offset = reader.getItem(i);
            // the second slot of a long or double constant has no offset
            if (offset == 0 || reader.readByte(offset - 1) != CONSTANT_UTF8) {
                continue;
            }
            int length = reader.readUnsignedShort(offset);
            int start = offset + 2;
            if (contains(reader, start, length, binary) || contains(reader, start, length, internal)) {
                return clazz + " has the constant \"" + new String(
                        reader.readBytes(start, length), StandardCharsets.UTF_8) + "\"";
            }
        }
        return null;
    }

    /**
     * @return whether the bytes {@code [start, start + length)} of the class
     * file contain {@code pattern}, which is ASCII: modified UTF-8 encodes an
     * ASCII character as that byte and every other character with bytes of
     * 0x80 and above, so the bytes match exactly where the text does
     */
    private static boolean contains(ClassReader reader, int start, int length, byte[] pattern) {
        int last = start + length - pattern.length;
        for (int i = start; i <= last; ++i) {
            int j = 0;
            while (j < pattern.length && reader.readByte(i + j) == pattern[j]) {
                ++j;
            }
            if (j == pattern.length) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return whether {@code clazz} is in a JDK package and no application
     * class (a world class in such a package is read)
     */
    private static boolean isJdk(JClass clazz) {
        String name = clazz.getName();
        return !clazz.isApplication() && JDK_PACKAGES.stream().anyMatch(name::startsWith);
    }
}
