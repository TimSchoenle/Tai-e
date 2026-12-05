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

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * {@code Field.get} and {@code Field.set} of an encapsulated field of the JDK
 * (option {@code reflection-encapsulated-fields}): a field of a class in a
 * {@code java.} package that is not public, or whose class is not public. Core
 * reflection checks the caller's access before it reads or writes a field
 * whose {@code Field} object is not accessible, and only a caller in the
 * declaring module, or in one the package is opened to, may make it
 * accessible. So such a field is accessed only by a caller with language
 * access (the field's package, or a subclass for a protected field) or once
 * its {@code Field} object reached {@code setAccessible} or
 * {@code trySetAccessible} in a class of the JDK; the access waits until then.
 * A call of {@code setAccessible} with an array in the JDK, whose elements are
 * not followed, lets every field be accessed.
 * <p>
 * Premise (the consumer's S115 vh): no JDK module opens a {@code java.}
 * package to all modules, the client runs without {@code --add-opens} of one,
 * and no code writes {@code AccessibleObject.override} directly
 * ({@code Unsafe}, JNI).
 */
final class EncapsulatedFields {

    private static final Logger logger = LogManager.getLogger(EncapsulatedFields.class);

    private static final List<String> JDK_PACKAGES = List.of(
            "java.", "javax.", "jdk.", "sun.", "com.sun.");

    /** The fields whose Field object reached setAccessible in the JDK. */
    private final Set<JField> opened = Sets.newSet();

    /** The accesses that wait for their field to be opened. */
    private final Map<JField, List<Runnable>> waiting = Maps.newMap();

    private boolean all;

    /**
     * @return whether {@code clazz} is a class of the JDK, by its package
     */
    static boolean isJdk(JClass clazz) {
        String name = clazz.getName();
        return JDK_PACKAGES.stream().anyMatch(name::startsWith);
    }

    /**
     * @return whether a caller in {@code caller} may access {@code field}
     * reflectively now; if not, {@code access} runs when the field is opened
     */
    boolean admits(JField field, JClass caller, Runnable access) {
        if (all || !isEncapsulated(field) || hasLanguageAccess(field, caller) || opened.contains(field)) {
            return true;
        }
        waiting.computeIfAbsent(field, f -> new ArrayList<>()).add(access);
        return false;
    }

    /**
     * Opens {@code field}: the accesses that waited for it run.
     */
    void open(JField field) {
        if (!all && opened.add(field)) {
            List<Runnable> accesses = waiting.remove(field);
            if (accesses != null) {
                accesses.forEach(Runnable::run);
            }
        }
    }

    /**
     * Opens every field, at {@code call}.
     */
    void openAll(Invoke call) {
        if (!all) {
            all = true;
            logger.info("Encapsulated fields: every field opened by {}", call);
            List<Runnable> accesses = new ArrayList<>();
            waiting.values().forEach(accesses::addAll);
            waiting.clear();
            accesses.forEach(Runnable::run);
        }
    }

    private static boolean isEncapsulated(JField field) {
        JClass declaring = field.getDeclaringClass();
        return declaring.getName().startsWith("java.")
                && (!field.isPublic() || !declaring.isPublic());
    }

    private static boolean hasLanguageAccess(JField field, JClass caller) {
        JClass declaring = field.getDeclaringClass();
        if (packageOf(caller).equals(packageOf(declaring))) {
            return true;
        }
        if (field.isProtected()) {
            for (JClass c = caller; c != null; c = c.getSuperClass()) {
                if (c == declaring) {
                    return true;
                }
            }
        }
        return false;
    }

    private static String packageOf(JClass clazz) {
        String name = clazz.getName();
        int dot = name.lastIndexOf('.');
        return dot < 0 ? "" : name.substring(0, dot);
    }
}
