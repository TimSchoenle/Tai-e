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
import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.plugin.util.Decisions;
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
 * In the mode of option {@code reflection-encapsulated-fields-jdk-rules}
 * ({@link #jdkRules}) the check follows
 * {@code AccessibleObject.checkCanSetAccessible} of JDK 25 for callers
 * outside the JDK too: such a caller makes a field of a {@code java.} class
 * accessible iff the field is public in a public class, or protected and
 * static in a public class the caller is a subclass of (the package of a
 * {@code java.} class is exported to every module, and by the premise open
 * to none). So {@code setAccessible} or {@code trySetAccessible} of such a
 * caller opens the protected static fields of the public {@code java.}
 * superclasses of the caller it reaches; with an array, whose elements are
 * not followed, all of them. Where the caller's superclasses are not all
 * known, the field opens. A call of these methods whose caller class is not
 * known ({@link UnseenFieldOpeners}) opens every field, or for a reflective
 * call outside the JDK what its caller may open.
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

    private static final String OBJECT = "java.lang.Object";

    /**
     * Whether the check follows {@code checkCanSetAccessible} for callers
     * outside the JDK (option
     * {@code reflection-encapsulated-fields-jdk-rules}).
     */
    private final boolean jdkRules;

    /** The fields whose Field object was made accessible. */
    private final Set<JField> opened = Sets.newSet();

    /** The accesses that wait for their field to be opened. */
    private final Map<JField, List<Runnable>> waiting = Maps.newMap();

    /**
     * The call that opened every field, if one did.
     */
    private final List<Decisions.Decision> opens = new ArrayList<>();

    /**
     * The callers outside the JDK whose openable fields are open
     * ({@link #openAllBy}).
     */
    private final Set<JClass> openers = Sets.newSet();

    private boolean all;

    /**
     * The check of option {@code reflection-encapsulated-fields}.
     */
    EncapsulatedFields() {
        this(false);
    }

    /**
     * @param jdkRules whether the check follows
     *                 {@code checkCanSetAccessible} for callers outside the
     *                 JDK (option {@code reflection-encapsulated-fields-jdk-rules})
     */
    EncapsulatedFields(boolean jdkRules) {
        this.jdkRules = jdkRules;
    }

    /**
     * @return whether the check follows {@code checkCanSetAccessible} for
     * callers outside the JDK
     */
    boolean jdkRules() {
        return jdkRules;
    }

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
     *
     * @return whether {@code field} was opened now
     */
    boolean open(JField field) {
        if (!all && opened.add(field)) {
            List<Runnable> accesses = waiting.remove(field);
            if (accesses != null) {
                accesses.forEach(Runnable::run);
            }
            return true;
        }
        return false;
    }

    /**
     * {@code setAccessible} or {@code trySetAccessible} of the Field object
     * of {@code field} in {@code caller}, a class outside the JDK
     * ({@link #jdkRules} mode) or one of the JDK that {@link ModuleOpeners}
     * does not let open every field of the field's class: opens the field if
     * {@code checkCanSetAccessible} lets {@code caller} make it accessible as
     * a protected static field, or if that cannot be decided.
     *
     * @return whether {@code field} was opened now
     */
    boolean openBy(JField field, JClass caller) {
        return isEncapsulated(field) && field.getDeclaringClass().isPublic()
                && field.isProtected() && field.isStatic()
                && isSubclassOf(caller, field.getDeclaringClass()) != Boolean.FALSE
                && open(field);
    }

    /**
     * {@code setAccessible} of Field objects that are not followed, in
     * {@code caller}, a class outside the JDK ({@link #jdkRules} mode):
     * opens every field {@code checkCanSetAccessible} lets {@code caller}
     * make accessible, the protected static fields of its public
     * {@code java.} superclasses; every field when its superclasses are not
     * all known.
     */
    void openAllBy(JClass caller, Invoke call) {
        if (all || !openers.add(caller)) {
            return;
        }
        List<JField> fields = new ArrayList<>();
        for (JClass c = caller; ; c = c.getSuperClass()) {
            if (isUnknownLink(c)) {
                openAll(call);
                return;
            }
            if (c.getName().startsWith("java.") && c.isPublic()) {
                for (JField field : c.getDeclaredFields()) {
                    if (field.isProtected() && field.isStatic()) {
                        fields.add(field);
                    }
                }
            }
            if (c.getSuperClass() == null) {
                break;
            }
        }
        fields.forEach(this::open);
    }

    /**
     * Opens every field, at {@code call}.
     */
    void openAll(Invoke call) {
        if (!all) {
            all = true;
            logger.info("Encapsulated fields: every field opened by {}", call);
            opens.add(new Decisions.Decision("fields-all-opened", call, null, "all"));
            List<Runnable> accesses = new ArrayList<>();
            waiting.values().forEach(accesses::addAll);
            waiting.clear();
            accesses.forEach(Runnable::run);
        }
    }

    /**
     * @return the call that opened every field, and the fields an access
     * waits for that nothing opened
     */
    List<Decisions.Decision> decisions() {
        List<Decisions.Decision> decisions = new ArrayList<>(opens);
        waiting.keySet().forEach(field -> decisions.add(
                new Decisions.Decision("field-not-opened", null, null, field.toString())));
        return decisions;
    }

    private static boolean isEncapsulated(JField field) {
        JClass declaring = field.getDeclaringClass();
        return declaring.getName().startsWith("java.")
                && (!field.isPublic() || !declaring.isPublic());
    }

    private boolean hasLanguageAccess(JField field, JClass caller) {
        JClass declaring = field.getDeclaringClass();
        if (packageOf(caller).equals(packageOf(declaring))) {
            return true;
        }
        if (field.isProtected()) {
            if (jdkRules) {
                return isSubclassOf(caller, declaring) != Boolean.FALSE;
            }
            for (JClass c = caller; c != null; c = c.getSuperClass()) {
                if (c == declaring) {
                    return true;
                }
            }
        }
        return false;
    }

    /**
     * @return whether {@code clazz} is {@code ofClass} or a subclass of it
     * (as {@code AccessibleObject.isSubclassOf}), or {@code null} when a
     * superclass of {@code clazz} on the way is not known
     */
    private static @Nullable Boolean isSubclassOf(JClass clazz, JClass ofClass) {
        for (JClass c = clazz; ; c = c.getSuperClass()) {
            if (c == ofClass) {
                return Boolean.TRUE;
            }
            if (isUnknownLink(c)) {
                return null;
            }
            if (c.getSuperClass() == null) {
                return Boolean.FALSE;
            }
        }
    }

    /**
     * @return whether the superclass chain is not known at {@code clazz}: a
     * phantom class, or a class other than {@code java.lang.Object} and
     * interfaces without a superclass
     */
    private static boolean isUnknownLink(JClass clazz) {
        return clazz.isPhantom()
                || (clazz.getSuperClass() == null && !clazz.isInterface()
                && !clazz.getName().equals(OBJECT));
    }

    private static String packageOf(JClass clazz) {
        String name = clazz.getName();
        int dot = name.lastIndexOf('.');
        return dot < 0 ? "" : name.substring(0, dot);
    }
}
