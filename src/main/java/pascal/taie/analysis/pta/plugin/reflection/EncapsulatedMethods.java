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
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;

/**
 * {@code Method.invoke} and {@code Constructor.newInstance} of an
 * encapsulated method or constructor of the JDK (option
 * {@code reflection-encapsulated-methods:jdk-rules}): one of a class in a
 * {@code java.} package that is not public, or whose class is not public.
 * The same check as {@link EncapsulatedFields} in its jdk-rules mode, for
 * Method and Constructor objects (JDK 25 source):
 * <ul>
 * <li>{@code Method.invoke} and {@code Constructor.newInstance} call
 * {@code checkAccess(caller, ...)} unless {@code override} is set, and
 * {@code Reflection.verifyMemberAccess} lets a caller of another package
 * reach a member that is not public, or of a class that is not public,
 * only when the member is protected and the caller a subclass;</li>
 * <li>{@code override} is written only by {@code setAccessible0}, called
 * only by {@code setAccessible(boolean)} (of AccessibleObject, Method and
 * Constructor), {@code trySetAccessible} and
 * {@code setAccessible(AccessibleObject[], boolean)}, which pass
 * {@code checkCanSetAccessible(caller)}: a caller outside the declaring
 * module and outside {@code java.base} makes such a member accessible only
 * when it is protected and static in a public class the caller is a
 * subclass of, or when the package is open to the caller's module.</li>
 * </ul>
 * So the call waits until the caller has language access or the member
 * reached one of the setAccessible methods in a class of the JDK (every
 * class of the JDK counts as an opener, a superset of the declaring module
 * and {@code java.base}; with option {@code reflection-openers-module-precise}
 * only as {@link ModuleOpeners} says), or in a class outside the JDK that
 * {@code checkCanSetAccessible} lets open it. A setAccessible call with an
 * array in the JDK, whose elements are not followed, opens every member.
 * <p>
 * Premises: the consumer's S115 vh (no JDK module opens a {@code java.}
 * package to all modules, no {@code --add-opens} of one, no direct write of
 * {@code AccessibleObject.override}) and S120-P1 ("no native code calls
 * setAccessible/trySetAccessible, or AccessibleObject.setAccessible(
 * AccessibleObject[], boolean), on a Method or Constructor of a java.
 * class").
 */
final class EncapsulatedMethods {

    private static final Logger logger = LoggerFactory.getLogger(EncapsulatedMethods.class);

    /** The value of the option that turns the check on. */
    static final String JDK_RULES = "jdk-rules";

    private static final String OBJECT = "java.lang.Object";

    /** The members whose Method or Constructor object was made accessible. */
    private final Set<JMethod> opened = Sets.newSet();

    /** The calls that wait for their member to be opened. */
    private final Map<JMethod, List<Runnable>> waiting = Maps.newMap();

    /**
     * The calls that opened many members at once.
     */
    private final List<Decisions.Decision> opens = new ArrayList<>();

    /** The callers outside the JDK whose openable members are open. */
    private final Set<JClass> openers = Sets.newSet();

    private boolean all;

    /**
     * The shapes whose every member is open
     * ({@link #openShape}); empty unless option
     * {@code reflection-openers-annotation-members} opened one.
     */
    private final List<Predicate<JMethod>> shapes = new ArrayList<>();

    /** The members admitted by a shape of {@link #shapes} so far. */
    private final Set<JMethod> shapeAdmitted = Sets.newSet();

    /**
     * @return whether a caller in {@code caller} may call {@code member}
     * reflectively now; if not, {@code call} runs when the member is opened
     */
    boolean admits(JMethod member, JClass caller, Runnable call) {
        if (all || !isEncapsulated(member) || hasLanguageAccess(member, caller)
                || opened.contains(member)) {
            return true;
        }
        if (!shapes.isEmpty() && inShape(member)) {
            shapeAdmitted.add(member);
            return true;
        }
        waiting.computeIfAbsent(member, m -> new ArrayList<>()).add(call);
        return false;
    }

    /**
     * @return whether a reflective call of {@code member} waits for its
     * opening
     */
    boolean isWaiting(JMethod member) {
        return waiting.containsKey(member);
    }

    /**
     * Opens {@code member}: the calls that waited for it run.
     *
     * @return whether {@code member} was opened now
     */
    boolean open(JMethod member) {
        if (!all && opened.add(member)) {
            List<Runnable> calls = waiting.remove(member);
            if (calls != null) {
                calls.forEach(Runnable::run);
            }
            return true;
        }
        return false;
    }

    /**
     * {@code setAccessible} or {@code trySetAccessible} of the object of
     * {@code member} in {@code caller}, a class outside the JDK or one of the
     * JDK that {@link ModuleOpeners} does not let open every member of the
     * member's class: opens the member if {@code checkCanSetAccessible} lets
     * {@code caller} make it accessible as a protected static member, or if
     * that cannot be decided.
     *
     * @return whether {@code member} was opened now
     */
    boolean openBy(JMethod member, JClass caller) {
        return isEncapsulated(member) && member.getDeclaringClass().isPublic()
                && member.isProtected() && member.isStatic()
                && isSubclassOf(caller, member.getDeclaringClass()) != Boolean.FALSE
                && open(member);
    }

    /**
     * {@code setAccessible} of member objects that are not followed, in
     * {@code caller}, a class outside the JDK: opens the protected static
     * methods of its public {@code java.} superclasses; every member when
     * its superclasses are not all known.
     */
    void openAllBy(JClass caller, @Nullable Invoke call) {
        if (all || !openers.add(caller)) {
            return;
        }
        List<JMethod> members = new ArrayList<>();
        for (JClass c = caller; ; c = c.getSuperClass()) {
            if (isUnknownLink(c)) {
                openAll(call);
                return;
            }
            if (c.getName().startsWith("java.") && c.isPublic()) {
                for (JMethod method : c.getDeclaredMethods()) {
                    if (method.isProtected() && method.isStatic()) {
                        members.add(method);
                    }
                }
            }
            if (c.getSuperClass() == null) {
                break;
            }
        }
        members.forEach(this::open);
    }

    /**
     * Opens every member, at {@code call}.
     */
    void openAll(@Nullable Invoke call) {
        if (!all) {
            all = true;
            logger.info("Encapsulated methods: every method opened by {}", call);
            opens.add(new Decisions.Decision("methods-all-opened", call, null, "all"));
            List<Runnable> calls = new ArrayList<>();
            waiting.values().forEach(calls::addAll);
            waiting.clear();
            calls.forEach(Runnable::run);
        }
    }

    /**
     * Opens every member {@code shape} admits, at {@code call}: the calls
     * that wait for such a member run, and every later such member is
     * admitted ({@link #admits}). Opening the same shape again does nothing.
     */
    void openShape(Predicate<JMethod> shape, Invoke call) {
        if (all || shapes.contains(shape)) {
            return;
        }
        shapes.add(shape);
        opens.add(new Decisions.Decision("methods-shape-opened", call, null, shape.toString()));
        logger.info("Encapsulated methods: every member of shape {} opened by {}", shape, call);
        List<JMethod> members = new ArrayList<>();
        for (JMethod member : waiting.keySet()) {
            if (shape.test(member)) {
                members.add(member);
            }
        }
        List<Runnable> calls = new ArrayList<>();
        for (JMethod member : members) {
            shapeAdmitted.add(member);
            calls.addAll(waiting.remove(member));
        }
        calls.forEach(Runnable::run);
    }

    /**
     * @return the calls that opened many members, and the members a call
     * waits for that nothing opened
     */
    List<Decisions.Decision> decisions() {
        List<Decisions.Decision> decisions = new ArrayList<>(opens);
        waiting.keySet().forEach(member -> decisions.add(
                new Decisions.Decision("method-not-opened", null, null, member.toString())));
        return decisions;
    }

    private boolean inShape(JMethod member) {
        for (Predicate<JMethod> shape : shapes) {
            if (shape.test(member)) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return the number of encapsulated members a shape of
     * {@link #openShape} admitted so far
     */
    int shapeAdmittedCount() {
        return shapeAdmitted.size();
    }

    /**
     * @return the number of members opened one by one so far
     */
    int openedCount() {
        return opened.size();
    }

    /**
     * @return the number of members whose calls still wait
     */
    int waitingCount() {
        return waiting.size();
    }

    /**
     * @return whether every member was opened
     */
    boolean isAllOpen() {
        return all;
    }

    private static boolean isEncapsulated(JMethod member) {
        JClass declaring = member.getDeclaringClass();
        return declaring.getName().startsWith("java.")
                && (!member.isPublic() || !declaring.isPublic());
    }

    /**
     * @return whether the access flags of the class file of {@code clazz},
     * which the access check of the JDK reads, say public: so for a protected
     * nested class too, while a private one has the access of its package
     */
    static boolean isPublicInFile(JClass clazz) {
        return clazz.isPublic() || clazz.isProtected();
    }

    /**
     * @return whether {@code caller} may use {@code member}, which is not
     * public: it is of its package, or a subclass and the member protected.
     * An unknown superclass counts as the member's class
     */
    static boolean hasLanguageAccess(JMethod member, JClass caller) {
        JClass declaring = member.getDeclaringClass();
        if (isOfPackage(caller, declaring)) {
            return true;
        }
        return member.isProtected() && isSubclassOf(caller, declaring) != Boolean.FALSE;
    }

    /**
     * @return whether {@code clazz} is {@code ofClass} or a subclass of it,
     * or {@code null} when a superclass of {@code clazz} on the way is not
     * known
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

    private static boolean isUnknownLink(JClass clazz) {
        return clazz.isPhantom()
                || (clazz.getSuperClass() == null && !clazz.isInterface()
                && !clazz.getName().equals(OBJECT));
    }

    static boolean isOfPackage(JClass clazz, JClass other) {
        return packageOf(clazz).equals(packageOf(other));
    }

    private static String packageOf(JClass clazz) {
        String name = clazz.getName();
        int dot = name.lastIndexOf('.');
        return dot < 0 ? "" : name.substring(0, dot);
    }
}
