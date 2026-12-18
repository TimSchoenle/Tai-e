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

package pascal.taie.analysis.pta.gson;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Option {@code guava-invokable-no-reflective}: {@code Method.invoke} and
 * {@code Constructor.newInstance} get no call edge into
 * {@code Invokable.from(Method)}, {@code TypeToken.method(Method)},
 * {@code Invokable.invoke(Object, Object...)},
 * {@code Invokable$MethodInvokable.invokeInternal(Object, Object[])}, or the
 * constructors {@code Invokable$MethodInvokable(Method)} and
 * {@code TypeToken$1(TypeToken, Method)} of the pinned Guava's
 * {@code com.google.common.reflect} (for {@code Method.invoke}: the method it
 * runs after dispatch on the receiver), and {@code Constructor.newInstance}
 * makes no object for those constructors.
 * <p>
 * These six are the only code that stores a Method into
 * {@code MethodInvokable#method} and runs it ({@code invokeInternal}'s
 * {@code Method.invoke}). No bytecode of the analysed class path outside
 * {@code com.google.common.reflect} calls them (checked below), so without
 * this option every Method they run reaches them through the analysis's
 * pooled reflective dispatch only.
 * <p>
 * Basis, of the form of coordinator ruling S120-C2 (confirmed by the owner,
 * S120-P7): "No code calls com.google.common.reflect.Invokable.from(Method),
 * TypeToken.method(Method), Invokable.invoke(Object, Object...),
 * Invokable$MethodInvokable.invokeInternal(Object, Object[]) or the
 * constructors of Invokable$MethodInvokable and TypeToken$1 by reflection
 * (Method.invoke, Constructor.newInstance), MethodHandle or Unsafe; Guava
 * 33.5.0, 33.6.0 or 33.8.0's own bytecode is their only caller." (The
 * versions are those the premise was read on, 33.5.0 by owner ruling
 * S124-P15; a Guava jar is covered only when its library data
 * guava-reflect.pins has the line
 * {@code #! accepted guava-invokable-no-reflective <premise>}.) In the analysis a method
 * handle gets call edges only at an invokedynamic site from a method handle
 * constant (none outside the package names them, checked) and Unsafe makes
 * no call edge; so the rule cuts the reflective edges.
 * <p>
 * Checks, any failure stands the option down with one log line (it is then
 * off for the solve): SD-PIN, the classes {@code Invokable},
 * {@code Invokable$MethodInvokable}, {@code TypeToken} and
 * {@code TypeToken$1} are there, and every class of the package is one of
 * a pinned Guava jar (library data {@value #KIND}: SHA-256 of the class files of the package), all of
 * one release ({@link PinnedRelease#of}); SD-ACCEPT, the data of that jar has
 * the line {@code #! accepted guava-invokable-no-reflective <premise>} (owner
 * ruling S124-P13); SD-MEMBER, the six methods are there;
 * SD-REF, no class outside {@code com.google.common.reflect} has a method
 * reference or method handle constant of a method named {@code from},
 * {@code method}, {@code invoke} or {@code invokeInternal} of
 * {@code Invokable}, {@code TypeToken} or a subclass of one, or of a
 * constructor of {@code MethodInvokable} or {@code TypeToken$1}, a string
 * constant {@code invokeInternal} or naming one of the four classes, or a
 * Class constant or descriptor naming {@code Invokable},
 * {@code MethodInvokable} or {@code TypeToken$1} (not {@code TypeToken},
 * which other libraries use as a type token). The names {@code from},
 * {@code method} and {@code invoke} are too common as names of other
 * members to be refused as strings; a member found by such a name, by
 * enumeration or by a name in no class file is the residual of the basis.
 */
public final class GuavaInvokableDoor {

    public static final String OPTION = "guava-invokable-no-reflective";

    private static final Logger logger = LoggerFactory.getLogger(GuavaInvokableDoor.class);

    private static final String PACKAGE = "com.google.common.reflect.";

    static final String INVOKABLE = PACKAGE + "Invokable";

    static final String METHOD_INVOKABLE = INVOKABLE + "$MethodInvokable";

    static final String TYPE_TOKEN = PACKAGE + "TypeToken";

    static final String TYPE_TOKEN_1 = TYPE_TOKEN + "$1";

    private static final List<String> CLASSES = List.of(INVOKABLE, METHOD_INVOKABLE,
            TYPE_TOKEN, TYPE_TOKEN_1);

    /**
     * The names a method reference outside the package may not have on
     * {@code Invokable}, {@code TypeToken} or a subclass of one.
     */
    private static final Set<String> NAMES = Set.of("from", "method", "invoke", "invokeInternal");

    private static final String INIT = "<init>";

    /**
     * The releases of a test fixture, or null for the library data.
     */
    private static volatile @Nullable List<PinnedRelease> testReleases;

    private final Set<JMethod> targets;

    private GuavaInvokableDoor(Set<JMethod> targets) {
        this.targets = targets;
    }

    /**
     * Test hook: replaces the pinned digests (null restores the library data).
     */
    static void setTestPins(@Nullable Map<String, String> pins) {
        setTestReleases(pins == null ? null
                : List.of(new PinnedRelease("the pinned Guava", pins,
                        GsonPins.acceptingAll(List.of(OPTION)))));
    }

    /**
     * Test hook: replaces the pinned releases (null restores the library data).
     */
    static void setTestReleases(@Nullable List<PinnedRelease> releases) {
        testReleases = releases;
    }

    /**
     * The library data file of a guava jar: the pins of every class of the
     * package.
     */
    static final String KIND = "guava-reflect.pins";

    /**
     * @return the pinned releases of the package: one per jar of the program
     * with the file {@value #KIND}, named by the jar file name
     */
    static List<PinnedRelease> releases(LibraryData data) {
        List<PinnedRelease> releases = testReleases;
        return releases != null ? releases : data.files(KIND).entrySet().stream()
                .map(e -> PinnedRelease.read(e.getKey(), e.getValue()))
                .toList();
    }

    /**
     * Runs the checks; call it before the IR of a pinned class is built
     * (the frontend then releases its class file).
     *
     * @param data the library data of the solve (the pins, {@value #KIND})
     * @return the rule, or null when it stands down (logged)
     */
    public static @Nullable GuavaInvokableDoor build(ClassHierarchy hierarchy, LibraryData data) {
        try {
            GuavaInvokableDoor rule = check(hierarchy, data);
            logger.info("{}: on, no reflective call edge into {}", OPTION, rule.targets);
            return rule;
        } catch (StandDown e) {
            logger.info("{} stands down (option off for this solve): {}", OPTION, e.getMessage());
            return null;
        }
    }

    static GuavaInvokableDoor check(ClassHierarchy hierarchy, LibraryData data) throws StandDown {
        JClass[] classes = new JClass[CLASSES.size()];
        for (int i = 0; i < classes.length; ++i) {
            JClass c = hierarchy.getClass(CLASSES.get(i));
            if (c == null) {
                throw new StandDown("SD-PIN", CLASSES.get(i) + " is missing");
            }
            classes[i] = c;
        }
        // the scan below skips the package: each of its classes must be the
        // pinned one, all of one release
        List<JClass> guava = hierarchy.allClasses()
                .filter(c -> c.getName().startsWith(PACKAGE)).toList();
        PinnedRelease release = PinnedRelease.of(releases(data), guava);
        List<String> mismatches = release.mismatches(guava);
        if (!mismatches.isEmpty()) {
            throw new StandDown("SD-PIN", mismatches.get(0));
        }
        String refusal = release.refusal(OPTION);
        if (refusal != null) {
            throw new StandDown("SD-ACCEPT", refusal);
        }
        Set<JMethod> targets = Set.of(
                member(classes[0], "com.google.common.reflect.Invokable from(java.lang.reflect.Method)"),
                member(classes[2], "com.google.common.reflect.Invokable method(java.lang.reflect.Method)"),
                member(classes[0], "java.lang.Object invoke(java.lang.Object,java.lang.Object[])"),
                member(classes[1], "java.lang.Object invokeInternal(java.lang.Object,java.lang.Object[])"),
                member(classes[1], "void <init>(java.lang.reflect.Method)"),
                member(classes[3], "void <init>(com.google.common.reflect.TypeToken,java.lang.reflect.Method)"));
        checkWorld(hierarchy, classes[0], classes[2]);
        return new GuavaInvokableDoor(targets);
    }

    private static JMethod member(JClass c, String subsignature) throws StandDown {
        JMethod m = c.getDeclaredMethod(Subsignature.get(subsignature));
        if (m == null) {
            throw new StandDown("SD-MEMBER", c + " has no " + subsignature);
        }
        return m;
    }

    /**
     * Outside {@code com.google.common.reflect}: the constants named in the
     * class comment (SD-REF).
     */
    private static void checkWorld(ClassHierarchy hierarchy, JClass invokable, JClass typeToken)
            throws StandDown {
        Set<String> strings = Set.of("invokeInternal",
                INVOKABLE, METHOD_INVOKABLE, TYPE_TOKEN, TYPE_TOKEN_1,
                internal(INVOKABLE), internal(METHOD_INVOKABLE), internal(TYPE_TOKEN),
                internal(TYPE_TOKEN_1));
        List<String> typeNames = List.of(internal(INVOKABLE), internal(METHOD_INVOKABLE),
                internal(TYPE_TOKEN_1));
        Set<String> constructed = Set.of(internal(METHOD_INVOKABLE), internal(TYPE_TOKEN_1));
        String[] found = new String[1];
        for (JClass c : hierarchy.allClasses().toList()) {
            if (c.getName().startsWith(PACKAGE)) {
                continue;
            }
            ConstantScan.scan(c, new ConstantScan.Visitor() {
                @Override
                public void methodRef(String owner, String name, String desc) {
                    check(owner, name, "a method reference of ");
                }

                @Override
                public void methodHandle(String owner, String name, String desc) {
                    check(owner, name, "a method handle constant of ");
                }

                @Override
                public void string(String value) {
                    if (found[0] == null && strings.contains(value)) {
                        found[0] = c + " has the string constant " + value;
                    }
                }

                @Override
                public void typeText(String text) {
                    for (String type : typeNames) {
                        if (found[0] == null && (text.equals(type) || text.contains("L" + type + ";"))) {
                            found[0] = c + " refers to " + type + " in " + text;
                        }
                    }
                }

                private void check(String owner, String name, String what) {
                    if (found[0] != null) {
                        return;
                    }
                    if (name.equals(INIT) ? constructed.contains(owner)
                            : NAMES.contains(name) && isSubclassOf(owner)) {
                        found[0] = c + " has " + what + owner + "#" + name;
                    }
                }

                private boolean isSubclassOf(String owner) {
                    JClass o = hierarchy.getClass(owner.replace('/', '.'));
                    return o != null && (hierarchy.isSubclass(invokable, o)
                            || hierarchy.isSubclass(typeToken, o));
                }
            });
            if (found[0] != null) {
                throw new StandDown("SD-REF", found[0]);
            }
        }
    }

    private static String internal(String binary) {
        return binary.replace('.', '/');
    }

    /**
     * @return whether a reflective call edge into {@code callee} is dropped
     * (for {@code Method.invoke}: the method after dispatch)
     */
    public boolean drops(JMethod callee) {
        return targets.contains(callee);
    }
}
