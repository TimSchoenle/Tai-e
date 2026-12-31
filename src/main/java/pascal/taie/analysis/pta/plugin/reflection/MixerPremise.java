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
import pascal.taie.World;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.CompilerNames;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.config.ConfigException;
import pascal.taie.config.JdkImage;
import pascal.taie.config.Options;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.type.BytecodeDescriptors;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HexFormat;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;
import java.util.zip.ZipFile;

/**
 * Owner premise S118-P9 (the mixer premise), option
 * {@code reflection-client-jars}: no class outside the client jars runs a
 * method or constructor of a client-jar class through
 * {@code Method.invoke}, {@code Constructor.newInstance},
 * {@code Class.newInstance} or a method handle it looked up, and none
 * allocates a client-jar object with {@code Unsafe.allocateInstance},
 * except at the allowed sites ({@link #ALLOWED}): the gson construct sinks,
 * gson's record accessor call (exception (2):
 * {@code ReflectiveTypeAdapterFactory$2#write}, @49 in gson 2.13.2 and
 * 2.14.0, @61 in gson 2.15.0; S120-P49, S124-P15), the static
 * {@code values()} of client enums
 * at {@code Class#getEnumConstantsShared}, and the call of
 * {@code jdk.internal.misc.Unsafe#allocateInstance} in
 * {@code sun.misc.Unsafe#allocateInstance}. Method handles from the
 * client's own invokedynamic bootstrap arguments are not reflective calls
 * here: the lambda model reads them from the call site.
 * <p>
 * A class is a client class if its class path entry
 * ({@link JClass#getOrigin()}) is one of the jars of the option. A calling
 * class is restricted if it is not a client class and is known to lie
 * outside the client jars: it has another class path entry, or it is a JDK
 * class (not an application class, {@code Project#isApp}). A caller of
 * unknown origin counts as a client class (not restricted); a target of
 * unknown origin is not a client class (kept).
 * <p>
 * The checks at the start (any failure stands the option down for the
 * solve, one log line per reason, at most {@value #MAX_LOG_LINES} lines):
 * SD1 a restricted class names a client class in a constant; SD2 a client
 * class refers to a method outside the client jars that takes a
 * {@code Class}, {@code Type}, {@code TypeToken}, {@code Method},
 * {@code Constructor}, {@code Field}, {@code RecordComponent},
 * {@code MethodHandle}, {@code MethodType} or {@code Lookup}, and the
 * method is not in the audited set (library data {@value #AUDITED}, one key
 * and its audit reference per line: the union of the files of the program's
 * jars and of the JDK, filed by the jar of the method's class, not checked);
 * SD3 a client jar has {@code META-INF/services}; SD4 a library jar or the
 * JDK's module image differs from its SHA-256 pin, the image from each of its pins (the file
 * {@value #PINS} of the jar's library data, {@link LibraryData}); SD5 a client jar is missing, unreadable or holds no
 * class of the world; and (SHAPE) an allowed site does not have its pinned shape.
 */
public final class MixerPremise {

    private static final Logger logger = LoggerFactory.getLogger(MixerPremise.class);

    /**
     * The library data file of the audited hand-offs (SD2) whose owner is a
     * class of the jar (in {@code jdk/}: of the JDK); the audited set is the
     * union over the program's jars and the JDK.
     */
    static final String AUDITED = "mixer-audited";

    public static final String OPTION = "reflection-client-jars";

    /**
     * The library data file of the SHA-256 of the jar (SD4; in {@code jdk/}:
     * of the module image), one line per jar, one line per audited image in
     * {@code jdk/}, and its acceptance line
     * {@code #! accepted reflection-client-jars <premise>} (owner ruling
     * S124-P13; without it the jar counts as not pinned).
     */
    static final String PINS = "mixer.pin";

    /**
     * The pin key of the JDK's module image ({@code lib/modules}).
     */
    static final String JDK_PIN = "jdk:modules";

    /**
     * The most lines one stand-down logs.
     */
    static final int MAX_LOG_LINES = 50;

    /**
     * The descriptors of the values whose hand-off SD2 audits.
     */
    private static final List<String> HANDED_TYPES = List.of(
            "Ljava/lang/Class;", "Ljava/lang/reflect/Type;",
            "Lcom/google/gson/reflect/TypeToken;", "Lcom/google/common/reflect/TypeToken;",
            "Ljava/lang/reflect/Method;", "Ljava/lang/reflect/Constructor;",
            "Ljava/lang/reflect/Field;", "Ljava/lang/reflect/RecordComponent;",
            "Ljava/lang/invoke/MethodHandle;", "Ljava/lang/invoke/MethodType;",
            "Ljava/lang/invoke/MethodHandles$Lookup;");

    private static final String CONSTRUCTOR_NEW_INSTANCE =
            "<java.lang.reflect.Constructor: java.lang.Object newInstance(java.lang.Object[])>";

    private static final String METHOD_INVOKE =
            "<java.lang.reflect.Method: java.lang.Object invoke(java.lang.Object,java.lang.Object[])>";

    /**
     * What an allowed site may reach in client classes.
     */
    enum Allowance {
        /**
         * Every client class and method.
         */
        ALL,
        /**
         * Only the static {@code values()} of an enum class.
         */
        ENUM_VALUES
    }

    /**
     * An allowed site: the only call of {@code callee} in the method
     * {@code method} (the only method of that name that is not a bridge, see
     * {@link #pinCandidates}) of {@code owner}; for a site in a lambda body
     * ({@code inLambda}), {@code method} is the method that encloses the
     * lambda, and the body is the one lambda body of that method (javac's
     * {@code lambda$<method>$<n>}, {@link CompilerNames#lambdaBodies}) that
     * calls {@code callee}, whatever its number. SD4 pins the bytes; the IR
     * keeps no offsets, so the shape check is the single call.
     */
    record Site(String owner, String method, boolean inLambda, String callee, Allowance allowance) {
    }

    static final List<Site> ALLOWED = List.of(
            new Site("com.google.gson.internal.ConstructorConstructor",
                    "newDefaultConstructor", true, CONSTRUCTOR_NEW_INSTANCE, Allowance.ALL),
            new Site("com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$RecordAdapter",
                    "finalize", false, CONSTRUCTOR_NEW_INSTANCE, Allowance.ALL),
            new Site("com.google.gson.internal.bind.ReflectiveTypeAdapterFactory$2",
                    "write", false, METHOD_INVOKE, Allowance.ALL),
            new Site("java.lang.Class", "getEnumConstantsShared", false, METHOD_INVOKE,
                    Allowance.ENUM_VALUES),
            new Site("sun.misc.Unsafe", "allocateInstance", false,
                    "<jdk.internal.misc.Unsafe: java.lang.Object allocateInstance(java.lang.Class)>",
                    Allowance.ALL));
    private static volatile @Nullable Set<String> testAudited;

    private static volatile @Nullable Map<String, Set<String>> testPins;

    /**
     * The premise of the last solver asked for (one solve at a time).
     */
    private static @Nullable Cached cached;

    private record Cached(Solver solver, @Nullable MixerPremise premise) {
    }

    private final Set<JClass> clientClasses;

    private final Map<Invoke, Allowance> allowed;

    private final List<String> standDownReasons;

    private MixerPremise(Set<JClass> clientClasses, Map<Invoke, Allowance> allowed,
                         List<String> standDownReasons) {
        this.clientClasses = clientClasses;
        this.allowed = allowed;
        this.standDownReasons = standDownReasons;
    }

    /**
     * @return the premise of the solver's solve, built on the first call;
     * null when option {@code reflection-client-jars} is not given.
     */
    public static synchronized @Nullable MixerPremise forSolver(Solver solver) {
        Cached c = cached;
        if (c == null || c.solver() != solver) {
            String value = solver.getOptions().getString(OPTION);
            MixerPremise premise = value == null ? null
                    : build(solver.getHierarchy(), World.get().getOptions(), parseClientJars(value),
                    LibraryData.of(solver.getOptions()));
            c = new Cached(solver, premise);
            cached = c;
        }
        return c.premise();
    }

    /**
     * Reads option {@code reflection-client-jars}: a '|'-separated list of
     * the paths of the client jars ('|' as in {@code gson-entry-jars}: ';'
     * separates the options and ':' occurs in Windows paths).
     *
     * @return the absolute, normalized paths
     * @throws ConfigException if a part is empty or blank or a path invalid
     */
    public static Set<Path> parseClientJars(String value) {
        Set<Path> jars = Sets.newSet();
        for (String part : value.split("\\|", -1)) {
            String path = part.strip();
            if (path.isEmpty()) {
                throw new ConfigException("reflection-client-jars: empty entry in '" + value + "'");
            }
            try {
                jars.add(Path.of(path).toAbsolutePath().normalize());
            } catch (InvalidPathException e) {
                throw new ConfigException("reflection-client-jars: invalid path " + path, e);
            }
        }
        return jars;
    }

    static MixerPremise build(ClassHierarchy hierarchy, Options options, Set<Path> clientJars,
                              LibraryData data) {
        List<JClass> all = hierarchy.allClasses().toList();
        Set<JClass> client = Collections.newSetFromMap(new IdentityHashMap<>());
        Set<String> clientNames = Sets.newSet();
        for (JClass c : all) {
            String origin = c.getOrigin();
            if (origin != null && clientJars.contains(Path.of(origin))) {
                client.add(c);
                clientNames.add(internalName(c));
            }
        }
        List<String> reasons = new ArrayList<>();
        checkClientJars(clientJars, all, reasons);
        Set<String> audited = audited(data);
        for (JClass c : all) {
            if (client.contains(c)) {
                checkHandOffs(c, clientNames, audited, reasons);
            } else if (isRestricted(c, client)) {
                checkConstants(c, clientNames, reasons);
            }
        }
        checkPins(all, client, options, pins(data), refusals(data), reasons);
        // after the scans: building the IR of a class drops its class file
        Map<Invoke, Allowance> allowed = allowedSites(hierarchy, reasons);
        if (!reasons.isEmpty()) {
            standDownLines(reasons).forEach(logger::info);
            return new MixerPremise(Set.of(), Map.of(), List.copyOf(reasons));
        }
        logger.info("reflection-client-jars: {} client classes, {} allowed sites",
                client.size(), allowed.size());
        return new MixerPremise(client, allowed, List.of());
    }

    /**
     * @return whether the option holds for this solve (no stand-down).
     */
    public boolean isActive() {
        return standDownReasons.isEmpty();
    }

    /**
     * @return every failed check in the order found (empty when active).
     */
    List<String> standDownReasons() {
        return standDownReasons;
    }

    /**
     * @return whether the reflective call at {@code site} that would run
     * {@code target} (a method, or a constructor through
     * {@code Constructor.newInstance}) cannot happen under the premise.
     */
    public boolean dropsMethod(Invoke site, JMethod target) {
        if (!dropsClass(site, target.getDeclaringClass(), Allowance.ENUM_VALUES)) {
            return false;
        }
        return allowed.get(site) != Allowance.ENUM_VALUES || !isEnumValues(target);
    }

    /**
     * @return whether the reflective construction, allocation or method
     * handle lookup at {@code site} of an object or member of class
     * {@code target} cannot happen under the premise.
     */
    public boolean dropsClass(Invoke site, JClass target) {
        return dropsClass(site, target, null);
    }

    private boolean dropsClass(Invoke site, JClass target, @Nullable Allowance passing) {
        if (!clientClasses.contains(target)
                || !isRestricted(site.getContainer().getDeclaringClass(), clientClasses)) {
            return false;
        }
        Allowance allowance = allowed.get(site);
        return allowance == null || allowance == passing;
    }

    private static boolean isEnumValues(JMethod m) {
        JClass superClass = m.getDeclaringClass().getSuperClass();
        return m.isStatic() && m.getName().equals("values") && m.getParamCount() == 0
                && superClass != null && superClass.getName().equals("java.lang.Enum");
    }

    /**
     * @return whether {@code c} is known to lie outside the client jars.
     */
    private static boolean isRestricted(JClass c, Set<JClass> client) {
        return !client.contains(c) && !c.isPhantom()
                && (c.getOrigin() != null || !c.isApplication());
    }

    static String internalName(JClass c) {
        return c.getName().replace('.', '/');
    }

    // ---- SD5, SD3 ----

    private static void checkClientJars(Set<Path> clientJars, List<JClass> all,
                                        List<String> reasons) {
        Set<Path> loaded = Sets.newSet();
        for (JClass c : all) {
            String origin = c.getOrigin();
            if (origin != null) {
                loaded.add(Path.of(origin));
            }
        }
        for (Path jar : clientJars.stream().sorted().toList()) {
            if (!Files.isRegularFile(jar)) {
                reasons.add("SD5: client jar " + jar + " is not a file");
                continue;
            }
            if (!loaded.contains(jar)) {
                reasons.add("SD5: no class of the world is from client jar " + jar);
            }
            try (ZipFile zip = new ZipFile(jar.toFile())) {
                if (zip.stream().anyMatch(e -> e.getName().startsWith("META-INF/services/"))) {
                    reasons.add("SD3: client jar " + jar + " has META-INF/services");
                }
            } catch (IOException e) {
                reasons.add("SD5: client jar " + jar + " cannot be read: " + e.getMessage());
            }
        }
    }

    // ---- SHAPE: the allowed sites ----

    private static Map<Invoke, Allowance> allowedSites(ClassHierarchy hierarchy,
                                                       List<String> reasons) {
        Map<Invoke, Allowance> sites = Maps.newMap();
        for (Site s : ALLOWED) {
            JClass owner = hierarchy.getClass(s.owner());
            if (owner == null) {
                // not in the world: nothing to allow
                continue;
            }
            List<JMethod> methods = s.inLambda()
                    ? CompilerNames.lambdaBodies(owner, s.method()).stream()
                    .filter(m -> !calls(m, s.callee()).isEmpty()).toList()
                    : pinCandidates(owner, s.method());
            List<Invoke> calls = methods.size() != 1 ? List.of() : calls(methods.get(0), s.callee());
            if (calls.size() != 1) {
                reasons.add("SHAPE: allowed site " + s.owner() + "#" + s.method()
                        + (s.inLambda() ? " (lambda body)" : "") + " has not its shape ("
                        + methods.size() + " methods, " + calls.size() + " calls of " + s.callee() + ")");
            } else {
                sites.put(calls.get(0), s.allowance());
            }
        }
        return sites;
    }

    /**
     * @return the calls of {@code callee} in {@code m} (none if it has no body)
     */
    private static List<Invoke> calls(JMethod m, String callee) {
        return m.isAbstract() || m.isNative() ? List.of()
                : m.getIR().invokes(false)
                .filter(i -> i.getMethodRef().toString().equals(callee)).toList();
    }

    /**
     * The methods of {@code owner} named {@code name} that may hold a pinned
     * site: every such method except compiler bridges (ACC_BRIDGE), which only
     * forward to the real method (e.g. gson's
     * {@code RecordAdapter#finalize(Object)} bridge of {@code finalize(Object[])}).
     * Other synthetic methods stay: a pinned site may sit in a lambda body.
     */
    static List<JMethod> pinCandidates(JClass owner, String name) {
        return owner.getDeclaredMethods().stream()
                .filter(m -> m.getName().equals(name)
                        && !m.getModifiers().contains(Modifier.BRIDGE))
                .toList();
    }

    // ---- SD2: hand-offs of client classes ----

    private static void checkHandOffs(JClass c, Set<String> clientNames, Set<String> audited,
                                      List<String> reasons) {
        Consumer<String> ref = key -> {
            int hash = key.indexOf('#');
            String owner = key.substring(0, hash);
            String desc = key.substring(key.lastIndexOf('#') + 1);
            if (!owner.startsWith("[") && !clientNames.contains(owner)
                    && handsOff(desc) && !audited.contains(key)) {
                reasons.add("SD2: " + c.getName() + " refers to " + key
                        + " (takes a type value, not in " + AUDITED + ")");
            }
        };
        if (c.getClassSource() instanceof AsmClassSource source) {
            methodRefs(source.reader(), ref);
        } else {
            for (JMethod m : c.getDeclaredMethods()) {
                if (!m.isAbstract() && !m.isNative()) {
                    m.getIR().invokes(true).forEach(i -> irRefs(i, ref));
                }
            }
        }
    }

    static boolean handsOff(String desc) {
        String params = desc.substring(1, desc.indexOf(')'));
        return HANDED_TYPES.stream().anyMatch(params::contains);
    }

    private static void methodRefs(ClassReader reader, Consumer<String> ref) {
        char[] buf = new char[reader.getMaxStringLength()];
        for (int i = 1; i < reader.getItemCount(); ++i) {
            int offset = reader.getItem(i);
            // offset 0: the second slot of a long or double
            if (offset != 0 && (reader.readByte(offset - 1) == 10
                    || reader.readByte(offset - 1) == 11)) { // (Interface)Methodref, JVMS 4.4.2
                String owner = reader.readClass(offset, buf);
                int nameAndType = reader.getItem(reader.readUnsignedShort(offset + 2));
                ref.accept(owner + "#" + reader.readUTF8(nameAndType, buf) + "#"
                        + reader.readUTF8(nameAndType + 2, buf));
            }
        }
    }

    private static void irRefs(Invoke invoke, Consumer<String> ref) {
        InvokeExp exp = invoke.getInvokeExp();
        List<MethodRef> refs = new ArrayList<>();
        if (exp instanceof InvokeDynamic indy) {
            if (indy.getBootstrapMethodHandle().isMethodRef()) {
                refs.add(indy.getBootstrapMethodHandle().getMethodRef());
            }
        } else {
            refs.add(exp.getMethodRef());
        }
        for (MethodRef r : refs) {
            StringBuilder desc = new StringBuilder("(");
            r.getParameterTypes().forEach(t -> desc.append(BytecodeDescriptors.toBytecodeDescriptor(t)));
            desc.append(')').append(BytecodeDescriptors.toBytecodeDescriptor(r.getReturnType()));
            ref.accept(r.getDeclaringClass().getName().replace('.', '/') + "#" + r.getName()
                    + "#" + desc);
        }
    }

    // ---- SD1: client names in restricted classes ----

    private static void checkConstants(JClass c, Set<String> clientNames, List<String> reasons) {
        Set<String> named = Sets.newSet();
        Consumer<String> text = s -> forEachName(s, name -> {
            if (clientNames.contains(name)) {
                named.add(name);
            }
        });
        if (c.getClassSource() instanceof AsmClassSource source) {
            utf8Constants(source.reader(), text);
        } else {
            // no class file left (its IR is built): every name in its members
            // and statements (more names than its constants, never fewer)
            for (JField f : c.getDeclaredFields()) {
                text.accept(f.getType().getName());
            }
            for (JMethod m : c.getDeclaredMethods()) {
                text.accept(m.getSignature());
                if (!m.isAbstract() && !m.isNative()) {
                    for (Stmt stmt : m.getIR().getStmts()) {
                        text.accept(stmt.toString());
                    }
                }
            }
        }
        named.stream().sorted().forEach(name -> reasons.add(
                "SD1: " + c.getName() + " (from " + originText(c) + ") names client class " + name));
    }

    private static String originText(JClass c) {
        String origin = c.getOrigin();
        return origin != null ? origin : "the JDK";
    }

    /**
     * Passes the text of every CONSTANT_Utf8 of the class file (class names,
     * descriptors, signatures, strings, member names; JVMS 4.4.7). The bytes
     * are read as UTF-8, which differs from modified UTF-8 only for NUL and
     * supplementary characters, neither of which occurs in a class name.
     */
    private static void utf8Constants(ClassReader reader, Consumer<String> text) {
        byte[] b = reader.b;
        for (int i = 1; i < reader.getItemCount(); ++i) {
            int offset = reader.getItem(i);
            if (offset != 0 && reader.readByte(offset - 1) == 1) {
                int length = reader.readUnsignedShort(offset);
                text.accept(new String(b, offset + 2, length, StandardCharsets.UTF_8));
            }
        }
    }

    /**
     * Passes every class name a text may hold, as an internal name: each run
     * of name characters (identifier parts and '/', after '.' is read as
     * '/'), and the parts of the run after leading descriptor letters
     * ({@code [}, {@code L} and the primitive letters, as in
     * {@code (ILnet/x/A;)V}).
     */
    static void forEachName(String text, Consumer<String> name) {
        String s = text.replace('.', '/');
        int n = s.length();
        int i = 0;
        while (i < n) {
            if (!isNameChar(s.charAt(i))) {
                ++i;
                continue;
            }
            int start = i;
            while (i < n && isNameChar(s.charAt(i))) {
                ++i;
            }
            for (int k = start; k < i; ++k) {
                name.accept(s.substring(k, i));
                if ("BCDFIJSZL".indexOf(s.charAt(k)) < 0) {
                    break;
                }
            }
        }
    }

    private static boolean isNameChar(char c) {
        return c == '/' || Character.isJavaIdentifierPart(c);
    }

    // ---- SD4: pins ----

    private static void checkPins(List<JClass> all, Set<JClass> client, Options options,
                                  Map<String, Set<String>> pins, Map<String, String> refusals,
                                  List<String> reasons) {
        Set<String> libraries = Sets.newSet();
        boolean jdk = false;
        for (JClass c : all) {
            if (client.contains(c) || c.isPhantom()) {
                continue;
            }
            String origin = c.getOrigin();
            if (origin != null) {
                libraries.add(origin);
            } else if (!c.isApplication()) {
                jdk = true;
            }
        }
        for (String origin : libraries.stream().sorted().toList()) {
            Path path = Path.of(origin);
            checkPin(path, String.valueOf(path.getFileName()), pins, refusals, reasons);
        }
        if (jdk) {
            Path modules = jdkModules(options);
            if (modules == null) {
                reasons.add("SD4: the JDK the analysis reads has no module image to check");
            } else {
                checkPin(modules, JDK_PIN, pins, refusals, reasons);
            }
        }
    }

    private static void checkPin(Path file, String key, Map<String, Set<String>> pins,
                                 Map<String, String> refusals,
                                 List<String> reasons) {
        Set<String> pinned = pins.get(key);
        if (pinned == null) {
            String refusal = refusals.get(key);
            reasons.add(refusal != null ? "SD4: " + refusal
                    : "SD4: " + file + " has no pin (" + key + ")");
            return;
        }
        if (!Files.isRegularFile(file)) {
            reasons.add("SD4: " + file + " is not a file");
            return;
        }
        try {
            if (!pinned.contains(sha256(file))) {
                reasons.add("SD4: " + file + " differs from its pin (" + key + ")");
            }
        } catch (IOException e) {
            reasons.add("SD4: " + file + " cannot be read: " + e.getMessage());
        }
    }

    /**
     * @return the module image the frontend reads the JDK from, or null for
     * another layout
     */
    private static @Nullable Path jdkModules(Options options) {
        JdkImage image = JdkImage.of(options);
        return image == null ? null : image.file();
    }

    static String sha256(Path file) throws IOException {
        MessageDigest digest = sha256();
        try (InputStream in = Files.newInputStream(file)) {
            byte[] buf = new byte[1 << 16];
            int n;
            while ((n = in.read(buf)) > 0) {
                digest.update(buf, 0, n);
            }
        }
        return HexFormat.of().formatHex(digest.digest());
    }

    private static MessageDigest sha256() {
        try {
            return MessageDigest.getInstance("SHA-256");
        } catch (NoSuchAlgorithmException e) {
            // every JDK has SHA-256 (MessageDigest specification)
            throw new IllegalStateException(e);
        }
    }

    // ---- library data and test hooks ----

    /**
     * Test hook: replaces the audited set (null restores the library data).
     */
    static void setTestAudited(@Nullable Set<String> audited) {
        testAudited = audited;
    }

    /**
     * Test hook: replaces the pins (null restores the library data).
     */
    static void setTestPins(@Nullable Map<String, Set<String>> pins) {
        testPins = pins;
    }

    /**
     * @return the keys of the audited hand-offs: those of the files
     * {@value #AUDITED} of the program's jars and of the JDK
     */
    static Set<String> audited(LibraryData data) {
        Set<String> audited = testAudited;
        if (audited != null) {
            return audited;
        }
        Set<String> keys = Sets.newSet();
        List<Path> files = new ArrayList<>(data.files(AUDITED).values());
        Path jdk = data.jdkFile(AUDITED);
        if (jdk != null) {
            files.add(jdk);
        }
        for (Path file : files) {
            LibraryData.lines(file).forEach(line -> keys.add(auditedKey(line)));
        }
        return keys;
    }

    /**
     * @param line a line of library data {@value #AUDITED}: a key
     *             ({@code owner#name#desc}), a tab and its audit reference
     * @return the key
     * @throws IllegalStateException if the line has no audit reference
     */
    static String auditedKey(String line) {
        int tab = line.indexOf('\t');
        if (tab <= 0 || line.substring(tab + 1).isBlank()) {
            throw new IllegalStateException("entry without audit reference in " + AUDITED + ": " + line);
        }
        return line.substring(0, tab);
    }

    /**
     * @return the pins: the file {@value #PINS} of each of the program's
     * jars by the jar file name, and that of the JDK by {@value #JDK_PIN};
     * a file without its acceptance line gives no pin ({@link #refusals})
     */
    static Map<String, Set<String>> pins(LibraryData data) {
        Map<String, Set<String>> pins = testPins;
        if (pins != null) {
            return pins;
        }
        Map<String, Set<String>> read = Maps.newMap();
        pinFiles(data).forEach((key, file) -> {
            Set<String> pin = pin(file, key.equals(JDK_PIN));
            if (LibraryData.refusal(file, OPTION) == null) {
                read.put(key, pin);
            }
        });
        return read;
    }

    /**
     * @return the reasons why a file {@value #PINS} is not accepted for the
     * option (owner ruling S124-P13), by the key of {@link #pins}; none for
     * the test hook
     */
    static Map<String, String> refusals(LibraryData data) {
        if (testPins != null) {
            return Map.of();
        }
        Map<String, String> refusals = Maps.newMap();
        pinFiles(data).forEach((key, file) -> {
            String refusal = LibraryData.refusal(file, OPTION);
            if (refusal != null) {
                refusals.put(key, refusal);
            }
        });
        return refusals;
    }

    /**
     * @return the files {@value #PINS} of the program's jars by the jar
     * file name, and that of the JDK by {@value #JDK_PIN}
     */
    private static Map<String, Path> pinFiles(LibraryData data) {
        Map<String, Path> files = Maps.newLinkedHashMap();
        files.putAll(data.files(PINS));
        Path jdk = data.jdkFile(PINS);
        if (jdk != null) {
            files.put(JDK_PIN, jdk);
        }
        return files;
    }

    /**
     * A jar has one pin: another build of it has another file name. The
     * module images of all JDKs are filed in one place, so their file holds
     * one line per audited image; the image read must be one of them.
     *
     * @return the lines of a file {@value #PINS}
     * @throws IllegalStateException if it has no line, a line twice, or
     *                               (unless {@code several}) more than one
     */
    private static Set<String> pin(Path file, boolean several) {
        List<String> lines = LibraryData.lines(file);
        if (!several && lines.size() != 1) {
            throw new IllegalStateException(file + " has " + lines.size() + " pin lines, not one");
        }
        Set<String> pins = Set.copyOf(lines);
        if (pins.isEmpty() || pins.size() != lines.size()) {
            throw new IllegalStateException(file + " has no pin line, or one twice");
        }
        return pins;
    }

    /**
     * @param reasons the failed checks, at least one
     * @return the log lines of a stand-down: a head line and one line per
     * reason, at most {@link #MAX_LOG_LINES} lines (the last one then says
     * how many reasons are left out).
     */
    static List<String> standDownLines(List<String> reasons) {
        List<String> lines = new ArrayList<>();
        lines.add("reflection-client-jars stands down (option off for this solve): "
                + reasons.size() + " reason(s)");
        int room = MAX_LOG_LINES - 1;
        int shown = reasons.size() <= room ? reasons.size() : room - 1;
        for (int i = 0; i < shown; ++i) {
            lines.add("reflection-client-jars stand-down reason " + (i + 1) + ": " + reasons.get(i));
        }
        if (shown < reasons.size()) {
            lines.add("reflection-client-jars: " + (reasons.size() - shown)
                    + " more stand-down reason(s) not logged");
        }
        return lines;
    }
}
