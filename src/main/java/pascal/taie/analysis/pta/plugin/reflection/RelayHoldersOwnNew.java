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
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.config.Options;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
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
import java.util.Enumeration;
import java.util.HexFormat;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;
import java.util.zip.ZipEntry;
import java.util.zip.ZipFile;

/**
 * Option {@code premise-relay-holders-own-new}: the constructor handle,
 * reflective construction, serialization constructor and
 * {@code Unsafe.allocateInstance} stops of {@link HeldTargets} do not stop
 * the relay rules of the three holders below; every other stop, and every
 * other holder or rule, is as without the option.
 * <p>
 * Premise S119-P2 (owner, accepted as worded, 2026-12-10):
 * "com.sun.jna.CallbackReference$DefaultCallbackProxy,
 * joptsimple.internal.MethodInvokingValueConverter and
 * com.google.common.reflect.Types$TypeVariableInvocationHandler are
 * instantiated only by the `new` constructor calls in their own library
 * code: no JDK, library or client code constructs them reflectively
 * (Constructor.newInstance, Class.newInstance), through a constructor method
 * handle (findConstructor/unreflectConstructor, REF_newInvokeSpecial) or a
 * serialization constructor, or allocates them with
 * Unsafe.allocateInstance."
 * <p>
 * The option stands down, with one log line per failed check, when a holder
 * class of the world
 * <ul>
 *     <li>is not the pinned class file: the SHA-256 of its class file, read
 *     from the jar (or directory) it was loaded from, is not
 *     the pin of the holder in the library data of that jar ({@value #KIND},
 *     {@link LibraryData}; a holder loaded from a directory has no data);</li>
 *     <li>is named by a class file outside that jar: a class file of
 *     another class path entry, or a class of the world loaded from
 *     elsewhere (the JDK), whose bytes hold the holder's internal
 *     ({@code a/b/C$D}) or binary ({@code a.b.C$D}) name, in any constant
 *     (class, descriptor, string); a class of the world whose class file the
 *     frontend has released (its IR is built) is read by the names in its
 *     members, statements and annotations instead;</li>
 *     <li>is {@code Serializable}.</li>
 * </ul>
 * The constructors of each holder and their visibility are logged, one line
 * per holder.
 */
final class RelayHoldersOwnNew {

    private static final Logger logger = LoggerFactory.getLogger(RelayHoldersOwnNew.class);

    static final String OPTION = "premise-relay-holders-own-new";

    /**
     * The holders of premise S119-P2.
     */
    static final List<String> HOLDERS = List.of(JnaRelay.PROXY, JoptRelay.CONVERTER, GuavaRelay.HANDLER);

    /**
     * The library data file of a jar that holds a holder: the SHA-256 of
     * the class file of each holder in that jar the premise was checked on.
     */
    static final String KIND = "relay-holders.pins";

    private static final String CLASS_SUFFIX = ".class";

    private static @Nullable Map<String, Set<String>> testPins;

    private final Set<JClass> holders;

    private RelayHoldersOwnNew(Set<JClass> holders) {
        this.holders = holders;
    }

    /**
     * Runs the checks on the holders of the world.
     *
     * @param data the library data of the solve (the pins, {@value #KIND})
     * @return the premise, or {@code null} when a check fails or no holder
     * is in the world (logged)
     */
    static @Nullable RelayHoldersOwnNew of(ClassHierarchy hierarchy, Options options, LibraryData data) {
        Map<JClass, Path> present = Maps.newLinkedHashMap();
        List<String> reasons = new ArrayList<>();
        for (String name : HOLDERS) {
            JClass holder = hierarchy.getClass(name);
            if (holder == null || holder.isPhantom()) {
                continue;
            }
            logger.info("{}: {} constructors {}", OPTION, name, constructors(holder));
            Path jar = originPath(holder);
            if (jar == null) {
                reasons.add(name + " has no class path entry it was loaded from");
                continue;
            }
            present.put(holder, jar);
            checkPin(holder, jar, data, reasons);
            String deserializable = RelayIr.deserializable(hierarchy, holder);
            if (deserializable != null) {
                reasons.add(deserializable);
            }
        }
        if (present.isEmpty() && reasons.isEmpty()) {
            logger.info("{} stands down: no holder class {} in the world", OPTION, HOLDERS);
            return null;
        }
        Set<Path> entries = classPath(options);
        int read = 0;
        for (Path entry : entries) {
            read += checkEntry(entry, present, reasons);
        }
        read += checkWorld(hierarchy, entries, present, reasons);
        if (!reasons.isEmpty()) {
            reasons.forEach(reason -> logger.info("{} stands down: {}", OPTION, reason));
            return null;
        }
        logger.info("{}: on for {}, class files pinned, not Serializable, named by no class file outside"
                        + " their jars ({} class path entries, {} class files read)",
                OPTION, present.keySet().stream().map(JClass::getName).toList(), entries.size(), read);
        return new RelayHoldersOwnNew(Set.copyOf(present.keySet()));
    }

    /**
     * @return whether the premise covers {@code holder}
     */
    boolean covers(JClass holder) {
        return holders.contains(holder);
    }

    /**
     * @return whether {@code obj} comes from a construction the premise
     * rules out for a holder: a reflective {@code newInstance} or
     * {@code Unsafe.allocateInstance}
     */
    static boolean isRuledOut(Obj obj) {
        return ReflectiveActionModel.isReflectiveObj(obj) || ClassObjModel.isAllocated(obj);
    }

    /**
     * @return whether {@code edge} is a call the premise rules out for a
     * holder's constructor: a reflective call ({@code Constructor.newInstance},
     * {@code Class.newInstance}) or a call at an {@code invokedynamic} (a
     * {@code REF_newInvokeSpecial} handle)
     */
    static boolean isRuledOut(Edge<CSCallSite, CSMethod> edge) {
        return edge instanceof ReflectiveCallEdge || edge.getCallSite().getCallSite().isDynamic();
    }

    /**
     * Test hook: replaces the pins of the library data, for every jar
     * (null restores the library data).
     */
    static void setTestPins(@Nullable Map<String, Set<String>> pins) {
        testPins = pins;
    }

    /**
     * @return the pinned digests of {@code holder} loaded from {@code jar}:
     * the pin in the file {@value #KIND} of that jar's library data, or null
     * if there is none
     */
    private static @Nullable Set<String> pinned(JClass holder, Path jar, LibraryData data) {
        Map<String, Set<String>> pins = testPins;
        if (pins != null) {
            return pins.get(holder.getName());
        }
        Path file = data.file(String.valueOf(jar.getFileName()), KIND);
        String pin = file == null ? null : LibraryData.pins(file).get(holder.getName());
        return pin == null ? null : Set.of(pin);
    }

    private static String constructors(JClass holder) {
        return holder.getDeclaredMethods().stream()
                .filter(JMethod::isConstructor)
                .map(m -> visibility(m) + " " + m.getSubsignature())
                .sorted()
                .collect(Collectors.joining(", ", "[", "]"));
    }

    private static String visibility(JMethod m) {
        if (m.isPublic()) {
            return "public";
        } else if (m.isProtected()) {
            return "protected";
        } else if (m.isPrivate()) {
            return "private";
        }
        return "package-private";
    }

    private static @Nullable Path originPath(JClass c) {
        String origin = c.getOrigin();
        return origin == null ? null : normalize(origin);
    }

    private static @Nullable Path normalize(String path) {
        try {
            return Path.of(path).toAbsolutePath().normalize();
        } catch (InvalidPathException e) {
            return null;
        }
    }

    private static String fileName(JClass c) {
        return c.getName().replace('.', '/') + CLASS_SUFFIX;
    }

    /**
     * @return the reason why the file {@value #KIND} of {@code jar} is not
     * accepted for the option (owner ruling S124-P13), or null if it is or
     * there is no such file (the test hook stands for accepted data)
     */
    private static @Nullable String refusal(Path jar, LibraryData data) {
        if (testPins != null) {
            return null;
        }
        Path file = data.file(String.valueOf(jar.getFileName()), KIND);
        return file == null ? null : LibraryData.refusal(file, OPTION);
    }

    private static void checkPin(JClass holder, Path jar, LibraryData data, List<String> reasons) {
        String refusal = refusal(jar, data);
        if (refusal != null) {
            reasons.add(refusal);
            return;
        }
        Set<String> pinned = pinned(holder, jar, data);
        if (pinned == null) {
            reasons.add(holder.getName() + " in " + jar + " has no pin (" + KIND + ")");
            return;
        }
        try {
            byte[] bytes = classFile(jar, fileName(holder));
            if (bytes == null) {
                reasons.add(jar + " has no class file " + fileName(holder));
            } else if (!pinned.contains(sha256(bytes))) {
                reasons.add(holder.getName() + " in " + jar + " differs from its pin (" + sha256(bytes) + ")");
            }
        } catch (IOException e) {
            reasons.add(jar + " cannot be read: " + e.getMessage());
        }
    }

    private static byte @Nullable [] classFile(Path entry, String name) throws IOException {
        if (Files.isDirectory(entry)) {
            Path file = entry.resolve(name);
            return Files.isRegularFile(file) ? Files.readAllBytes(file) : null;
        }
        try (ZipFile zip = new ZipFile(entry.toFile())) {
            ZipEntry e = zip.getEntry(name);
            if (e == null) {
                return null;
            }
            try (InputStream in = zip.getInputStream(e)) {
                return in.readAllBytes();
            }
        }
    }

    static String sha256(byte[] bytes) {
        try {
            return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes));
        } catch (NoSuchAlgorithmException e) {
            // every JDK has SHA-256 (MessageDigest specification)
            throw new IllegalStateException(e);
        }
    }

    /**
     * @return the class path and application class path entries, absolute
     * and normalized, in order
     */
    private static Set<Path> classPath(Options options) {
        Set<Path> entries = Sets.newLinkedSet();
        Stream.concat(options.getClassPath().stream(), options.getAppClassPath().stream())
                .map(RelayHoldersOwnNew::normalize)
                .forEach(p -> {
                    if (p != null) {
                        entries.add(p);
                    }
                });
        return entries;
    }

    /**
     * The names of the holders whose jar is not {@code entry}.
     */
    private record Needles(List<JClass> holders, List<byte[]> internal, List<byte[]> binary) {

        static Needles of(Map<JClass, Path> present, @Nullable Path entry) {
            List<JClass> holders = new ArrayList<>();
            List<byte[]> internal = new ArrayList<>();
            List<byte[]> binary = new ArrayList<>();
            present.forEach((holder, jar) -> {
                if (!jar.equals(entry)) {
                    holders.add(holder);
                    internal.add(holder.getName().replace('.', '/').getBytes(StandardCharsets.US_ASCII));
                    binary.add(holder.getName().getBytes(StandardCharsets.US_ASCII));
                }
            });
            return new Needles(holders, internal, binary);
        }

        /**
         * @return the holder whose name {@code bytes} hold, or {@code null}
         */
        @Nullable JClass find(byte[] bytes) {
            for (int i = 0; i < holders.size(); ++i) {
                if (contains(bytes, internal.get(i)) || contains(bytes, binary.get(i))) {
                    return holders.get(i);
                }
            }
            return null;
        }

        @Nullable JClass find(String text) {
            for (JClass holder : holders) {
                if (text.contains(holder.getName()) || text.contains(holder.getName().replace('.', '/'))) {
                    return holder;
                }
            }
            return null;
        }
    }

    /**
     * Reads the class files of a class path entry (a jar or a directory;
     * one that is neither has no class file).
     *
     * @return the number of class files read
     */
    private static int checkEntry(Path entry, Map<JClass, Path> present, List<String> reasons) {
        Needles needles = Needles.of(present, entry);
        if (needles.holders().isEmpty()) {
            return 0;
        }
        int read = 0;
        try {
            if (Files.isDirectory(entry)) {
                try (Stream<Path> files = Files.walk(entry)) {
                    for (Iterator<Path> it = files.filter(p -> p.toString().endsWith(CLASS_SUFFIX))
                            .sorted().iterator(); it.hasNext(); ) {
                        Path file = it.next();
                        ++read;
                        named(needles, Files.readAllBytes(file), entry + "!" + entry.relativize(file), reasons);
                    }
                }
            } else if (Files.isRegularFile(entry)) {
                try (ZipFile zip = new ZipFile(entry.toFile())) {
                    for (Enumeration<? extends ZipEntry> it = zip.entries(); it.hasMoreElements(); ) {
                        ZipEntry e = it.nextElement();
                        if (e.isDirectory() || !e.getName().endsWith(CLASS_SUFFIX)) {
                            continue;
                        }
                        ++read;
                        try (InputStream in = zip.getInputStream(e)) {
                            named(needles, in.readAllBytes(), entry + "!" + e.getName(), reasons);
                        }
                    }
                }
            }
        } catch (IOException e) {
            reasons.add("class path entry " + entry + " cannot be read: " + e.getMessage());
        }
        return read;
    }

    private static void named(Needles needles, byte[] bytes, String where, List<String> reasons) {
        JClass holder = needles.find(bytes);
        if (holder != null) {
            reasons.add(where + " names " + holder.getName());
        }
    }

    /**
     * Reads the classes of the world that come from no class path entry
     * (the JDK, a source file, a nested container).
     *
     * @return the number of classes read
     */
    private static int checkWorld(ClassHierarchy hierarchy, Set<Path> entries, Map<JClass, Path> present,
                                  List<String> reasons) {
        int read = 0;
        for (Iterator<JClass> it = hierarchy.allClasses().iterator(); it.hasNext(); ) {
            JClass c = it.next();
            Path origin = originPath(c);
            if (c.isPhantom() || (origin != null && entries.contains(origin))) {
                continue;
            }
            Needles needles = Needles.of(present, origin);
            if (needles.holders().isEmpty()) {
                continue;
            }
            ++read;
            JClass holder = c.getClassSource() instanceof AsmClassSource source
                    ? needles.find(source.reader().b)
                    : needles.find(releasedText(c));
            if (holder != null) {
                reasons.add(c.getName() + " (from " + (origin != null ? origin : "the JDK") + ") names "
                        + holder.getName());
            }
        }
        return read;
    }

    /**
     * @return the names a class whose class file is released holds: its
     * annotations, field types and annotations, method signatures,
     * annotations and statements
     */
    private static String releasedText(JClass c) {
        StringBuilder text = new StringBuilder(c.getName()).append('\n');
        c.getAnnotations().forEach(a -> text.append(a).append('\n'));
        for (JField f : c.getDeclaredFields()) {
            text.append(f.getType().getName()).append('\n');
            f.getAnnotations().forEach(a -> text.append(a).append('\n'));
        }
        for (JMethod m : c.getDeclaredMethods()) {
            text.append(m.getSignature()).append('\n');
            m.getAnnotations().forEach(a -> text.append(a).append('\n'));
            if (!m.isAbstract() && !m.isNative()) {
                for (Stmt stmt : m.getIR().getStmts()) {
                    text.append(stmt).append('\n');
                }
            }
        }
        return text.toString();
    }

    /**
     * @return whether {@code bytes} contain {@code pattern}, which is ASCII:
     * modified UTF-8 encodes an ASCII character as that byte and every other
     * character with bytes of 0x80 and above
     */
    static boolean contains(byte[] bytes, byte[] pattern) {
        int last = bytes.length - pattern.length;
        byte first = pattern[0];
        for (int i = 0; i <= last; ++i) {
            if (bytes[i] != first) {
                continue;
            }
            int j = 1;
            while (j < pattern.length && bytes[i + j] == pattern[j]) {
                ++j;
            }
            if (j == pattern.length) {
                return true;
            }
        }
        return false;
    }
}
