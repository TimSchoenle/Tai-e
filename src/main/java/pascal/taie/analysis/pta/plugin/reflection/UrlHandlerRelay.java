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
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.config.Options;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.FieldStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ClassType;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Enumeration;
import java.util.Iterator;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;
import java.util.zip.ZipEntry;
import java.util.zip.ZipFile;

/**
 * Option {@code reflection-relay-urlhandler}: the targets of the
 * {@code Method.invoke} in {@code com.ibm.icu.impl.URLHandler#get(URL)}
 * (line 113, {@code m.invoke(null, new Object[]{url})}) are the static
 * methods named {@code get} with the one parameter {@code java.net.URL}; a
 * target outside them is held back ({@link HeldTargets}, never a receiver).
 * <p>
 * Premise S119-P6 (owner, accepted as worded, 2026-12-10):
 * "com.ibm.icu.impl.URLHandler.handlers and the HashMap it holds are accessed
 * only by URLHandler's own bytecode (the putstatic in &lt;clinit&gt; and the
 * getstatic + Map.get in get(URL)): no code reads or writes that field by
 * reflection (Field.get/set, MethodHandle, VarHandle), by sun.misc or
 * jdk.internal.misc Unsafe, or by instrumentation. So handlers.get returns
 * only Methods that &lt;clinit&gt; put there, i.e.
 * cl.getDeclaredMethod("get", {URL.class}) results."
 * <p>
 * The bytecode part (icu4j 78.3 when the premise was read; another icu4j is
 * covered only by accepted library data; class file pinned by its SHA-256): the
 * field {@code handlers} is private static final; {@code <clinit>} stores
 * in it a local that is null or a new {@code HashMap} whose only call
 * besides its constructor is {@code put(key, m)} with
 * {@code m = Class.forName(value).getDeclaredMethod("get", params)}, where
 * {@code params} is a local {@code new Class[1]} whose one store is
 * {@code URL.class} at index 0. {@code getDeclaredMethod} returns a method
 * declared with that name and exactly those parameter types (any return
 * type and modifiers). {@code get(URL)} calls {@code Method.invoke} once,
 * on {@code (Method) handlers.get(protocol)}, with a null receiver: an
 * instance method throws {@code NullPointerException} before it runs, so
 * only a static method runs.
 * <p>
 * The option stands down, with one log line per failed check, when
 * {@code URLHandler} is not in the world or is
 * <ul>
 *     <li>not the pinned class file (the pin of its jar in the library data,
 *     {@value #KIND}; a class loaded from a directory has no data; the class
 *     file read from the jar it was loaded from);</li>
 *     <li>{@code Serializable};</li>
 *     <li>of another shape: {@code handlers} not private static final of
 *     type {@code Map}, written otherwise than once in {@code <clinit>} or
 *     read outside {@code get(URL)}, or the
 *     {@code Method.invoke} of {@code get(URL)} not the only one, or not on
 *     a cast of {@code Map.get} of that read;</li>
 *     <li>named, together with the text {@code handlers}, by another class
 *     file of the class path or by a class of the world loaded from
 *     elsewhere (a {@code getstatic} or {@code putstatic} of the field from
 *     another class needs both in its constant pool).</li>
 * </ul>
 */
final class UrlHandlerRelay {

    private static final Logger logger = LoggerFactory.getLogger(UrlHandlerRelay.class);

    static final String OPTION = "reflection-relay-urlhandler";

    static final String RELAY = "icu URLHandler#get";

    static final String HANDLER = "com.ibm.icu.impl.URLHandler";

    /**
     * The library data file of the jar of {@link #HANDLER}: its pin,
     * {@code <binary class name> <SHA-256 of the class file>}.
     */
    static final String KIND = "relay-urlhandler.pins";

    private static final String FIELD = "handlers";

    private static final String URL = "java.net.URL";

    private static final String MAP = "java.util.Map";

    private static final Subsignature GET = Subsignature.get(HANDLER + " get(" + URL + ")");

    private static final String CLASS_SUFFIX = ".class";

    private static @Nullable String testPin;

    private UrlHandlerRelay() {
    }

    /**
     * The rule of the relay.
     */
    private record Rule(Invoke site, Set<JMethod> targets) implements HeldTargets.Rule {

        @Override
        public boolean admits(JMethod target) {
            return targets.contains(target);
        }

        @Override
        public boolean holdsIn(Context context, Solver solver) {
            return true;
        }

        @Override
        public String name() {
            return RELAY;
        }

        @Override
        public String option() {
            return OPTION;
        }
    }

    /**
     * Test hook: replaces the pin of the library data (null restores it).
     */
    static void setTestPin(@Nullable String pin) {
        testPin = pin;
    }

    /**
     * @return the pin of {@link #HANDLER} in the file {@value #KIND} of the
     * library data of {@code origin}, or null if there is none
     */
    private static @Nullable String pin(Path origin, LibraryData data) {
        String pin = testPin;
        if (pin != null) {
            return pin;
        }
        Path file = data.file(String.valueOf(origin.getFileName()), KIND);
        return file == null ? null : LibraryData.pins(file).get(HANDLER);
    }

    /**
     * Runs the checks.
     *
     * @param data the library data of the solve (the pin, {@value #KIND})
     * @return the rule, or {@code null} when a check fails (each logged)
     */
    static HeldTargets.@Nullable Rule of(ClassHierarchy hierarchy, Options options, LibraryData data) {
        JClass handler = hierarchy.getClass(HANDLER);
        if (handler == null || handler.isPhantom()) {
            logger.info("{} (premise S119-P6) stands down: no class {} in the world", OPTION, HANDLER);
            return null;
        }
        List<String> reasons = new ArrayList<>();
        Path origin = normalize(handler.getOrigin());
        if (origin == null) {
            reasons.add(HANDLER + " has no class path entry it was loaded from");
        } else {
            checkPin(origin, data, reasons);
        }
        String deserializable = RelayIr.deserializable(hierarchy, handler);
        if (deserializable != null) {
            reasons.add(deserializable);
        }
        Invoke site = checkShape(handler, reasons);
        Set<Path> entries = classPath(options);
        int read = 0;
        for (Path entry : entries) {
            read += checkEntry(entry, origin, reasons);
        }
        read += checkWorld(hierarchy, entries, handler, reasons);
        if (!reasons.isEmpty() || site == null) {
            reasons.forEach(reason -> logger.info("{} (premise S119-P6) stands down: {}", OPTION, reason));
            return null;
        }
        Set<JMethod> targets = hierarchy.allClasses()
                .filter(c -> !c.isPhantom())
                .flatMap(c -> c.getDeclaredMethods().stream())
                .filter(UrlHandlerRelay::isTarget)
                .collect(Collectors.toUnmodifiableSet());
        logger.info("{} (premise S119-P6): on, {} takes {} methods (class file pinned, not Serializable,"
                        + " {} named with {} by no other class file: {} class path entries, {} class files read)",
                OPTION, site, targets.size(), HANDLER, FIELD, entries.size(), read);
        return new Rule(site, targets);
    }

    /**
     * @return whether {@code method} is a static method {@code get(URL)} of
     * any return type
     */
    static boolean isTarget(JMethod method) {
        return method.isStatic() && method.getName().equals("get")
                && method.getParamCount() == 1
                && method.getParamType(0) instanceof ClassType type && type.getName().equals(URL);
    }

    /**
     * @return the reason why the file {@value #KIND} of {@code origin} is
     * not accepted for the option (owner ruling S124-P13), or null if it is
     * or there is no such file (the test hook stands for accepted data)
     */
    private static @Nullable String refusal(Path origin, LibraryData data) {
        if (testPin != null) {
            return null;
        }
        Path file = data.file(String.valueOf(origin.getFileName()), KIND);
        return file == null ? null : LibraryData.refusal(file, OPTION);
    }

    private static void checkPin(Path origin, LibraryData data, List<String> reasons) {
        String refusal = refusal(origin, data);
        if (refusal != null) {
            reasons.add(refusal);
            return;
        }
        String file = HANDLER.replace('.', '/') + CLASS_SUFFIX;
        String pin = pin(origin, data);
        if (pin == null) {
            reasons.add(HANDLER + " in " + origin + " has no pin (" + KIND + ")");
            return;
        }
        try {
            byte[] bytes = classFile(origin, file);
            if (bytes == null) {
                reasons.add(origin + " has no class file " + file);
            } else if (!pin.equals(RelayHoldersOwnNew.sha256(bytes))) {
                reasons.add(HANDLER + " in " + origin + " differs from its pin ("
                        + RelayHoldersOwnNew.sha256(bytes) + ")");
            }
        } catch (IOException e) {
            reasons.add(origin + " cannot be read: " + e.getMessage());
        }
    }

    /**
     * @return the {@code Method.invoke} of {@code get(URL)}, or {@code null}
     * when the shape differs (the reason added)
     */
    private static @Nullable Invoke checkShape(JClass handler, List<String> reasons) {
        JField field = handler.getDeclaredField(FIELD);
        JMethod get = handler.getDeclaredMethod(GET);
        JMethod clinit = handler.getClinit();
        if (!RelayIr.isPrivateFinal(field, MAP, true) || !RelayIr.hasBody(get) || !get.isStatic()
                || !RelayIr.hasBody(clinit)) {
            reasons.add("no private static final Map " + FIELD + ", static get(URL) or <clinit> in " + HANDLER);
            return null;
        }
        List<StoreField> stores = new ArrayList<>();
        List<LoadField> loads = new ArrayList<>();
        for (JMethod method : handler.getDeclaredMethods()) {
            if (!RelayIr.hasBody(method)) {
                continue;
            }
            method.getIR().forEach(stmt -> {
                if (stmt instanceof FieldStmt<?, ?> access && RelayIr.isField(access.getFieldRef(), field)) {
                    if (stmt instanceof StoreField store) {
                        stores.add(store);
                    } else if (stmt instanceof LoadField load) {
                        loads.add(load);
                    }
                }
            });
        }
        if (stores.size() != 1 || stores.get(0).getRValue().getMethod() != clinit
                || !loads.stream().allMatch(load -> load.getLValue().getMethod() == get)) {
            reasons.add(FIELD + " is not written once in <clinit> and read only in get(URL): "
                    + stores.size() + " writes, " + loads.size() + " reads");
            return null;
        }
        Invoke site = RelayIr.onlyMethodInvoke(get);
        IR ir = get.getIR();
        Var base = site == null ? null : RelayIr.base(site);
        DefinitionStmt<?, ?> cast = base == null ? null : RelayIr.onlyDefinition(ir, base);
        DefinitionStmt<?, ?> lookup = cast instanceof Cast c
                ? RelayIr.onlyDefinition(ir, c.getRValue().getValue()) : null;
        Var map = lookup instanceof Invoke call && RelayIr.isCallOf(call, MAP, "get")
                ? RelayIr.base(call) : null;
        if (map == null || !RelayIr.isStaticFieldLoad(ir, map, field)) {
            reasons.add("get(URL) does not call Method.invoke once, on a cast of " + FIELD + ".get");
            return null;
        }
        return site;
    }

    private static @Nullable Path normalize(@Nullable String path) {
        if (path == null) {
            return null;
        }
        try {
            return Path.of(path).toAbsolutePath().normalize();
        } catch (InvalidPathException e) {
            return null;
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

    private static Set<Path> classPath(Options options) {
        Set<Path> entries = Sets.newLinkedSet();
        Stream.concat(options.getClassPath().stream(), options.getAppClassPath().stream())
                .map(UrlHandlerRelay::normalize)
                .forEach(p -> {
                    if (p != null) {
                        entries.add(p);
                    }
                });
        return entries;
    }

    private static final byte[] CLASS_NAME = HANDLER.replace('.', '/').getBytes(StandardCharsets.US_ASCII);

    private static final byte[] FIELD_NAME = FIELD.getBytes(StandardCharsets.US_ASCII);

    private static final String OWN_FILE = HANDLER.replace('.', '/') + CLASS_SUFFIX;

    /**
     * @return whether a class file may access the field: its bytes hold the
     * internal name of the class and the field's name (modified UTF-8
     * encodes ASCII as itself)
     */
    static boolean names(byte[] bytes) {
        return RelayHoldersOwnNew.contains(bytes, CLASS_NAME) && RelayHoldersOwnNew.contains(bytes, FIELD_NAME);
    }

    /**
     * Reads the class files of a class path entry (a jar or a directory),
     * except the pinned class file itself in its own entry.
     *
     * @return the number of class files read
     */
    private static int checkEntry(Path entry, @Nullable Path origin, List<String> reasons) {
        int read = 0;
        boolean own = entry.equals(origin);
        try {
            if (Files.isDirectory(entry)) {
                try (Stream<Path> files = Files.walk(entry)) {
                    for (Iterator<Path> it = files.filter(p -> p.toString().endsWith(CLASS_SUFFIX))
                            .sorted().iterator(); it.hasNext(); ) {
                        Path file = it.next();
                        String name = entry.relativize(file).toString().replace('\\', '/');
                        if (own && name.equals(OWN_FILE)) {
                            continue;
                        }
                        ++read;
                        if (names(Files.readAllBytes(file))) {
                            reasons.add(entry + "!" + name + " names " + HANDLER + " and " + FIELD);
                        }
                    }
                }
            } else if (Files.isRegularFile(entry)) {
                try (ZipFile zip = new ZipFile(entry.toFile())) {
                    for (Enumeration<? extends ZipEntry> it = zip.entries(); it.hasMoreElements(); ) {
                        ZipEntry e = it.nextElement();
                        if (e.isDirectory() || !e.getName().endsWith(CLASS_SUFFIX)
                                || (own && e.getName().equals(OWN_FILE))) {
                            continue;
                        }
                        ++read;
                        try (InputStream in = zip.getInputStream(e)) {
                            if (names(in.readAllBytes())) {
                                reasons.add(entry + "!" + e.getName() + " names " + HANDLER + " and " + FIELD);
                            }
                        }
                    }
                }
            }
        } catch (IOException e) {
            reasons.add("class path entry " + entry + " cannot be read: " + e.getMessage());
        }
        return read;
    }

    /**
     * Reads the classes of the world that come from no class path entry
     * (the JDK); one whose class file the frontend has released is read by
     * the field accesses of its statements instead.
     *
     * @return the number of classes read
     */
    private static int checkWorld(ClassHierarchy hierarchy, Set<Path> entries, JClass handler,
                                  List<String> reasons) {
        int read = 0;
        for (Iterator<JClass> it = hierarchy.allClasses().iterator(); it.hasNext(); ) {
            JClass c = it.next();
            Path origin = normalize(c.getOrigin());
            if (c.isPhantom() || c == handler || (origin != null && entries.contains(origin))) {
                continue;
            }
            ++read;
            boolean named = c.getClassSource() instanceof AsmClassSource source
                    ? names(source.reader().b)
                    : accessesField(c, handler);
            if (named) {
                reasons.add(c.getName() + " (from " + (origin != null ? origin : "the JDK") + ") names "
                        + HANDLER + " and " + FIELD);
            }
        }
        return read;
    }

    private static boolean accessesField(JClass c, JClass handler) {
        JField field = handler.getDeclaredField(FIELD);
        return field != null && c.getDeclaredMethods().stream()
                .filter(RelayIr::hasBody)
                .flatMap(m -> m.getIR().stmts())
                .anyMatch(s -> s instanceof FieldStmt<?, ?> access && RelayIr.isField(access.getFieldRef(), field));
    }
}
