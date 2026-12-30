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

import org.apache.logging.log4j.Level;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.core.Appender;
import org.apache.logging.log4j.core.LogEvent;
import org.apache.logging.log4j.core.LoggerContext;
import org.apache.logging.log4j.core.appender.AbstractAppender;
import org.apache.logging.log4j.core.config.Property;
import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.DmhTestPlugin;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.ir.stmt.Invoke;

import javax.tools.ToolProvider;
import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.jar.JarEntry;
import java.util.function.Supplier;
import java.util.jar.JarOutputStream;
import java.util.stream.Collectors;
import java.util.stream.Stream;
import java.util.zip.ZipFile;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code premise-relay-holders-own-new} (owner premise S119-P2,
 * {@link RelayHoldersOwnNew}): lib.jar holds the stand-ins of jopt-simple's
 * relay (sources of {@code reflsound/joptsimple/internal}), app.jar the main
 * class, which calls the relay reflectively with Method {@code leak} (the
 * pollution the relay rule holds back) and then does one step that stops
 * the relay without the premise.
 */
class RelayHoldersOwnNewTest {

    private static final Path STAND_INS = Path.of("src/test/resources/pta/reflsound/joptsimple/internal");

    private static final String LEAK = "<App: void leak()>";

    private static final String CONVERTER_FILE = "joptsimple/internal/MethodInvokingValueConverter";

    private static final String APP = """
            import java.lang.invoke.MethodHandles;
            import java.lang.reflect.Constructor;
            import java.lang.reflect.Method;
            import joptsimple.internal.Reflection;
            import joptsimple.internal.ValueConverter;
            public class App {
                static Constructor<?> unknownConstructor;
                static sun.misc.Unsafe unsafe;
                public static void main(String[] args) throws Throwable {
                    ValueConverter c = Reflection.findConverter(Num.class);
                    c.convert("1");
                    Method relay = Reflection.class.getMethod("invoke", Method.class, Object[].class);
                    relay.invoke(null, new Object[]{App.class.getMethod("leak"), new Object[0]});
                    /*STEP*/
                }
                public static void leak() {
                }
                public static final class Num {
                    public static Num valueOf(String text) {
                        return new Num();
                    }
                }
            }
            """;

    private static final String SUB_MAKER = """
            package joptsimple.internal;
            public final class SubMaker {
                public static Object make(java.lang.reflect.Method m) throws Exception {
                    return new ConverterSub(m);
                }
            }
            """;

    /**
     * A Constructor object that is no member object (DmhTestPlugin) at
     * unreflectConstructor: the shape of netty PlatformDependent0$4 and of
     * the JDK's Constructor.newInstance path.
     */
    private static final String UNKNOWN = "MethodHandles.lookup().unreflectConstructor(unknownConstructor);";

    private static final String REFLECTIVE =
            "c.getClass().getDeclaredConstructors()[0].newInstance(App.class.getMethod(\"leak\"), Num.class);";

    /**
     * The reflectively made holder reaches this of the holder's method.
     */
    private static final String REFLECTIVE_CALLED = "((ValueConverter) c.getClass().getDeclaredConstructors()[0]"
            + ".newInstance(App.class.getMethod(\"leak\"), Num.class)).convert(\"2\");";

    private static final String ALLOCATE = "unsafe.allocateInstance(c.getClass());";

    private static final String HANDLE =
            "MethodHandles.lookup().unreflectConstructor(c.getClass().getDeclaredConstructors()[0]);";

    private static final String SUB = "joptsimple.internal.SubMaker.make(App.class.getMethod(\"leak\"));";

    @TempDir
    Path dir;

    private int compiles;

    @AfterEach
    void reset() {
        RelayHoldersOwnNew.setTestPins(null);
        World.reset();
    }

    private record Fixture(Path app, Path lib) {
    }

    /**
     * Compiles the stand-ins (with {@code SubMaker}) into lib.jar and App
     * with {@code step} (and the extra app sources) into app.jar, and pins
     * the compiled holder.
     *
     * @param converterEdit replaces the first text of the holder's source
     *                      with the second, or {@code null}
     */
    private Fixture compile(String step, Map<String, String> extraApp, String @Nullable [] converterEdit)
            throws IOException {
        Path root = dir.resolve("c" + compiles++);
        Path out = root.resolve("out");
        Files.createDirectories(out);
        List<String> args = new ArrayList<>(List.of("-d", out.toString(), "-nowarn"));
        try (Stream<Path> files = Files.list(STAND_INS)) {
            for (Path f : files.filter(p -> p.toString().endsWith(".java")).sorted().toList()) {
                String text = Files.readString(f);
                if (converterEdit != null && f.getFileName().toString().equals("MethodInvokingValueConverter.java")) {
                    text = text.replace(converterEdit[0], converterEdit[1]);
                }
                args.add(write(root, "joptsimple/internal/" + f.getFileName(), text).toString());
            }
        }
        args.add(write(root, "joptsimple/internal/SubMaker.java", SUB_MAKER).toString());
        args.add(write(root, "App.java", APP.replace("/*STEP*/", step)).toString());
        for (Map.Entry<String, String> e : extraApp.entrySet()) {
            args.add(write(root, e.getKey() + ".java", e.getValue()).toString());
        }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, args.toArray(String[]::new)));
        Path lib = jar(out, root.resolve("lib.jar"), true);
        Path app = jar(out, root.resolve("app.jar"), false);
        // the pin of another version beside it, as guava's holder has two
        RelayHoldersOwnNew.setTestPins(Map.of(JoptRelay.CONVERTER, Set.of("00",
                RelayHoldersOwnNew.sha256(Files.readAllBytes(out.resolve(CONVERTER_FILE + ".class"))))));
        return new Fixture(app, lib);
    }

    private Fixture compile(String step) throws IOException {
        return compile(step, Map.of(), null);
    }

    private static Path write(Path root, String name, String text) throws IOException {
        Path file = root.resolve("src/" + name);
        Files.createDirectories(file.getParent());
        Files.writeString(file, text);
        return file;
    }

    private static Path jar(Path root, Path jar, boolean lib) throws IOException {
        try (JarOutputStream out = new JarOutputStream(Files.newOutputStream(jar));
             Stream<Path> files = Files.walk(root)) {
            for (Path f : files.filter(p -> p.toString().endsWith(".class")).sorted().toList()) {
                String name = root.relativize(f).toString().replace('\\', '/');
                if (name.startsWith("joptsimple/") == lib) {
                    out.putNextEntry(new JarEntry(name));
                    out.write(Files.readAllBytes(f));
                    out.closeEntry();
                }
            }
        }
        return jar;
    }

    /**
     * Solves with the relay rules and the constructor handle stops on.
     *
     * @return the callees of the relay's Method.invoke, by signature
     */
    private static Set<String> relayCallees(Fixture f, String extra) {
        solve(f, extra);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        RelayShape shape = JoptRelay.read(World.get().getClassHierarchy());
        Invoke site = Objects.requireNonNull(shape.site(), shape.mismatch());
        return pta.getCallGraph().edgesOutOf(site)
                .map(e -> e.getCallee().getSignature())
                .collect(Collectors.toSet());
    }

    /**
     * Solves with the relay rules and the constructor handle stops on.
     */
    private static void solve(Fixture f, String extra) {
        Main.main("-cp", f.app() + File.pathSeparator + f.lib(), "-m", "App", "-a",
                PointerAnalysis.ID + "=implicit-entries:false;only-app:true;distinguish-string-constants:all;"
                        + "reflection-inference:string-constant;reflection-members:true;"
                        + "reflection-members-unify:true;reflection-box-arguments:true;"
                        + "reflection-relay-targets:true;reflection-dmh-no-reflective:true;" + extra
                        + "plugins:[" + DmhTestPlugin.class.getName() + "];");
    }

    private static Set<String> off(Fixture f) {
        return relayCallees(f, "");
    }

    private static Set<String> on(Fixture f) {
        return relayCallees(f, RelayHoldersOwnNew.OPTION + ":true;");
    }

    /**
     * The log names the first stop only, and which is first follows the
     * order of the solve: the result names each.
     */
    @Test
    void theResultNamesTheHeldTargetAndEveryStop() throws IOException {
        Fixture f = compile(UNKNOWN + ALLOCATE);
        on(f);
        Set<Decisions.Decision> decisions = World.get().<PointerAnalysisResult>getResult(PointerAnalysis.ID)
                .getResult(Decisions.KEY);
        assertEquals(Set.of(LEAK), answers(decisions, "held-target"));
        assertEquals(Set.of(), answers(decisions, "held-stopped"));
        Set<String> left = answers(decisions, "held-stop-left-out");
        assertTrue(left.stream().anyMatch(why -> why.contains("unreflectConstructor")), left.toString());
        assertTrue(left.stream().anyMatch(why -> why.contains("allocateInstance")), left.toString());
        World.reset();
        off(f);
        decisions = World.get().<PointerAnalysisResult>getResult(PointerAnalysis.ID).getResult(Decisions.KEY);
        assertEquals(1, answers(decisions, "held-stopped").size(), "the first stop gives every target back");
        assertEquals(Set.of(), answers(decisions, "held-target"));
    }

    private static Set<String> answers(Set<Decisions.Decision> decisions, String kind) {
        return decisions.stream().filter(one -> one.kind().equals(kind)).map(Decisions.Decision::answer)
                .collect(Collectors.toSet());
    }

    @Test
    void withoutAStopTheRelayHoldsLeakOnAndOff() throws IOException {
        Fixture f = compile("");
        assertFalse(off(f).contains(LEAK));
        assertFalse(on(f).contains(LEAK));
    }

    /**
     * A non-member Constructor at unreflectConstructor, a reflective
     * construction, Unsafe.allocateInstance and a constructor handle of the
     * holder stop the relay without the option; with it the relay stays
     * active and holds leak back.
     */
    @ParameterizedTest
    @ValueSource(strings = {UNKNOWN, REFLECTIVE, REFLECTIVE_CALLED, ALLOCATE, HANDLE})
    void theRelayStaysActivePastARuledOutStop(String step) throws IOException {
        Fixture f = compile(step);
        assertTrue(off(f).contains(LEAK), step);
        List<String> log = new ArrayList<>();
        Set<String> on = logOf(log, () -> on(f));
        assertFalse(on.contains(LEAK), step);
        assertTrue(log.stream().anyMatch(m -> m.startsWith(RelayHoldersOwnNew.OPTION + ": on for ["
                + JoptRelay.CONVERTER + "]")), log.toString());
        assertTrue(log.stream().anyMatch(m -> m.startsWith("Held targets: " + JoptRelay.RELAY + " not stopped")),
                log.toString());
    }

    /**
     * A plain constructor call that the shape does not read (the subclass's
     * super call) still stops the relay with the option.
     */
    @Test
    void anotherStopStillStopsTheRelay() throws IOException {
        Fixture f = compile(SUB);
        assertTrue(off(f).contains(LEAK));
        assertTrue(on(f).contains(LEAK));
    }

    /**
     * A class outside lib.jar names the holder (binary or internal name, in
     * a string constant): the option stands down with a log line and the
     * relay stops as without it.
     */
    @ParameterizedTest
    @ValueSource(strings = {"joptsimple.internal.MethodInvokingValueConverter", CONVERTER_FILE})
    void aForeignClassNamingTheHolderStandsTheOptionDown(String name) throws IOException {
        Fixture f = compile(UNKNOWN, Map.of("Foreign",
                "public class Foreign { static final String N = \"" + name + "\"; }\n"), null);
        Set<String> off = off(f);
        List<String> log = new ArrayList<>();
        Set<String> on = logOf(log, () -> on(f));
        assertTrue(off.contains(LEAK));
        assertEquals(off, on);
        assertEquals(List.of(RelayHoldersOwnNew.OPTION + " stands down: " + f.app() + "!Foreign.class names "
                        + JoptRelay.CONVERTER),
                log.stream().filter(m -> m.startsWith(RelayHoldersOwnNew.OPTION + " stands down")).toList());
    }

    @Test
    void aPinMismatchStandsTheOptionDown() throws IOException {
        Fixture f = compile(UNKNOWN);
        RelayHoldersOwnNew.setTestPins(Map.of(JoptRelay.CONVERTER, Set.of("00")));
        List<String> log = new ArrayList<>();
        Set<String> on = logOf(log, () -> on(f));
        assertTrue(on.contains(LEAK));
        List<String> down = log.stream().filter(m -> m.startsWith(RelayHoldersOwnNew.OPTION + " stands down"))
                .toList();
        assertEquals(1, down.size(), log.toString());
        assertTrue(down.get(0).contains(JoptRelay.CONVERTER + " in " + f.lib() + " differs from its pin"),
                down.get(0));
    }

    /**
     * Without the test hook the pin comes from the library data of the jar
     * the holder was loaded from: lib.jar's file holds the option on; the
     * same pin filed under the name of a jar the program does not have is
     * never read, and the option stands down for the missing pin.
     */
    @Test
    void thePinComesFromTheLibraryDataOfTheHoldersJar() throws IOException {
        Fixture f = compile(UNKNOWN);
        RelayHoldersOwnNew.setTestPins(null);
        String pin;
        try (ZipFile zip = new ZipFile(f.lib().toFile())) {
            pin = RelayHoldersOwnNew.sha256(zip.getInputStream(zip.getEntry(CONVERTER_FILE + ".class"))
                    .readAllBytes());
        }
        Path data = dir.resolve("data");
        Path file = data.resolve("lib.jar").resolve(RelayHoldersOwnNew.KIND);
        Files.createDirectories(file.getParent());
        Files.writeString(file, "# test\n" + JoptRelay.CONVERTER + " " + pin + "\n");
        String option = LibraryData.OPTION + ":" + data + ";";
        // without its acceptance line the pin does not count (S124-P13)
        List<String> refused = new ArrayList<>();
        assertTrue(logOf(refused, () -> relayCallees(f, RelayHoldersOwnNew.OPTION + ":true;" + option))
                .contains(LEAK));
        assertEquals(List.of(RelayHoldersOwnNew.OPTION + " stands down: " + file
                        + " is not accepted for " + RelayHoldersOwnNew.OPTION + " (no line \"#! accepted "
                        + RelayHoldersOwnNew.OPTION + " <premise>\")"),
                refused.stream().filter(m -> m.startsWith(RelayHoldersOwnNew.OPTION + " stands down")).toList());
        World.reset();
        Files.writeString(file, "# test\n" + LibraryData.ACCEPTED + RelayHoldersOwnNew.OPTION + " S119-P2\n"
                + JoptRelay.CONVERTER + " " + pin + "\n");
        assertFalse(relayCallees(f, RelayHoldersOwnNew.OPTION + ":true;" + option).contains(LEAK));
        World.reset();
        // a jar of the program other than the holder's: its pin does not count
        Path other = data.resolve("app.jar").resolve(RelayHoldersOwnNew.KIND);
        Files.createDirectories(other.getParent());
        Files.move(file, other);
        List<String> log = new ArrayList<>();
        Set<String> on = logOf(log, () -> relayCallees(f, RelayHoldersOwnNew.OPTION + ":true;" + option));
        assertTrue(on.contains(LEAK));
        assertEquals(List.of(RelayHoldersOwnNew.OPTION + " stands down: " + JoptRelay.CONVERTER + " in "
                        + f.lib() + " has no pin (" + RelayHoldersOwnNew.KIND + ")"),
                log.stream().filter(m -> m.startsWith(RelayHoldersOwnNew.OPTION + " stands down")).toList());
    }

    @Test
    void aSerializableHolderStandsTheOptionDown() throws IOException {
        Fixture f = compile(UNKNOWN, Map.of(),
                new String[]{"implements ValueConverter", "implements ValueConverter, java.io.Serializable"});
        List<String> log = new ArrayList<>();
        // the relay itself is off for a Serializable holder (JoptRelay): no site to read
        logOf(log, () -> {
            solve(f, RelayHoldersOwnNew.OPTION + ":true;");
            return null;
        });
        assertEquals(List.of(RelayHoldersOwnNew.OPTION + " stands down: " + JoptRelay.CONVERTER
                        + " is Serializable: deserialization makes one without its constructor"),
                log.stream().filter(m -> m.startsWith(RelayHoldersOwnNew.OPTION + " stands down")).toList());
    }

    @Test
    void theConstructorsOfTheHolderAreLogged() throws IOException {
        Fixture f = compile("");
        List<String> log = new ArrayList<>();
        logOf(log, () -> on(f));
        assertTrue(log.contains(RelayHoldersOwnNew.OPTION + ": " + JoptRelay.CONVERTER + " constructors"
                        + " [package-private void <init>(java.lang.reflect.Method,int),"
                        + " package-private void <init>(java.lang.reflect.Method,java.lang.Class)]"),
                log.toString());
    }

    @Test
    void theOptionNeedsGlobalRelayStops() throws IOException {
        Fixture f = compile("");
        RuntimeException e = assertThrows(RuntimeException.class, () -> relayCallees(f,
                RelayHoldersOwnNew.OPTION + ":true;reflection-relay-local-stops:true;"));
        Throwable t = e;
        while (t.getCause() != null) {
            t = t.getCause();
        }
        assertTrue(String.valueOf(t.getMessage()).contains(RelayHoldersOwnNew.OPTION), String.valueOf(t));
    }

    /**
     * @return what {@code action} returns; the messages logged meanwhile go
     * to {@code messages}
     */
    private static <T> T logOf(List<String> messages, Supplier<T> action) {
        Appender appender = new AbstractAppender("RelayHoldersOwnNewLog", null, null, true,
                Property.EMPTY_ARRAY) {
            @Override
            public void append(LogEvent event) {
                messages.add(event.getMessage().getFormattedMessage());
            }
        };
        appender.start();
        LoggerContext context = (LoggerContext) LogManager.getContext(false);
        context.getConfiguration().getRootLogger().addAppender(appender, Level.INFO, null);
        context.updateLoggers();
        try {
            return action.get();
        } finally {
            context.getConfiguration().getRootLogger().removeAppender("RelayHoldersOwnNewLog");
            context.updateLoggers();
            appender.stop();
        }
    }
}
