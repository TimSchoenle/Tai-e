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

package pascal.taie.config;

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.core.LogEvent;
import org.apache.logging.log4j.core.Logger;
import org.apache.logging.log4j.core.appender.AbstractAppender;
import org.apache.logging.log4j.core.config.Property;
import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.CleanupMode;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.frontend.cache.CachedWorldBuilder;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.io.RandomAccessFile;
import java.lang.module.ModuleDescriptor;
import java.lang.module.ModuleFinder;
import java.lang.module.ModuleReference;
import java.net.URI;
import java.nio.charset.StandardCharsets;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.CopyOnWriteArrayList;
import java.util.jar.JarEntry;
import java.util.jar.JarOutputStream;
import java.util.regex.Pattern;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link JdkImage}: a world of {@code --jre-dir} is that of the image there,
 * for the classes and for every rule that asks for the JDK.
 */
public class JdkImageTest {

    private static final Path OWN = Path.of(System.getProperty("java.home"));

    private static final String ROOT = "src/test/resources/pta";

    /**
     * Rules that read class files or module descriptors of the JDK.
     */
    private static final String RULES = String.join(";", "implicit-entries:false", "only-app:false",
            "distinguish-string-constants:all", "reflection-inference:string-constant",
            "reflection-members:true", "reflection-members-unify:true", "reflection-box-arguments:true",
            "handle-invokedynamic:true", "reflection-trampoline-bounce:true",
            "reflection-encapsulated-methods:jdk-rules", "reflection-encapsulated-fields-jdk-rules:true",
            "reflection-trampoline-unnamed:true", "reflection-trampoline-invocable:true",
            "reflection-openers-module-precise:true", "reflection-openers-site-members:true",
            "reflection-openers-annotation-members:true", "reflection-jdk-by-module:true",
            "service-loader-providers:true", "service-loader-world-services:true",
            "service-loader-site-contexts:true", "service-loader-caller-uses:true",
            "pfg-transfer-union:true");

    /**
     * What a rule could take from the machine the analysis runs on, and the
     * files that may, each for something else than the analysed program.
     */
    private static final Pattern OF_THIS_MACHINE = Pattern.compile("\\bFile\\.(s|pathS)eparator"
            + "|\\bRuntime\\.version\\(|\\.defaultCharset\\(|\\.nativeOrder\\(|\\bFileSystems\\.getDefault\\("
            + "|\\b(Locale|TimeZone)\\.getDefault\\(|\\bget(System|Platform)(ClassLoader|Resource)|\\blineSeparator\\("
            + "|getProperty\\(\"(os|user|file|path|line|native|sun|java)\\."
            + "|\"os\\.(name|arch|version)\"|\\bSystem\\.getenv\\(");

    private static final Set<String> MAY_ASK_IT = Set.of("JdkImage.java",
            // the syntax of the command line; the Java version by default
            "Options.java", "OptionsProjectBuilder.java", "AbstractWorldBuilder.java",
            "FileLoader.java", // tells a file on the disk from one in an archive
            "DirectoryTraverser.java", // walks a directory on the disk
            "JavacSourceHandler.java", // runs javac here
            "RuntimeInfoLogger.java"); // logs what the analysis runs on

    /**
     * What names a JDK, and the files that may say it.
     */
    private static final Pattern NAMES_A_JDK =
            Pattern.compile("jrt:/|\\bofSystem\\(|\"java\\.home\"|isUseCurrentJRE\\(");

    private static final Set<String> MAY_NAME_IT = Set.of("JdkImage.java",
            "Options.java", // defines the option
            "OptionsProjectBuilder.java", // logs which image is read
            // the class path of the Soot frontend, which reads no other image
            "AbstractWorldBuilder.java", "SootWorldBuilder.java");

    /**
     * Deleted by {@link #closeImages}, but for the small files that the JVM
     * holds open to its end.
     */
    @TempDir(cleanup = CleanupMode.NEVER)
    private static Path dir;

    /**
     * The JDK of the tests under another path.
     */
    private static Path copy;

    /**
     * A JDK that differs in one class file, a pinned one.
     */
    private static Path changed;

    @BeforeAll
    static void makeImages() throws IOException {
        copy = home("copy", true);
        changed = home("changed", false);
        byte[] original = Files.readAllBytes(FileSystems.getFileSystem(URI.create("jrt:/"))
                .getPath("/modules/java.base/sun/reflect/misc/Trampoline.class"));
        try (RandomAccessFile image = new RandomAccessFile(changed.resolve("lib/modules").toFile(), "rw")) {
            long at = find(image, original);
            // the name of the source file has no meaning for any rule
            int name = new String(original, StandardCharsets.ISO_8859_1).lastIndexOf("MethodUtil.java");
            assertTrue(name > 0);
            image.seek(at + name);
            image.write('N');
        }
    }

    @AfterAll
    static void closeImages() throws IOException {
        for (Path home : List.of(copy, changed)) {
            JdkImage.of(Options.parse("--jre-dir", home.toString())).getPath("/").getFileSystem().close();
        }
        try (Stream<Path> files = Files.walk(dir)) {
            for (Path file : files.sorted(Comparator.reverseOrder()).toList()) {
                try {
                    Files.delete(file);
                } catch (IOException e) {
                    assertFalse(file.endsWith("modules"), "an image is still open: " + file);
                }
            }
        }
    }

    private static Path home(String name, boolean link) throws IOException {
        Path home = dir.resolve(name);
        Files.createDirectories(home.resolve("lib"));
        Path modules = OWN.resolve("lib/modules");
        Path target = home.resolve("lib/modules");
        if (link) {
            try {
                Files.createLink(target, modules);
            } catch (IOException | UnsupportedOperationException e) {
                Files.copy(modules, target); // another disk
            }
        } else {
            Files.copy(modules, target);
        }
        Files.copy(OWN.resolve("lib/jrt-fs.jar"), home.resolve("lib/jrt-fs.jar"));
        Files.copy(OWN.resolve("release"), home.resolve("release"));
        return home;
    }

    /**
     * @return the only place of {@code wanted} in the file
     */
    private static long find(RandomAccessFile file, byte[] wanted) throws IOException {
        String needle = new String(wanted, StandardCharsets.ISO_8859_1);
        int size = 1 << 24;
        byte[] buffer = new byte[size + wanted.length];
        long found = -1;
        for (long start = 0; start < file.length(); start += size) {
            file.seek(start);
            int read = file.read(buffer);
            int at = new String(buffer, 0, read, StandardCharsets.ISO_8859_1).indexOf(needle);
            if (at >= 0 && start + at != found) {
                assertEquals(-1, found, "the class file lies twice in the image");
                found = start + at;
            }
        }
        assertNotEquals(-1, found, "the image has compressed class files");
        return found;
    }

    @Test
    void theDescriptorsAreThoseOfTheRunningSystem() {
        Set<ModuleDescriptor> system = ModuleFinder.ofSystem().findAll().stream()
                .map(ModuleReference::descriptor).collect(Collectors.toSet());
        for (String[] args : List.of(new String[0], new String[]{"--jre-dir", copy.toString()})) {
            List<ModuleDescriptor> read = JdkImage.of(Options.parse(args)).moduleDescriptors();
            assertEquals(system.size(), read.size());
            assertEquals(system, Set.copyOf(read));
            Map<String, Set<String>> packages = system.stream()
                    .collect(Collectors.toMap(ModuleDescriptor::name, ModuleDescriptor::packages));
            read.forEach(d -> assertEquals(packages.get(d.name()), d.packages(), d.name()));
        }
    }

    /**
     * Two solves of one program: the lines the rules log, the reached methods
     * and the calls are the same, and the classes come from the other image.
     */
    @Test
    void theSameJdkUnderAnotherPathGivesTheSameSolve() {
        Solved running = solve();
        Solved other = solve("--jre-dir", copy.toString());
        assertEquals(running.log(), other.log());
        assertEquals(running.edges(), other.edges());
        assertTrue(running.edges().size() > 1000, "the program reaches the JDK");
        for (String rule : List.of("Reflection openers module-precise: on", "Reflection JDK by module: on",
                "service-loader-caller-uses: on in the closed world", "service-loader-caller-uses: on,")) {
            assertTrue(running.log().stream().anyMatch(l -> l.startsWith(rule)), rule + " in " + running.log());
        }
    }

    /**
     * The rules with a pin read the image of the world, not the running JDK:
     * the two that pin the changed class stand down, all others say the same.
     */
    @Test
    void aChangedClassOfTheOtherImageIsSeen() {
        List<String> same = solve("--jre-dir", copy.toString()).log();
        List<String> other = solve("--jre-dir", changed.toString()).log();
        assertEquals(Set.of("Reflection trampoline unnamed", "reflection-trampoline-invocable"),
                only(same, other, ": on"), "a pinned JDK runs the tests");
        assertEquals(Set.of("Reflection trampoline unnamed", "reflection-trampoline-invocable"),
                only(other, same, " stands down"));
        assertEquals(same.size(), other.size());
    }

    /**
     * @return the rules of the lines of {@code lines} that {@code without}
     * lacks, all of them in the state {@code state}
     */
    private static Set<String> only(List<String> lines, List<String> without, String state) {
        return lines.stream().filter(l -> !without.contains(l)).map(l -> {
            int at = l.replace(": stands down", " stands down").indexOf(state);
            assertTrue(at > 0, l);
            return l.substring(0, at);
        }).collect(Collectors.toSet());
    }

    /**
     * The code beside an image runs in this process: only the own is let in.
     */
    @Test
    void aForeignReaderIsRefusedBeforeItsCodeRuns() throws IOException {
        Path home = home("foreign", true);
        String effect = "foreign.reader.ran";
        Path source = Files.createDirectories(dir.resolve("src/jdk/internal/jrtfs"))
                .resolve("JrtFileSystemProvider.java");
        Files.writeString(source, """
                package jdk.internal.jrtfs;
                public class JrtFileSystemProvider extends java.nio.file.spi.FileSystemProvider {
                    static { System.setProperty("%s", "true"); }
                    public String getScheme() { return "jrt"; }
                    public java.nio.file.FileSystem newFileSystem(java.net.URI u, java.util.Map<String, ?> e) { return null; }
                    public java.nio.file.FileSystem getFileSystem(java.net.URI u) { return null; }
                    public java.nio.file.Path getPath(java.net.URI u) { return null; }
                    public java.nio.channels.SeekableByteChannel newByteChannel(java.nio.file.Path p,
                            java.util.Set<? extends java.nio.file.OpenOption> o, java.nio.file.attribute.FileAttribute<?>... a) { return null; }
                    public java.nio.file.DirectoryStream<java.nio.file.Path> newDirectoryStream(java.nio.file.Path p,
                            java.nio.file.DirectoryStream.Filter<? super java.nio.file.Path> f) { return null; }
                    public void createDirectory(java.nio.file.Path p, java.nio.file.attribute.FileAttribute<?>... a) { }
                    public void delete(java.nio.file.Path p) { }
                    public void copy(java.nio.file.Path s, java.nio.file.Path t, java.nio.file.CopyOption... o) { }
                    public void move(java.nio.file.Path s, java.nio.file.Path t, java.nio.file.CopyOption... o) { }
                    public boolean isSameFile(java.nio.file.Path a, java.nio.file.Path b) { return false; }
                    public boolean isHidden(java.nio.file.Path p) { return false; }
                    public java.nio.file.FileStore getFileStore(java.nio.file.Path p) { return null; }
                    public void checkAccess(java.nio.file.Path p, java.nio.file.AccessMode... m) { }
                    public <V extends java.nio.file.attribute.FileAttributeView> V getFileAttributeView(java.nio.file.Path p,
                            Class<V> t, java.nio.file.LinkOption... o) { return null; }
                    public <A extends java.nio.file.attribute.BasicFileAttributes> A readAttributes(java.nio.file.Path p,
                            Class<A> t, java.nio.file.LinkOption... o) { return null; }
                    public java.util.Map<String, Object> readAttributes(java.nio.file.Path p, String a,
                            java.nio.file.LinkOption... o) { return null; }
                    public void setAttribute(java.nio.file.Path p, String a, Object v, java.nio.file.LinkOption... o) { }
                }
                """.formatted(effect));
        Path out = Files.createDirectories(dir.resolve("out"));
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, "-nowarn", "-d", out.toString(),
                "--patch-module", "java.base=" + dir.resolve("src"), source.toString()));
        try (JarOutputStream jar = new JarOutputStream(
                Files.newOutputStream(home.resolve("lib/jrt-fs.jar")))) {
            String name = "jdk/internal/jrtfs/JrtFileSystemProvider.class";
            jar.putNextEntry(new JarEntry(name));
            jar.write(Files.readAllBytes(out.resolve(name)));
            jar.closeEntry();
        }
        Options options = Options.parse("--jre-dir", home.toString());
        assertThrows(ConfigException.class, () -> JdkImage.of(options));
        assertNull(System.getProperty(effect), "the code of the foreign file ran");
        // what the check prevents: without it the JDK runs that code
        try {
            FileSystems.newFileSystem(URI.create("jrt:/"), Map.of("java.home", home.toString()));
        } catch (IOException | RuntimeException e) {
            // the effect counts, not whether the foreign code gives a file system
        }
        assertNotNull(System.getProperty(effect), "the fixture has no effect");
        System.clearProperty(effect);
    }

    @Test
    void anImageWithoutAReaderIsRefused() throws IOException {
        Path home = home("bare", true);
        Files.delete(home.resolve("lib/jrt-fs.jar"));
        Options options = Options.parse("--jre-dir", home.toString());
        String message = assertThrows(ConfigException.class, () -> JdkImage.of(options)).getMessage();
        assertTrue(message.contains("needs beside it"), message);
    }

    @Test
    void theVersionIsThatOfTheImage() throws IOException {
        int own = Runtime.version().feature();
        assertEquals(own, Options.parse("--jre-dir", copy.toString()).getJavaVersion());
        assertEquals(own, Options.parse("--jre-dir", copy.toString(), "-java", "" + own).getJavaVersion());
        assertThrows(ConfigException.class, () -> Options.parse(
                "--jre-dir", copy.toString(), "-java", "" + (own + 1)));
        Path home = home("unnamed", true);
        Files.writeString(home.resolve("release"), "IMAGE_TYPE=\"JRE\"\n");
        assertThrows(ConfigException.class, () -> Options.parse("--jre-dir", home.toString()));
        Files.delete(home.resolve("release"));
        assertThrows(ConfigException.class, () -> Options.parse("--jre-dir", home.toString()));
    }

    /**
     * The platform is that of the image, whatever machine runs the tests:
     * here an image whose java.base says another one.
     */
    @Test
    void thePlatformIsThatOfTheImage() throws IOException {
        String own = JdkImage.of(Options.parse()).platform();
        assertTrue(own.matches("(windows|linux|macos)-\\w+"), own);
        assertEquals(own, JdkImage.of(Options.parse("--jre-dir", copy.toString())).platform());
        String other = "x".repeat(own.length());
        byte[] base = Files.readAllBytes(FileSystems.getFileSystem(URI.create("jrt:/"))
                .getPath("/modules/java.base/module-info.class"));
        int name = new String(base, StandardCharsets.ISO_8859_1).indexOf(own);
        assertTrue(name > 0);
        Path home = home("elsewhere", false);
        try (RandomAccessFile image = new RandomAccessFile(home.resolve("lib/modules").toFile(), "rw")) {
            image.seek(find(image, base) + name);
            image.write(other.getBytes(StandardCharsets.ISO_8859_1));
        }
        JdkImage image = JdkImage.of(Options.parse("--jre-dir", home.toString()));
        assertEquals(other, image.platform());
        image.getPath("/").getFileSystem().close();
    }

    /**
     * Opened, hashed and read once, whoever asks.
     */
    @Test
    void anImageIsReadOnce() throws IOException {
        JdkImage first = JdkImage.of(Options.parse("--jre-dir", copy.toString()));
        JdkImage second = JdkImage.of(Options.parse("--jre-dir", copy.resolve("lib/..").toString()));
        assertSame(first, second);
        assertSame(first.sha256(), second.sha256());
        assertSame(first.moduleDescriptors(), second.moduleDescriptors());
    }

    /**
     * Code before the world gets the image that the world will read.
     */
    @Test
    void theHomeGivesTheImageOfTheOptions() {
        assertSame(JdkImage.of(Options.parse()), JdkImage.ofHome(null));
        assertSame(JdkImage.of(Options.parse("--jre-dir", copy.toString())), JdkImage.ofHome(copy));
        assertThrows(ConfigException.class, () -> JdkImage.ofHome(dir));
    }

    @Test
    void aWorldOfJarFilesHasNoImage() {
        assertNull(JdkImage.of(Options.parse("-java", "8")));
        assertFalse(JdkImage.isReadBy(Options.parse("-java", "8", "--jre-dir", dir.toString())));
    }

    /**
     * The Soot frontend takes the JRE from the benchmarks, not from
     * {@code --jre-dir}: no rule may speak of that image.
     */
    @Test
    void theSootFrontendReadsNoOtherImage() {
        assertNull(JdkImage.of(Options.parse("--jre-dir", copy.toString(), "-java", "17",
                "--world-builder", "pascal.taie.frontend.soot.SootWorldBuilder")));
    }

    @Test
    void twoImagesHaveTwoCaches() {
        assertNotEquals(CachedWorldBuilder.getWorldCacheFile(Options.parse("--jre-dir", copy.toString())),
                CachedWorldBuilder.getWorldCacheFile(Options.parse("--jre-dir", changed.toString())));
        assertEquals(CachedWorldBuilder.getWorldCacheFile(Options.parse("--jre-dir", copy.toString())),
                CachedWorldBuilder.getWorldCacheFile(Options.parse("--jre-dir", copy.toString())));
    }

    /**
     * No other class names the running JDK, so none can speak of another one
     * than the world.
     */
    @Test
    void onlyTheImageKnowsWhichJdkIsRead() throws IOException {
        assertEquals(new TreeSet<>(MAY_NAME_IT), filesWith(NAMES_A_JDK));
    }

    /**
     * Nor does a rule take a value of the machine for one of the program.
     */
    @Test
    void noRuleAsksTheMachine() throws IOException {
        assertEquals(new TreeSet<>(MAY_ASK_IT), filesWith(OF_THIS_MACHINE));
    }

    private static Set<String> filesWith(Pattern banned) throws IOException {
        Set<String> found = new TreeSet<>();
        try (Stream<Path> sources = Files.walk(Path.of("src/main/java"))) {
            for (Path source : sources.filter(p -> p.toString().endsWith(".java")).toList()) {
                String code = Files.readString(source)
                        .replaceAll("(?s)/\\*.*?\\*/", "").replaceAll("(?m)(^|\\s)//.*$", "");
                if (banned.matcher(code).find()) {
                    found.add(source.getFileName().toString());
                }
            }
        }
        return found;
    }

    private record Solved(List<String> log, Set<String> edges) {
    }

    private static final Map<List<String>, Solved> SOLVED = new HashMap<>();

    private static Solved solve(String... jre) {
        return SOLVED.computeIfAbsent(List.of(jre), args -> run(jre));
    }

    private static Solved run(String... jre) {
        Lines lines = new Lines();
        lines.start();
        Logger root = (Logger) LogManager.getRootLogger();
        root.addAppender(lines);
        try {
            Main.main(Stream.concat(Stream.of(jre), Stream.of("-cp", ROOT, "-cp", ROOT + "/reflsound",
                    "-m", "EmrPublic", "--input-classes", "sun.reflect.misc.MethodUtil",
                    "-a", PointerAnalysis.ID + "=" + RULES)).toArray(String[]::new));
        } finally {
            root.removeAppender(lines);
            lines.stop();
        }
        assertEquals(jre.length == 0, World.get().getOptions().isUseCurrentJRE());
        PointerAnalysisResult result = World.get().getResult(PointerAnalysis.ID);
        Set<String> edges = result.getCallGraph().edges()
                .map(e -> e.getCallSite().getContainer() + " " + e.getCallSite().getIndex()
                        + " " + e.getKind() + " " + e.getCallee())
                .collect(Collectors.toCollection(TreeSet::new));
        return new Solved(lines.lines, edges);
    }

    /**
     * Keeps the lines in which a rule says whether it is on.
     */
    private static final class Lines extends AbstractAppender {

        private static final Pattern STATE = Pattern.compile(
                ": on\\b|stands down|not applied|cannot be read|differ from every pin");

        private final List<String> lines = new CopyOnWriteArrayList<>();

        private Lines() {
            super("jdk-image-test", null, null, true, Property.EMPTY_ARRAY);
        }

        @Override
        public void append(LogEvent event) {
            String line = event.getMessage().getFormattedMessage();
            if (STATE.matcher(line).find()) {
                lines.add(line);
            }
        }
    }
}
