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

import org.jspecify.annotations.Nullable;
import org.objectweb.asm.Attribute;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.ClassVisitor;
import org.objectweb.asm.Label;
import org.objectweb.asm.Opcodes;
import pascal.taie.World;
import pascal.taie.frontend.soot.SootWorldBuilder;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.io.InputStream;
import java.io.UncheckedIOException;
import java.lang.module.ModuleDescriptor;
import java.net.URI;
import java.nio.file.FileSystem;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.ArrayList;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;
import java.util.Properties;
import java.util.Set;
import java.util.stream.Stream;

/**
 * The image ({@code lib/modules}) of a JDK 9 or later that the world reads
 * its JRE classes from: that of the JVM the analysis runs on, or the one of
 * option {@code --jre-dir}. Whatever a rule wants to know of the JDK (the
 * bytes of a class file, the module descriptors, the digest of the image) it
 * asks here, so that it speaks of the JDK that is analysed. The platform is
 * that of the image as well, never that of the machine the analysis runs on.
 * An image is opened once, and its digest and descriptors are read once.
 * <p>
 * The JVM reads another image with the code in the {@code lib/jrt-fs.jar}
 * beside it. That code runs in the process of the analysis, so the file must
 * be that of the running JDK, byte by byte; an image with any other file is
 * refused before it is opened.
 */
public final class JdkImage {

    private static final URI JRT = URI.create("jrt:/");

    private static final Map<Path, JdkImage> OPENED = Maps.newMap();

    private static @Nullable JdkImage running;

    private final FileSystem files;

    private final Path image;

    @Nullable
    private String sha256;

    @Nullable
    private List<ModuleDescriptor> descriptors;

    private JdkImage(FileSystem files, Path image) {
        this.files = files;
        this.image = image;
    }

    /**
     * @return the image that the world of {@code options} reads its JRE
     * classes from, or {@code null} if it reads jar files, as the Soot
     * frontend does whatever {@code --jre-dir} says
     * @throws ConfigException if the image of {@code --jre-dir} cannot be
     *                         opened
     */
    public static @Nullable JdkImage of(Options options) {
        if (options.isUseCurrentJRE()) {
            return ofRunningJvm();
        }
        String dir = options.getJreDir();
        return dir != null && options.getWorldBuilderClass() != SootWorldBuilder.class && isImage(dir)
                ? at(Path.of(dir)) : null;
    }

    /**
     * @return whether the world of {@code options} reads its JRE classes
     * from an image
     */
    public static boolean isReadBy(Options options) {
        return of(options) != null;
    }

    /**
     * @return the image of the current world; without a world, that of the
     * running JVM
     * @throws IllegalStateException if the world reads no image
     */
    public static JdkImage ofWorld() {
        if (World.get() == null || World.get().getOptions() == null) {
            return ofRunningJvm();
        }
        JdkImage image = of(World.get().getOptions());
        if (image == null) {
            throw new IllegalStateException("the world reads no JDK image");
        }
        return image;
    }

    /**
     * For code that runs before there is a world.
     *
     * @param home the directory of a JDK image as {@code --jre-dir} takes it,
     *             or {@code null} for the running JVM
     * @throws ConfigException if there is no image or it cannot be opened
     */
    public static JdkImage ofHome(@Nullable Path home) {
        if (home == null) {
            return ofRunningJvm();
        }
        if (!isImage(home.toString())) {
            throw new ConfigException("No JDK image (lib/modules) in " + home);
        }
        return at(home);
    }

    static boolean isImage(String dir) {
        return Files.isRegularFile(Path.of(dir, "lib", "modules"));
    }

    private static synchronized JdkImage ofRunningJvm() {
        if (running == null) {
            running = new JdkImage(FileSystems.getFileSystem(JRT), runningHome().resolve("lib/modules"));
        }
        return running;
    }

    private static Path runningHome() {
        return Path.of(System.getProperty("java.home"));
    }

    private static synchronized JdkImage at(Path dir) {
        Path home = dir.toAbsolutePath().normalize();
        JdkImage known = OPENED.get(home);
        if (known == null) {
            try {
                checkReader(home);
                known = new JdkImage(FileSystems.newFileSystem(JRT, Map.of("java.home", home.toString())),
                        home.resolve("lib/modules"));
            } catch (IOException e) {
                throw new ConfigException("Cannot open the JDK image of --jre-dir " + dir, e);
            }
            OPENED.put(home, known);
        }
        return known;
    }

    /**
     * @throws ConfigException if the {@code jrt-fs.jar} of {@code home} is
     *                         not that of the running JDK
     */
    private static void checkReader(Path home) throws IOException {
        Path reader = home.resolve("lib/jrt-fs.jar");
        Path own = runningHome().resolve("lib/jrt-fs.jar");
        if (!Files.isRegularFile(reader) || Files.mismatch(own, reader) != -1) {
            throw new ConfigException("The JDK image of --jre-dir " + home + " needs beside it, as "
                    + reader + ", a copy of " + own + ": its code runs in the analysis");
        }
    }

    /**
     * @return the Java version that the file {@code release} of the JDK in
     * {@code dir} names
     * @throws ConfigException if it names none
     */
    static int versionOf(String dir) {
        Path release = Path.of(dir, "release");
        Properties properties = new Properties();
        try (InputStream in = Files.newInputStream(release)) {
            properties.load(in);
        } catch (IOException e) {
            throw new ConfigException("Cannot read the version of the JDK image from " + release, e);
        }
        String version = properties.getProperty("JAVA_VERSION", "").replace("\"", "");
        try {
            return Runtime.Version.parse(version).feature();
        } catch (IllegalArgumentException e) {
            throw new ConfigException("No JAVA_VERSION of a JDK 9 or later in " + release, e);
        }
    }

    /**
     * @return the platform the image is made for, as the descriptor of its
     * module {@code java.base} names it, such as {@code linux-aarch64}
     * @throws ConfigException if it names none
     */
    public String platform() {
        PlatformReader platform = new PlatformReader();
        try {
            new ClassReader(Files.readAllBytes(getPath("/modules/java.base/module-info.class")))
                    .accept(new ClassVisitor(Opcodes.ASM9) {
                        @Override
                        public void visitAttribute(Attribute attribute) {
                            if (attribute instanceof PlatformReader read) {
                                platform.name = read.name;
                            }
                        }
                    }, new Attribute[]{platform}, 0);
        } catch (IOException e) {
            throw new UncheckedIOException("cannot read java.base of " + image, e);
        }
        if (platform.name == null) {
            throw new ConfigException("The JDK image " + image + " names no platform");
        }
        return platform.name;
    }

    /**
     * The attribute {@code ModuleTarget} of the JDK's own descriptors: the
     * index of a constant, the platform.
     */
    private static final class PlatformReader extends Attribute {

        @Nullable
        private String name;

        private PlatformReader() {
            super("ModuleTarget");
        }

        @Override
        protected Attribute read(ClassReader reader, int offset, int length, char[] buffer,
                                 int codeOffset, Label[] labels) {
            PlatformReader read = new PlatformReader();
            read.name = reader.readUTF8(offset, buffer);
            return read;
        }
    }

    /**
     * @param path a path in the image, {@code /modules/<module>/...} or
     *             {@code /packages/<package>/<module>}
     */
    public Path getPath(String path) {
        return files.getPath(path);
    }

    /**
     * @return the file of the image
     */
    public Path file() {
        return image;
    }

    /**
     * @return the SHA-256 of the file of the image, in hex digits
     */
    public synchronized String sha256() throws IOException {
        if (sha256 != null) {
            return sha256;
        }
        MessageDigest digest;
        try {
            digest = MessageDigest.getInstance("SHA-256");
        } catch (NoSuchAlgorithmException e) {
            // every JDK has SHA-256 (MessageDigest specification)
            throw new IllegalStateException(e);
        }
        try (InputStream in = Files.newInputStream(image)) {
            byte[] buffer = new byte[1 << 16];
            for (int n = in.read(buffer); n > 0; n = in.read(buffer)) {
                digest.update(buffer, 0, n);
            }
        }
        sha256 = HexFormat.of().formatHex(digest.digest());
        return sha256;
    }

    /**
     * @return the descriptors of all modules of the image
     */
    public synchronized List<ModuleDescriptor> moduleDescriptors() {
        if (descriptors != null) {
            return descriptors;
        }
        List<ModuleDescriptor> read = new ArrayList<>();
        try (Stream<Path> modules = Files.list(getPath("/modules"))) {
            for (Path module : modules.sorted().toList()) {
                try (InputStream in = Files.newInputStream(module.resolve("module-info.class"))) {
                    read.add(ModuleDescriptor.read(in, () -> packagesOf(module)));
                }
            }
        } catch (IOException e) {
            throw new UncheckedIOException("cannot read the modules of " + image, e);
        }
        descriptors = List.copyOf(read);
        return descriptors;
    }

    /**
     * For a descriptor that does not name its packages.
     */
    private static Set<String> packagesOf(Path module) {
        Set<String> packages = Sets.newSet();
        try (Stream<Path> found = Files.walk(module)) {
            found.filter(f -> f.toString().endsWith(".class"))
                    .map(f -> module.relativize(f).getParent())
                    .filter(p -> p != null)
                    .forEach(p -> packages.add(p.toString().replace('/', '.')));
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
        return packages;
    }

    @Override
    public String toString() {
        return image.toString();
    }
}
