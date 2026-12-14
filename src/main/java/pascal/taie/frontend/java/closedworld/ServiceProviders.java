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

package pascal.taie.frontend.java.closedworld;

import org.jspecify.annotations.Nullable;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.ClassVisitor;
import org.objectweb.asm.ModuleVisitor;
import org.objectweb.asm.Opcodes;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.Options;
import pascal.taie.frontend.java.project.ClassFile;
import pascal.taie.frontend.java.project.FileContainer;
import pascal.taie.frontend.java.project.Project;
import pascal.taie.util.PathUtils;
import pascal.taie.util.collection.Lists;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.io.InputStream;
import java.io.Serializable;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Enumeration;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;
import java.util.zip.ZipEntry;
import java.util.zip.ZipFile;

/**
 * The service providers that {@code java.util.ServiceLoader} can name in the
 * analysed program (option {@code service-loader-providers}): every provider
 * of a {@code META-INF/services/<service>} file and of a {@code provides ...
 * with} of a {@code module-info.class} in the class path entries, and every
 * {@code provides ... with} of the module descriptors of the analysed JRE.
 * Read when the world is built, from the same class path entries and JRE
 * image the frontend reads; stored in the world under {@link #RESULT_KEY}.
 * <p>
 * Stands down (no provider, with the reason) when a class path entry or a
 * descriptor cannot be read, or the analysed JRE has no module descriptor.
 */
public final class ServiceProviders implements Serializable {

    /**
     * The option (of the pointer analysis) and the key of the world result.
     */
    public static final String OPTION = "service-loader-providers";

    public static final String RESULT_KEY = OPTION;

    private static final String PTA_ID = "pta";

    private static final String SERVICES = "META-INF/services/";

    private static final String MODULE_INFO = "module-info.class";

    /**
     * The class name the frontend gives a {@code module-info.class} file.
     */
    private static final String MODULE_INFO_NAME = "module-info";

    /**
     * Service binary name to its provider binary names.
     */
    private final Map<String, Set<String>> providers;

    private final @Nullable String standDownReason;

    private ServiceProviders(Map<String, Set<String>> providers, @Nullable String standDownReason) {
        this.providers = providers;
        this.standDownReason = standDownReason;
    }

    /**
     * @return whether the option is on in the {@code -a pta} options (a plan
     * file is not read here: the plugin then stands down)
     */
    public static boolean isRequested(Options options) {
        AnalysisOptions pta = options.getAnalyses().get(PTA_ID);
        if (pta == null || !pta.has(OPTION)) {
            return false;
        }
        Object value = pta.get(OPTION);
        return Boolean.TRUE.equals(value) || "true".equals(value);
    }

    /**
     * Reads the providers of the class path entries of {@code options} and of
     * the module descriptors of the JRE containers of {@code project} (the
     * image the frontend reads: the running JDK's jrt or the {@code --jre-dir}
     * image).
     */
    public static ServiceProviders read(Options options, Project project) {
        List<byte[]> descriptors = new ArrayList<>();
        for (FileContainer container : project.jreRootContainers()) {
            for (ClassFile file : container.getFiles()) {
                if (MODULE_INFO_NAME.equals(file.getClassName())) {
                    try {
                        descriptors.add(file.getResource().getContent());
                    } catch (IOException e) {
                        return standDown("a module descriptor of the analysed JRE cannot be read: "
                                + file.getResource().getPath() + ": " + e);
                    } finally {
                        file.getResource().release();
                    }
                }
            }
        }
        List<Path> classPath = Lists.map(
                Lists.concatDistinct(options.getClassPath(), options.getAppClassPath()), Path::of);
        return read(classPath, descriptors);
    }

    /**
     * Reads the providers of the class path entries and the JRE descriptors.
     *
     * @param classPath      the class path entries the frontend reads; an entry
     *                       that is neither a directory nor a jar or zip file,
     *                       or does not exist, is skipped as the frontend skips it
     * @param jreDescriptors the {@code module-info.class} contents of the
     *                       modules of the analysed JRE
     */
    public static ServiceProviders read(List<Path> classPath, List<byte[]> jreDescriptors) {
        Map<String, Set<String>> map = Maps.newMap();
        if (jreDescriptors.isEmpty()) {
            return standDown("the analysed JRE has no module descriptor (module-info.class)");
        }
        for (byte[] descriptor : jreDescriptors) {
            String error = addModuleInfo(descriptor, map);
            if (error != null) {
                return standDown("a module descriptor of the analysed JRE cannot be read: " + error);
            }
        }
        for (Path entry : classPath) {
            try {
                String error = addEntry(entry, map);
                if (error != null) {
                    return standDown(entry + ": " + error);
                }
            } catch (IOException e) {
                return standDown(entry + " cannot be read: " + e);
            }
        }
        map.replaceAll((service, names) -> Set.copyOf(names));
        return new ServiceProviders(Map.copyOf(map), null);
    }

    private static ServiceProviders standDown(String reason) {
        return new ServiceProviders(Map.of(), reason);
    }

    /**
     * @return an error text, or {@code null} when the entry was read or skipped
     */
    private static @Nullable String addEntry(Path entry, Map<String, Set<String>> map)
            throws IOException {
        if (Files.isDirectory(entry)) {
            Path services = entry.resolve(SERVICES);
            if (Files.isDirectory(services)) {
                try (Stream<Path> files = Files.list(services)) {
                    for (Path file : files.filter(Files::isRegularFile).sorted().toList()) {
                        addServicesFile(file.getFileName().toString(),
                                Files.readString(file, StandardCharsets.UTF_8), map);
                    }
                }
            }
            Path moduleInfo = entry.resolve(MODULE_INFO);
            if (Files.isRegularFile(moduleInfo)) {
                return addModuleInfo(Files.readAllBytes(moduleInfo), map);
            }
            return null;
        }
        if (!Files.isRegularFile(entry) || !PathUtils.isZipFile(entry)) {
            return null;
        }
        try (ZipFile zip = new ZipFile(entry.toFile())) {
            Enumeration<? extends ZipEntry> entries = zip.entries();
            while (entries.hasMoreElements()) {
                ZipEntry e = entries.nextElement();
                String name = e.getName();
                if (e.isDirectory()) {
                    continue;
                }
                if (name.startsWith(SERVICES) && name.indexOf('/', SERVICES.length()) < 0) {
                    addServicesFile(name.substring(SERVICES.length()),
                            new String(read(zip, e), StandardCharsets.UTF_8), map);
                } else if (isModuleInfo(name)) {
                    String error = addModuleInfo(read(zip, e), map);
                    if (error != null) {
                        return name + ": " + error;
                    }
                }
            }
        }
        return null;
    }

    /**
     * @return whether a jar entry is a module descriptor: at the root or in a
     * {@code META-INF/versions/<n>/} directory of a multi-release jar
     */
    static boolean isModuleInfo(String name) {
        if (name.equals(MODULE_INFO)) {
            return true;
        }
        String versions = "META-INF/versions/";
        if (!name.startsWith(versions) || !name.endsWith("/" + MODULE_INFO)) {
            return false;
        }
        String version = name.substring(versions.length(), name.length() - MODULE_INFO.length() - 1);
        return !version.isEmpty() && version.chars().allMatch(Character::isDigit);
    }

    private static byte[] read(ZipFile zip, ZipEntry e) throws IOException {
        try (InputStream in = zip.getInputStream(e)) {
            return in.readAllBytes();
        }
    }

    /**
     * Adds the providers of one {@code META-INF/services} file (the
     * {@code java.util.ServiceLoader} format: one name per line, {@code #}
     * starts a comment, blanks around a name are dropped).
     */
    static void addServicesFile(String service, String text, Map<String, Set<String>> map) {
        for (String line : text.split("\r\n|\r|\n")) {
            int comment = line.indexOf('#');
            String name = (comment >= 0 ? line.substring(0, comment) : line).strip();
            if (!name.isEmpty()) {
                map.computeIfAbsent(service, s -> Sets.newSet()).add(name);
            }
        }
    }

    /**
     * Adds the {@code provides ... with} entries of a module descriptor.
     *
     * @return an error text, or {@code null} when the descriptor was read
     */
    static @Nullable String addModuleInfo(byte[] content, Map<String, Set<String>> map) {
        Map<String, Set<String>> found = Maps.newMap();
        try {
            new ClassReader(content).accept(new ClassVisitor(Opcodes.ASM9) {
                @Override
                public ModuleVisitor visitModule(String name, int access, @Nullable String version) {
                    return new ModuleVisitor(Opcodes.ASM9) {
                        @Override
                        public void visitProvide(String service, String... providers) {
                            Set<String> names = found.computeIfAbsent(
                                    service.replace('/', '.'), s -> Sets.newSet());
                            for (String provider : providers) {
                                names.add(provider.replace('/', '.'));
                            }
                        }
                    };
                }
            }, ClassReader.SKIP_CODE);
        } catch (RuntimeException e) {
            // ASM reports a malformed or too new class file by an unchecked exception
            return e.toString();
        }
        found.forEach((service, names) ->
                map.computeIfAbsent(service, s -> Sets.newSet()).addAll(names));
        return null;
    }

    /**
     * @return whether the providers could not be read; then there is none
     */
    public boolean isStandingDown() {
        return standDownReason != null;
    }

    public @Nullable String standDownReason() {
        return standDownReason;
    }

    /**
     * @return the providers of {@code service} (a binary name), sorted
     */
    public List<String> providersOf(String service) {
        Set<String> names = providers.get(service);
        return names == null ? List.of() : names.stream().sorted().toList();
    }

    /**
     * @return every provider of every service, sorted, without duplicates
     */
    public List<String> allProviders() {
        Set<String> all = Sets.newSet();
        providers.values().forEach(all::addAll);
        return all.stream().sorted().toList();
    }

    /**
     * @return the services that have a provider, sorted
     */
    public List<String> services() {
        return providers.keySet().stream().sorted().toList();
    }
}
