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
import pascal.taie.config.Options;
import pascal.taie.util.PathUtils;
import pascal.taie.util.collection.Lists;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.io.ByteArrayInputStream;
import java.io.DataInputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.Serializable;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.zip.ZipEntry;
import java.util.zip.ZipFile;

/**
 * The classes that a library loads by the names in a resource file of its own
 * format (option {@code resource-class-lists}), as
 * {@link ServiceProviders} are those of {@code java.util.ServiceLoader}. The
 * names of every file of the class path entries are read when the world is
 * built and stored in it under {@link #RESULT_KEY}. The named classes join
 * the world with the class that loads them: no class file refers to them.
 * <p>
 * A {@link Format} says where the file lies, how its names are read and which
 * method loads them. A file that cannot be read makes its format stand down.
 */
public final class ResourceClassLists implements Serializable {

    /**
     * The option (of the pointer analysis) and the key of the world result.
     */
    public static final String OPTION = "resource-class-lists";

    public static final String RESULT_KEY = OPTION;

    /**
     * The formats known.
     */
    public enum Format {

        /**
         * The index of the plug-ins of Log4j 2 that its annotation processor
         * writes ({@code PluginCache#writeCache}): the number of categories,
         * and for each its name, the number of its plug-ins, and for each of
         * these its key, class name, name and two flags.
         * {@code PluginCache#loadCacheFiles} reads the file of every class
         * path entry, and {@code PluginRegistry#decodeCacheFiles} loads each
         * class with {@code ClassLoader#loadClass(String)}.
         */
        LOG4J_PLUGINS("META-INF/org/apache/logging/log4j/core/config/plugins/Log4j2Plugins.dat",
                "org.apache.logging.log4j.core.config.plugins.util.PluginRegistry",
                "java.util.Map decodeCacheFiles(java.lang.ClassLoader)") {
            @Override
            Set<String> namesIn(byte[] content) throws IOException {
                Set<String> names = Sets.newLinkedSet();
                try (DataInputStream in = new DataInputStream(new ByteArrayInputStream(content))) {
                    int categories = in.readInt();
                    for (int i = 0; i < categories; i++) {
                        in.readUTF(); // the category
                        int plugins = in.readInt();
                        for (int j = 0; j < plugins; j++) {
                            in.readUTF(); // the key
                            names.add(in.readUTF());
                            in.readUTF(); // the name
                            in.readBoolean();
                            in.readBoolean();
                        }
                    }
                    if (in.read() >= 0) {
                        throw new IOException("bytes after the last entry");
                    }
                }
                return names;
            }
        };

        private final String resource;

        private final String loader;

        private final String loadingMethod;

        Format(String resource, String loader, String loadingMethod) {
            this.resource = resource;
            this.loader = loader;
            this.loadingMethod = loadingMethod;
        }

        /**
         * @return the path of the file in a class path entry
         */
        public String resource() {
            return resource;
        }

        /**
         * @return the binary name of the class that loads the named classes
         */
        public String loader() {
            return loader;
        }

        /**
         * @return the signature of the method that loads them, with one call
         * of {@code ClassLoader#loadClass(String)}
         */
        public String loadingMethod() {
            return "<" + loader + ": " + loadingMethod + ">";
        }

        /**
         * @return the binary names of the classes in a file of this format
         * @throws IOException when the content is not of this format
         */
        abstract Set<String> namesIn(byte[] content) throws IOException;
    }

    /**
     * The names of each format with a file, in the order of the class path
     * and of the files.
     */
    private final Map<Format, Set<String>> names;

    /**
     * Why a format has no names although it has a file.
     */
    private final Map<Format, String> standDownReasons;

    private ResourceClassLists(Map<Format, Set<String>> names, Map<Format, String> standDownReasons) {
        this.names = names;
        this.standDownReasons = standDownReasons;
    }

    /**
     * @return whether the option is on in the {@code -a pta} options
     */
    public static boolean isRequested(Options options) {
        return ServiceProviders.isOn(options, OPTION);
    }

    /**
     * Reads the files of the class path entries of {@code options}.
     */
    public static ResourceClassLists read(Options options) {
        return read(Lists.map(
                Lists.concatDistinct(options.getClassPath(), options.getAppClassPath()), Path::of));
    }

    /**
     * Reads the files of the class path entries; an entry that is neither a
     * directory nor a jar or zip file is skipped as the frontend skips it.
     */
    static ResourceClassLists read(List<Path> classPath) {
        Map<Format, Set<String>> names = Maps.newLinkedHashMap();
        Map<Format, String> reasons = Maps.newLinkedHashMap();
        for (Format format : Format.values()) {
            for (Path entry : classPath) {
                try {
                    byte[] content = contentOf(entry, format.resource());
                    if (content != null) {
                        names.computeIfAbsent(format, f -> Sets.newLinkedSet())
                                .addAll(format.namesIn(content));
                    }
                } catch (IOException e) {
                    names.remove(format);
                    reasons.put(format, format.resource() + " of " + entry + " cannot be read: " + e);
                    break;
                }
            }
        }
        return new ResourceClassLists(names, reasons);
    }

    private static byte @Nullable [] contentOf(Path entry, String resource) throws IOException {
        if (Files.isDirectory(entry)) {
            Path file = entry.resolve(resource);
            return Files.isRegularFile(file) ? Files.readAllBytes(file) : null;
        }
        if (!Files.isRegularFile(entry) || !PathUtils.isZipFile(entry)) {
            return null;
        }
        try (ZipFile zip = new ZipFile(entry.toFile())) {
            ZipEntry file = zip.getEntry(resource);
            if (file == null) {
                return null;
            }
            try (InputStream in = zip.getInputStream(file)) {
                return in.readAllBytes();
            }
        }
    }

    /**
     * @return the names of {@code format}, empty without a file or when its
     * reading stood down
     */
    public Set<String> namesOf(Format format) {
        return names.getOrDefault(format, Set.of());
    }

    /**
     * @return why the files of {@code format} could not be read, or
     * {@code null}
     */
    public @Nullable String standDownReason(Format format) {
        return standDownReasons.get(format);
    }

    /**
     * @return per class that loads named classes, their names
     */
    public Map<String, Set<String>> byLoader() {
        Map<String, Set<String>> byLoader = Maps.newMap();
        names.forEach((format, classes) ->
                byLoader.computeIfAbsent(format.loader(), l -> Sets.newLinkedSet()).addAll(classes));
        return byLoader;
    }
}
