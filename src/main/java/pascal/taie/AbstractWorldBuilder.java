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

package pascal.taie;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.config.Options;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.natives.DefaultNativeModel;
import pascal.taie.language.natives.EmptyNativeModel;
import pascal.taie.language.natives.NativeModel;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.ClassNameExtractor;
import pascal.taie.util.collection.Streams;

import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.stream.Collectors;
import java.util.stream.Stream;

/**
 * Common functionality for {@link WorldBuilder} implementations.
 */
public abstract class AbstractWorldBuilder implements WorldBuilder {

    private static final Logger logger = LoggerFactory.getLogger(AbstractWorldBuilder.class);

    protected static final String JREs = "java-benchmarks/JREs";

    protected static final String ANDROID_PLATFORMs = "android-benchmarks/android-platforms";

    protected static final List<String> implicitEntries = List.of(
            "<java.lang.System: void initializeSystemClass()>",
            "<java.lang.Thread: void <init>(java.lang.ThreadGroup,java.lang.Runnable)>",
            "<java.lang.Thread: void <init>(java.lang.ThreadGroup,java.lang.String)>",
            "<java.lang.Thread: void exit()>",
            "<java.lang.ThreadGroup: void <init>()>",
            "<java.lang.ThreadGroup: void <init>(java.lang.ThreadGroup,java.lang.String)>",
            "<java.lang.ThreadGroup: void uncaughtException(java.lang.Thread,java.lang.Throwable)>",
            "<java.lang.ClassLoader: void <init>()>",
            "<java.lang.ClassLoader: java.lang.Class loadClassInternal(java.lang.String)>",
            "<java.lang.ClassLoader: void checkPackageAccess(java.lang.Class,java.security.ProtectionDomain)>",
            "<java.lang.ClassLoader: void addClass(java.lang.Class)>",
            "<java.lang.ClassLoader: long findNative(java.lang.ClassLoader,java.lang.String)>",
            "<java.security.PrivilegedActionException: void <init>(java.lang.Exception)>"
    );

    /**
     * The Java version the signatures of {@link #startupEntries} are read from.
     */
    private static final int STARTUP_ENTRIES_JAVA_VERSION = 25;

    /**
     * The static methods that the virtual machine enters since Java
     * {@value #STARTUP_ENTRIES_JAVA_VERSION}, in its order. They take no
     * objects.
     */
    private static final List<String> startupEntries = List.of(
            "<java.lang.System: void initPhase1()>",
            "<java.lang.System: int initPhase2(boolean,boolean)>",
            "<java.lang.System: void initPhase3()>",
            // after the last thread that is no daemon ends
            "<java.lang.Shutdown: void shutdown()>"
    );

    /**
     * @return the methods of {@link #implicitEntries} the library has (the
     * others are logged, as a virtual machine enters another method in their
     * place), and the startup entries of its version.
     * @throws IllegalStateException if the library lacks a startup entry
     */
    protected static List<JMethod> resolveImplicitEntries(
            ClassHierarchy hierarchy, int javaVersion) {
        List<JMethod> entries = new ArrayList<>();
        List<String> missing = resolve(implicitEntries, hierarchy, entries);
        if (!missing.isEmpty()) {
            logger.warn("{} of {} implicit entries do not exist in Java {}: {}",
                    missing.size(), implicitEntries.size(), javaVersion, missing);
        }
        if (javaVersion >= STARTUP_ENTRIES_JAVA_VERSION) {
            missing = resolve(startupEntries, hierarchy, entries);
            if (!missing.isEmpty()) {
                throw new IllegalStateException("Startup entries do not exist in Java "
                        + javaVersion + ": " + missing);
            }
        }
        return List.copyOf(entries);
    }

    /**
     * Adds the methods of the signatures to {@code methods}.
     *
     * @return the signatures without a method
     */
    private static List<String> resolve(
            List<String> signatures, ClassHierarchy hierarchy, List<JMethod> methods) {
        List<String> missing = new ArrayList<>();
        for (String signature : signatures) {
            JMethod method = hierarchy.getJREMethod(signature);
            if (method == null) {
                missing.add(signature);
            } else {
                methods.add(method);
            }
        }
        return missing;
    }

    protected static String getClassPath(Options options) {
        if (options.isUseCurrentJRE()) {
            return Streams.concat(
                            options.getAppClassPath().stream(),
                            options.getClassPath().stream())
                    .collect(Collectors.joining(File.pathSeparator));
        } else { // otherwise, we manually specify JRE jars
            // check existence of JREs
            File jreDir = new File(JREs);
            if (!jreDir.exists()) {
                throw new RuntimeException("""
                        Failed to locate Java library.
                        Please clone submodule 'java-benchmarks' by command:
                        'git submodule update --init --recursive' (if you are running Tai-e)
                        or 'git clone https://github.com/pascal-lab/java-benchmarks' (if you are using Tai-e as a dependency),
                        then put it in Tai-e's working directory.""");
            }
            String jrePath = String.format("%s/jre1.%d",
                    JREs, options.getJavaVersion());
            try (Stream<Path> paths = Files.walk(Path.of(jrePath))) {
                return Streams.concat(
                                paths.map(Path::toString).filter(p -> p.endsWith(".jar")),
                                options.getAppClassPath().stream(),
                                options.getClassPath().stream())
                        .collect(Collectors.joining(File.pathSeparator));
            } catch (IOException e) {
                throw new RuntimeException("Analysis on Java " +
                        options.getJavaVersion() + " library is not supported yet", e);
            }
        }
    }

    /**
     * Obtains Android JDK path.
     * TODO: temporarily use Soot to extract SDK version from given apk.
     */
    protected static String getAndroidJDKPath(Options options) {
        // check existence of JREs
        File jreDir = new File(JREs);
        if (!jreDir.exists()) {
            throw new RuntimeException("""
                    Failed to locate Java library.
                    Please clone submodule 'java-benchmarks' by command:
                    'git submodule update --init --recursive' (if you are running Tai-e)
                    or 'git clone https://github.com/pascal-lab/java-benchmarks' (if you are using Tai-e as a dependency),
                    then put it in Tai-e's working directory.""");
        }
        String jrePath = String.format("%s/jre1.%d",
                JREs, options.getJavaVersion());
        try (Stream<Path> paths = Files.walk(Path.of(jrePath))) {
            return paths.map(Path::toString)
                    .filter(p -> p.endsWith(".jar"))
                    .collect(Collectors.joining(File.pathSeparator));
        } catch (IOException e) {
            throw new RuntimeException("Analysis on Java " +
                    options.getJavaVersion() + " library is not supported yet", e);
        }
    }

    protected static void validateAndroidJars(String androidJars) {
        if (new File(androidJars).exists()) {
            return;
        }
        if (ANDROID_PLATFORMs.equals(androidJars)) {
            throw new RuntimeException("""
                   Failed to locate Android platforms.
                   Please clone submodule 'android-benchmarks' by command:
                   'git submodule update --init --recursive' (if you are running Tai-e)
                   or 'git clone https://github.com/pascal-lab/android-benchmarks' (if you are using Tai-e as a dependency),
                   then put it in Tai-e's working directory.""");
        }
        throw new RuntimeException(
                "Failed to locate Android platforms: " + androidJars);
    }

    protected static NativeModel getNativeModel(
            TypeSystem typeSystem, ClassHierarchy hierarchy, Options options) {
        return options.enableNativeModel() ?
                new DefaultNativeModel(typeSystem, hierarchy, options.getJavaVersion()) :
                new EmptyNativeModel();
    }

    /**
     * Obtains all input classes specified in {@code options}.
     */
    protected static List<String> getInputClasses(Options options) {
        List<String> classes = new ArrayList<>();
        // process --input-classes
        options.getInputClasses().forEach(value -> {
            if (value.endsWith(".txt")) {
                // value is a path to a file that contains class names
                try (Stream<String> lines = Files.lines(Path.of(value))) {
                    lines.forEach(classes::add);
                } catch (IOException e) {
                    logger.warn("Failed to read input class file {} due to {}",
                            value, e);
                }
            } else {
                // value is a class name
                classes.add(value);
            }
        });
        // process --app-class-path
        for (String path : options.getAppClassPath()) {
            classes.addAll(ClassNameExtractor.extract(path));
        }
        return classes;
    }
}
