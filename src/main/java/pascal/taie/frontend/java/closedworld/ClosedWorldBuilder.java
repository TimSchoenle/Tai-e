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
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.frontend.java.FrontendException;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.frontend.java.project.ClassFile;
import pascal.taie.frontend.java.project.ClassIndex;
import pascal.taie.frontend.java.project.Project;
import pascal.taie.language.classes.ClassSource;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Queue;
import java.util.Set;
import java.util.concurrent.CompletionService;
import java.util.concurrent.ConcurrentMap;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorCompletionService;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.function.Function;

/**
 * Build the closed world via reference analysis.
 */
public class ClosedWorldBuilder {

    private static final Logger logger = LoggerFactory.getLogger(ClosedWorldBuilder.class);

    private static final Set<String> BASIC_CLASSES = Set.of(
            // For simulating the FileSystem class, we need the implementation
            // of the FileSystem, but the classes are not loaded automatically
            // due to the indirection via native code.
            "java.io.UnixFileSystem",
            "java.io.WinNTFileSystem",
            "java.io.Win32FileSystem",
            "java.lang.ref.Finalizer"
    );

    private static final int THREAD_POOL_SIZE = 8;

    /**
     * The constant pool tag of CONSTANT_String_info (JVMS 4.4.3).
     */
    private static final int CONSTANT_STRING = 8;

    /**
     * The JDK's generated copies of the module descriptors of its image
     * ({@code jlink}): their constants are data, the names of every service
     * and provider, and name no class the code loads by them. Their string
     * constants bring no companion; whether one was needed is checked where
     * the companions are used (the ServiceLoader model names each provider
     * of a seen service that is not in the world).
     */
    private static final String MODULE_DESCRIPTOR_DATA = "jdk.internal.module.SystemModules$";

    private final Project project;

    private final ExecutorService executorService =
            Executors.newFixedThreadPool(THREAD_POOL_SIZE);

    private final CompletionService<ResolveResult> completionService =
            new ExecutorCompletionService<>(executorService);

    private ClassIndex index;

    private ConcurrentMap<String, ClassSource> sourceMap;

    /**
     * Further roots of the closure: classes that join only when the project
     * has them (a name of no class makes no phantom class).
     */
    private final Collection<String> extraRoots;

    /**
     * Classes that join as soon as another class has joined or any string
     * constant of a class of the world (but those of
     * {@link #MODULE_DESCRIPTOR_DATA}) is its name: the name of that class to
     * their names (e.g. a service to its providers). As with
     * {@link #extraRoots}, a name of no class makes no phantom class.
     */
    private final Map<String, Set<String>> companions;

    /**
     * The modules whose declared services, those that have
     * {@link #companions}, join as soon as a class of the JRE in the module
     * that refers to a checked load of ServiceLoader has joined; or
     * {@code null}.
     */
    private final @Nullable ModuleUses moduleUses;

    /**
     * Gives per class file the classes that join with it. As with
     * {@link #extraRoots}, a name of no class makes no phantom class.
     */
    private final Function<ClassReader, Set<String>> alsoNamed;

    /**
     * @param extraRoots further roots, e.g. the service providers of option
     *                   {@code service-loader-providers}
     * @param companions per class name the classes that join when that class
     *                   joins, e.g. the providers of a service with option
     *                   {@code service-loader-world-services}
     * @param moduleUses the modules whose declared services join with their
     *                   classes that call ServiceLoader, or {@code null}
     * @param alsoNamed  per class file further classes that join with it
     *                   when the project has them, e.g. those that its
     *                   annotations name with option
     *                   {@code reflection-annotations}
     */
    public ClosedWorldBuilder(Project project, Collection<String> extraRoots,
                              Map<String, Set<String>> companions, @Nullable ModuleUses moduleUses,
                              Function<ClassReader, Set<String>> alsoNamed) {
        this.project = project;
        this.extraRoots = List.copyOf(extraRoots);
        this.companions = Map.copyOf(companions);
        this.moduleUses = moduleUses;
        this.alsoNamed = alsoNamed;
    }

    public Collection<ClassSource> build() throws FrontendException {
        sourceMap = Maps.newConcurrentMap();
        index = project.makeIndex();
        // initialize starting point of closure construction
        List<String> initialClasses = new ArrayList<>();
        String entry = project.mainClass();
        if (entry != null) {
            initialClasses.add(entry);
        }
        initialClasses.addAll(project.inputClasses());
        initialClasses.addAll(BASIC_CLASSES);
        for (String name : extraRoots) {
            if (index.find(name) != null) {
                initialClasses.add(name);
            }
        }
        try {
            buildClosure(initialClasses);
        } catch (InterruptedException ex) {
            throw new FrontendException(ex);
        } catch (ExecutionException ex) {
            Throwable cause = ex.getCause();
            if (cause instanceof FrontendException fex) {
                throw fex;
            } else {
                throw new FrontendException(cause);
            }
        } finally {
            // call it explicitly, otherwise the program will not stop
            // even after main() returns
            executorService.shutdown();
        }
        var classes = sourceMap.values();
        sourceMap = null;
        index = null;
        return classes;
    }

    private void buildClosure(Collection<String> classNames)
            throws ExecutionException, InterruptedException {
        Queue<String> workList = new LinkedList<>(classNames);
        Set<String> founded = Sets.newHybridSet();

        // deltaCount means (founded, not completed) - completed, a.k.a "on the fly"
        // it MUST be equal to the task that
        // completionService are current running (not retried by user)
        int deltaCount = 0;

        // this loop will satisfy:
        // deltaCount_{before} < deltaCount_{after} \/ tempDeltaCount == 0
        while (!workList.isEmpty() || deltaCount > 0) {

            // first, poll all classes from workList
            // They will be built in parallel
            int tempDeltaCount = 0;
            while (!workList.isEmpty()) {
                String className = workList.poll();
                if (!founded.contains(className)) {
                    founded.add(className);
                    completionService.submit(() -> resolveDeps(className));
                    tempDeltaCount++;
                }
            }
            deltaCount += tempDeltaCount;

            // if there are enough classes to wait for,
            // or this iteration do not found new class
            //    (which means you have to process all remaining classes)
            // wait them for build completed
            if (deltaCount >= THREAD_POOL_SIZE || tempDeltaCount == 0) {
                while (deltaCount > 0) {
                    Future<ResolveResult> future = completionService.take();
                    ResolveResult result = future.get();
                    updateIteration(result, founded, workList);
                    deltaCount--;
                }
            }
        }
    }

    private void updateIteration(ResolveResult result,
                                 Set<String> founded, Queue<String> workList) {
        if (result != null) {
            for (ClassSource resolved : result.resolvedSource()) {
                founded.add(resolved.className());
                if (!companions.isEmpty()) {
                    addCompanions(resolved.className(), workList);
                    if (resolved instanceof AsmClassSource source
                            && !resolved.className().startsWith(MODULE_DESCRIPTOR_DATA)) {
                        for (String text : stringConstants(source.reader())) {
                            addCompanions(text, workList);
                        }
                    }
                }
                if (moduleUses != null && resolved instanceof AsmClassSource source && !source.isApp()) {
                    addDeclaredServices(moduleUses, source, workList);
                }
            }
            workList.addAll(result.dependencies());
            // a class loaded by a constant name joins only when the project
            // has it: a string that names no class makes no phantom class
            for (String name : result.namedClasses()) {
                if (!founded.contains(name) && index.find(name) != null) {
                    workList.add(name);
                }
            }
        }
    }

    /**
     * Adds the class {@code name} and its companions to {@code workList} when
     * it has companions, each only when the project has it.
     */
    private void addCompanions(String name, Queue<String> workList) {
        Set<String> names = companions.get(name);
        if (names == null) {
            return;
        }
        if (index.find(name) != null) {
            workList.add(name);
        }
        for (String companion : names) {
            if (index.find(companion) != null) {
                workList.add(companion);
            }
        }
    }

    private void addDeclaredServices(ModuleUses uses, AsmClassSource source, Queue<String> workList) {
        Set<String> services = uses.usesOf(source.className());
        if (services == null || services.isEmpty() || !ModuleUses.refersToLoad(source.reader())) {
            return;
        }
        services.forEach(service -> addCompanions(service, workList));
    }

    /**
     * @return the string constants (CONSTANT_String) of a class file
     */
    private static List<String> stringConstants(ClassReader reader) {
        char[] buffer = new char[reader.getMaxStringLength()];
        List<String> texts = new ArrayList<>();
        for (int i = 1; i < reader.getItemCount(); i++) {
            int offset = reader.getItem(i);
            if (offset > 0 && reader.readByte(offset - 1) == CONSTANT_STRING) {
                texts.add(reader.readUTF8(offset, buffer));
            }
        }
        return texts;
    }

    private ResolveResult resolveDeps(String className)
            throws IOException, FrontendException {
        ClassFile classFile = index.find(className);
        if (classFile == null) {
            if (BASIC_CLASSES.contains(className)) {
                // if some classes in BASIC_CLASSES are not found, then just
                // ignore them for that we use try-catch here to load them,
                // e.g. only load one of the three concrete FileSystem.
                return null;
            }
            logger.warn("Cannot resolve class {}; treating it as phantom class.", className);
            ResolveResult result = DependencyResolver.resolvePhantom(className);
            addClassSource(result);
            return result;
        } else {
            ResolveResult result = DependencyResolver.resolve(project, classFile);
            addClassSource(result);
            List<String> named = new ArrayList<>(result.namedClasses());
            for (ClassSource source : result.resolvedSource()) {
                if (source instanceof AsmClassSource asm) {
                    named.addAll(alsoNamed.apply(asm.reader()));
                }
            }
            return new ResolveResult(result.dependencies(), result.resolvedSource(), named);
        }
    }

    private void addClassSource(ResolveResult result) {
        for (ClassSource source : result.resolvedSource()) {
            sourceMap.put(source.className(), source);
        }
    }
}
