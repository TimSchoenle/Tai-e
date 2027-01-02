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

package pascal.taie.frontend.java;

import org.jspecify.annotations.Nullable;
import org.objectweb.asm.ClassReader;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.AbstractWorldBuilder;
import pascal.taie.World;
import pascal.taie.analysis.pta.plugin.reflection.AnnotationTable;
import pascal.taie.config.JdkImage;
import pascal.taie.config.Options;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.frontend.java.classes.BytecodeClassBuilder;
import pascal.taie.frontend.java.classes.DefaultClassLoader;
import pascal.taie.frontend.java.classes.PhantomClassBuilder;
import pascal.taie.frontend.java.classes.PhantomClassSource;
import pascal.taie.frontend.java.closedworld.ClosedWorldBuilder;
import pascal.taie.frontend.java.closedworld.ModuleUses;
import pascal.taie.frontend.java.closedworld.ResourceClassLists;
import pascal.taie.frontend.java.closedworld.ServiceElementLoads;
import pascal.taie.frontend.java.closedworld.ServiceProviders;
import pascal.taie.frontend.java.ir.FastIRBuilder;
import pascal.taie.frontend.java.project.OptionsProjectBuilder;
import pascal.taie.frontend.java.project.Project;
import pascal.taie.ir.IRBuilder;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassHierarchyImpl;
import pascal.taie.language.classes.ClassSource;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JClassBuilder;
import pascal.taie.language.classes.JClassLoader;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.util.collection.Maps;

import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;

/**
 * The world builder for new frontend. This class is the entry point of the frontend processing.
 */
public class JavaWorldBuilder extends AbstractWorldBuilder {

    private static final Logger logger = LoggerFactory.getLogger(JavaWorldBuilder.class);

    @Override
    public void build(Options options) {
        try {
            runWorldBuilder(options);
        } catch (FrontendException e) {
            throw new RuntimeException(e);
        }
    }

    private void runWorldBuilder(Options options) throws FrontendException {
        World.reset();
        World world = new World();
        World.set(world);

        // options will be used during World building, thus it should be
        // set at first.
        world.setOptions(options);
        // build project from options
        Project project = new OptionsProjectBuilder(options).build();
        // build closed world
        Collection<ClassSource> closedWorld = closedWorldBuilder(project, options,
                serviceProviders(world, options, project), classesOfResources(world, options)).build();
        if (ServiceProviders.isOfSiteContexts(options)) {
            world.storeResult(ServiceElementLoads.RESULT_KEY, ServiceElementLoads.in(closedWorld));
        }
        if (AnnotationTable.isRequested(options)) {
            world.storeResult(AnnotationTable.RESULT_KEY, AnnotationTable.in(closedWorld,
                    AnnotationTable.isRequestedWithTypes(options)));
        }

        // ============ Build frontend components ============
        // create two most basic classes in frontend: class loader and type system
        JClassLoader loader = new DefaultClassLoader(closedWorld);
        FrontendTypeSystem typeSystem = new FrontendTypeSystem(loader);
        // build classes
        // the hierarchy-related API in typeSystem should not be called here, as the class hierarchy is not built
        closedWorld.parallelStream().forEach(source -> {
            JClass jclass = loader.loadClass(source.className());
            JClassBuilder builder;
            if (source instanceof AsmClassSource asmSource) {
                builder = new BytecodeClassBuilder(typeSystem, loader, asmSource, jclass);
            } else if (source instanceof PhantomClassSource pSource) {
                builder = new PhantomClassBuilder(typeSystem, pSource);
            } else {
                throw new UnsupportedOperationException();
            }
            builder.build(jclass);
        });
        // create class hierarchy
        ClassHierarchy hierarchy = new ClassHierarchyImpl(loader);
        typeSystem.setHierarchy(hierarchy);

        // ============ End of building frontend components ============

        // set up class hierarchy
        world.setClassHierarchy(hierarchy);
        // set up type system
        world.setTypeSystem(typeSystem);
        // set main method
        String mainClassName = options.getMainClass();
        if (mainClassName != null) {
            JClass mainClass = hierarchy.getClass(mainClassName);
            if (mainClass != null) {
                JMethod mainMethod = mainClass.getDeclaredMethod(Subsignature.getMain());
                if (mainMethod != null) {
                    world.setMainMethod(mainMethod);
                } else {
                    logger.warn("Warning: main class '{}'" +
                                    " does not have main(String[]) method!",
                            options.getMainClass());
                }
            } else {
                logger.warn("Warning: main class is not found in class hierarchy!");
            }
        } else {
            logger.warn("Warning: main class was not given!");
        }

        // set implicit entries
        world.setImplicitEntries(
                resolveImplicitEntries(hierarchy, options.getJavaVersion()));

        // initialize IR builder
        world.setNativeModel(getNativeModel(typeSystem, hierarchy, options));
        IRBuilder irBuilder = new FastIRBuilder(typeSystem);
        world.setIRBuilder(irBuilder);
        if (options.isPreBuildIR()) {
            irBuilder.buildAll(hierarchy);
        }
    }

    /**
     * Option {@code service-loader-providers} of the pointer analysis: reads
     * the service providers of the class path and the analysed JRE, stores
     * them in the world for the ServiceLoader model and returns them;
     * {@code null} when the option is off or the reading
     * stands down (logged).
     */
    private static @Nullable ServiceProviders serviceProviders(World world, Options options, Project project) {
        if (!ServiceProviders.isRequested(options)) {
            return null;
        }
        ServiceProviders providers = ServiceProviders.read(options, project);
        world.storeResult(ServiceProviders.RESULT_KEY, providers);
        if (providers.isStandingDown()) {
            logger.warn("service-loader-providers stands down: {}", providers.standDownReason());
            return null;
        }
        return providers;
    }

    /**
     * Option {@code resource-class-lists} of the pointer analysis: reads the
     * class lists of the class path and stores them in the world.
     *
     * @return the names of the classes that join the world with the class
     * that loads them; empty when the option is off
     */
    private static Map<String, Set<String>> classesOfResources(World world, Options options) {
        if (!ResourceClassLists.isRequested(options)) {
            return Map.of();
        }
        ResourceClassLists lists = ResourceClassLists.read(options);
        world.storeResult(ResourceClassLists.RESULT_KEY, lists);
        return lists.byLoader();
    }

    /**
     * The builder of the closed world with the {@code providers}: each is a
     * root, or, with option {@code service-loader-world-services}, joins when
     * its service joins or is the text of a string constant of a class of the
     * world that is not one of the JDK's generated module descriptors. The
     * providers of any other service stay out: a ServiceLoader of
     * it needs its Class object, which the analysed code can get only by a
     * name it builds or reads at run time. Such a class is an unknown class to
     * the analysis, and the ServiceLoader model warns when one reaches a
     * ServiceLoader, naming the providers left out. With option
     * {@code service-loader-caller-uses} too, the services a module of the JDK
     * declares to use join with its classes that call ServiceLoader. With that
     * option or {@code service-loader-site-contexts} the providers of a
     * service without a class file are roots: an unknown service can name it.
     * With option {@code reflection-annotations} of the pointer analysis, the
     * classes that the annotations of a class name join with it.
     * The classes {@code named} by the class lists of a library join with the
     * class that loads them.
     */
    private static ClosedWorldBuilder closedWorldBuilder(Project project, Options options,
                                                         @Nullable ServiceProviders providers,
                                                         Map<String, Set<String>> named) {
        boolean withTypes = AnnotationTable.isRequestedWithTypes(options);
        Function<ClassReader, Set<String>> alsoNamed = AnnotationTable.isRequested(options)
                ? file -> AnnotationTable.classesNamedIn(file, withTypes) : file -> Set.of();
        if (providers == null) {
            return new ClosedWorldBuilder(project, List.of(), named, null, alsoNamed);
        }
        if (ServiceProviders.isOfWorldServices(options)) {
            logger.info("service-loader-providers: {} services, the providers of those in the world join it",
                    providers.services().size());
            boolean callerUses = ServiceProviders.isOfCallerUses(options);
            // the service joins no world, so nothing else would bring its providers
            List<String> roots = callerUses || ServiceProviders.isOfSiteContexts(options)
                    ? providers.providersOfAbsentServices() : List.of();
            ModuleUses moduleUses = null;
            if (callerUses) {
                moduleUses = ModuleUses.of(JdkImage.of(options).moduleDescriptors());
                logger.info("{}: on in the closed world, {} packages of bounded modules",
                        ModuleUses.OPTION, moduleUses.packageCount());
            }
            Map<String, Set<String>> companions = Maps.newMap();
            companions.putAll(providers.byService());
            // the loader of a class list is no service
            companions.putAll(named);
            return new ClosedWorldBuilder(project, roots, companions, moduleUses, alsoNamed);
        }
        List<String> roots = providers.allProviders();
        logger.info("service-loader-providers: {} services, {} provider classes as roots",
                providers.services().size(), roots.size());
        return new ClosedWorldBuilder(project, roots, named, null, alsoNamed);
    }
}
