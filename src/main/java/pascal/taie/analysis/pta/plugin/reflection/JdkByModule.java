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
import pascal.taie.WorldBuilder;
import pascal.taie.frontend.java.JavaWorldBuilder;
import pascal.taie.language.classes.JClass;
import pascal.taie.util.collection.Sets;

import java.lang.module.ModuleDescriptor;
import java.lang.module.ModuleFinder;
import java.lang.module.ModuleReference;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Set;

/**
 * Option {@code reflection-jdk-by-module}: a class in a package of the JDK
 * ({@link EncapsulatedFields#isJdk}) counts as a class of the JDK where it
 * makes a member accessible ({@link ReflectiveActionModel#isJdkOpener}) only
 * if the world read it from the JRE, or its package is a package of a named
 * module of the analysed JDK. Without it a class of the class path in such a
 * package, {@code com.sun.jna.*} for one, counts as an opener of the JDK.
 * <p>
 * The Java frontend marks every class whose class file it reads from a
 * class path entry (application or library) as an application class, and a
 * class of the JRE containers as none ({@code Project#isApp}). A class of
 * the class path is defined by a class loader of the class path and lies in
 * its unnamed module, unless its package is one of a named module of the
 * boot layer: the class loaders delegate such a package to its module, so
 * the class that runs is the module's. A class in a package of any system
 * module stays a JDK class here, whatever copy the world read (for a module
 * outside the boot layer that only opens more). An unnamed module has no qualified opens and, by the
 * premises of the member checks (S115 vh, S120-P1), no open {@code java.}
 * package: {@code checkCanSetAccessible} treats it as a caller outside the
 * JDK. The option only takes classes out of the JDK, and every rule gives a
 * caller outside the JDK at most the members it gives one of the JDK.
 * <p>
 * The packages are those of the modules of the JDK the analysis runs on
 * ({@link ModuleFinder#ofSystem()}). Stands down, with one log line, unless
 * the world is built by the Java frontend (whose application flag means the
 * class-path origin) and reads the JDK the analysis runs on, and unless
 * option {@code reflection-encapsulated-fields} is off or in its jdk-rules
 * mode (in its plain mode a caller outside the JDK opens no field, not even
 * one {@code checkCanSetAccessible} lets it open).
 */
final class JdkByModule {

    private static final Logger logger = LoggerFactory.getLogger(JdkByModule.class);

    /** The option that turns the rule on. */
    static final String OPTION = "reflection-jdk-by-module";

    /** The packages of the named modules of the analysed JDK. */
    private final Set<String> modulePackages;

    private JdkByModule(Set<String> modulePackages) {
        this.modulePackages = modulePackages;
    }

    /**
     * @param builder    the class of the builder of the world
     * @param currentJre whether the world reads the JDK the analysis runs on
     * @param fieldRules whether a caller outside the JDK opens fields by the
     *                   rules of {@code checkCanSetAccessible} (option
     *                   {@code reflection-encapsulated-fields} is off or in
     *                   its jdk-rules mode); without them such a caller opens
     *                   no field at all, so no class may leave the JDK
     * @return the rule over the system modules of the JDK the analysis runs
     * on, or {@code null} (logged) when it stands down
     */
    static @Nullable JdkByModule of(@Nullable Class<? extends WorldBuilder> builder, boolean currentJre,
                                    boolean fieldRules) {
        if (!fieldRules) {
            logger.info("Reflection JDK by module: stands down,"
                    + " reflection-encapsulated-fields is on without its jdk-rules");
            return null;
        }
        if (builder != JavaWorldBuilder.class) {
            logger.info("Reflection JDK by module: stands down, the world builder is {}",
                    builder == null ? null : builder.getName());
            return null;
        }
        if (!currentJre) {
            logger.info("Reflection JDK by module: stands down,"
                    + " the world does not read the JDK the analysis runs on");
            return null;
        }
        List<ModuleDescriptor> descriptors = new ArrayList<>();
        for (ModuleReference module : ModuleFinder.ofSystem().findAll()) {
            descriptors.add(module.descriptor());
        }
        JdkByModule rule = of(descriptors);
        logger.info("Reflection JDK by module: on, {} packages of {} modules;"
                + " another class of the class path is no JDK opener", rule.modulePackages.size(), descriptors.size());
        return rule;
    }

    /**
     * @return the rule over {@code descriptors}, the modules of the analysed
     * JDK
     */
    static JdkByModule of(Collection<ModuleDescriptor> descriptors) {
        Set<String> packages = Sets.newSet();
        for (ModuleDescriptor descriptor : descriptors) {
            packages.addAll(descriptor.packages());
        }
        return new JdkByModule(packages);
    }

    /**
     * @return whether {@code clazz}, a class in a package of the JDK, runs as
     * a class of the JDK: the world read it from the JRE, or its package is
     * one of a named module of the analysed JDK
     */
    boolean isJdk(JClass clazz) {
        if (!clazz.isApplication()) {
            return true;
        }
        String name = clazz.getName();
        int dot = name.lastIndexOf('.');
        return dot >= 0 && modulePackages.contains(name.substring(0, dot));
    }
}
