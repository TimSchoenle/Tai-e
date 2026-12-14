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
import pascal.taie.language.classes.JClass;
import pascal.taie.util.collection.Maps;

import java.lang.module.ModuleDescriptor;
import java.lang.module.ModuleFinder;
import java.lang.module.ModuleReference;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Option {@code reflection-openers-module-precise}: which class of the JDK
 * may make a member accessible, by the modules of the analysed JDK. Without
 * it every class of the JDK counts as an opener of every member
 * ({@link ReflectiveActionModel#isJdkOpener}). JDK 25
 * {@code AccessibleObject.checkCanSetAccessible(Class, Class, boolean)}
 * (lines 280-332 of its source) lets a caller frame make a member of a class
 * in a named module accessible only when the caller's module is the
 * declaring module (line 300) or {@code java.base} (line 301), when the
 * declaring class is public, its package exported to the caller's module and
 * the member public, or protected and static with the caller a subclass of
 * the declaring class (lines 308-321), or when the package is open to the
 * caller's module (line 324). A caller of the JDK that is not let open a
 * member here makes it accessible only by the rules for callers outside the
 * JDK ({@link EncapsulatedMethods#openBy}, {@link EncapsulatedFields#openBy}),
 * which keep the public and protected-static cases.
 * <p>
 * The module of a class is the module of the analysed JDK whose descriptor
 * lists the class's package; a class whose package no module lists is in an
 * unnamed module. A member whose package no module lists keeps the rule
 * without this option (it opens). The descriptors are those of the JDK the
 * analysis runs on ({@link ModuleFinder#ofSystem()}, the {@code jrt:/} image),
 * so the option stands down unless the world reads that JDK.
 * <p>
 * The opens at run time are those of the descriptors: no module of JDK 25
 * adds an open of a {@code java.} package to another module at run time
 * ({@code Modules.addOpens} is called by {@code Proxy} and
 * {@code MethodHandleProxies} only for their dynamic modules or the module
 * of a package-private proxy interface, always to {@code java.base}; by JFR only for event, setting and
 * {@code @MetadataDefinition} annotation classes; by
 * {@code ModuleBootstrap} only for {@code --add-opens} and the qualified
 * opens of the descriptors; by {@code LauncherHelper} only for the
 * {@code Add-Opens} attribute of an executable JAR, to unnamed modules; and
 * by {@code InstrumentationImpl} only for an agent), and
 * {@code Module.addOpens} and {@code ModuleLayer.Controller.addOpens} are
 * called in the JDK only on the caller's own packages or layer, none of them
 * a {@code java.} package. The premises of the member checks stay: no {@code --add-opens} of
 * a {@code java.} package, no agent that opens one, S120-P1.
 */
final class ModuleOpeners {

    private static final Logger logger = LoggerFactory.getLogger(ModuleOpeners.class);

    /** The option that turns the check on. */
    static final String OPTION = "reflection-openers-module-precise";

    /** The package of {@code java.lang.Object}, whose module is java.base. */
    private static final String OBJECT_PACKAGE = "java.lang";

    /** The module of each package of the analysed JDK. */
    private final Map<String, String> moduleOfPackage;

    /**
     * The modules each opened package is open to, by "module/package"; an
     * empty set for a package open to every module.
     */
    private final Map<String, Set<String>> opens;

    /** The module of {@code java.lang.Object}, or {@code null}. */
    private final @Nullable String base;

    private ModuleOpeners(Map<String, String> moduleOfPackage, Map<String, Set<String>> opens) {
        this.moduleOfPackage = moduleOfPackage;
        this.opens = opens;
        this.base = moduleOfPackage.get(OBJECT_PACKAGE);
    }

    /**
     * @param currentJre whether the world reads the JDK the analysis runs on
     * @return the check over the system modules of the JDK the analysis runs
     * on, or {@code null} (logged) when it stands down
     */
    static @Nullable ModuleOpeners of(boolean currentJre) {
        if (!currentJre) {
            logger.info("Reflection openers module-precise: stands down,"
                    + " the world does not read the JDK the analysis runs on");
            return null;
        }
        List<ModuleDescriptor> descriptors = new ArrayList<>();
        for (ModuleReference module : ModuleFinder.ofSystem().findAll()) {
            descriptors.add(module.descriptor());
        }
        ModuleOpeners check = of(descriptors);
        logger.info("Reflection openers module-precise: on, {} modules, {} packages, {} opened packages",
                descriptors.size(), check.moduleOfPackage.size(), check.opens.size());
        return check;
    }

    /**
     * @return the check over {@code descriptors}, the modules of the
     * analysed JDK
     */
    static ModuleOpeners of(Collection<ModuleDescriptor> descriptors) {
        Map<String, String> moduleOfPackage = Maps.newMap();
        Map<String, Set<String>> opens = Maps.newMap();
        for (ModuleDescriptor descriptor : descriptors) {
            for (String pkg : descriptor.packages()) {
                moduleOfPackage.put(pkg, descriptor.name());
            }
            boolean open = descriptor.isOpen();
            if (open) {
                for (String pkg : descriptor.packages()) {
                    opens.put(key(descriptor.name(), pkg), Set.of());
                }
            }
            for (ModuleDescriptor.Opens directive : descriptor.opens()) {
                opens.put(key(descriptor.name(), directive.source()), Set.copyOf(directive.targets()));
            }
        }
        return new ModuleOpeners(moduleOfPackage, opens);
    }

    /**
     * @return whether {@code caller}, a class of the JDK, may make a member of
     * {@code declaring} accessible whatever the member's modifiers: its
     * module is the declaring module or java.base, or the declaring module
     * opens the package to it; also when the declaring package is in no
     * module of the analysed JDK
     */
    boolean opensAny(JClass caller, JClass declaring) {
        return opensAny(packageOf(caller), packageOf(declaring));
    }

    /**
     * {@link #opensAny(JClass, JClass)} by the packages of the classes.
     */
    boolean opensAny(String callerPackage, String pkg) {
        String declaringModule = moduleOfPackage.get(pkg);
        if (declaringModule == null) {
            return true;
        }
        String callerModule = moduleOfPackage.get(callerPackage);
        if (declaringModule.equals(callerModule)
                || (callerModule != null && callerModule.equals(base))) {
            return true;
        }
        Set<String> targets = opens.get(key(declaringModule, pkg));
        return targets != null
                && (targets.isEmpty() || (callerModule != null && targets.contains(callerModule)));
    }

    private static String key(String module, String pkg) {
        return module + "/" + pkg;
    }

    private static String packageOf(JClass clazz) {
        String name = clazz.getName();
        int dot = name.lastIndexOf('.');
        return dot < 0 ? "" : name.substring(0, dot);
    }
}
