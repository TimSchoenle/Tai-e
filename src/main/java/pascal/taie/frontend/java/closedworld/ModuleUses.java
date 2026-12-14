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
 * The services the modules of the JDK declare to use: what
 * {@code ServiceLoader.load(Class)}, {@code load(Class, ClassLoader)} and
 * {@code loadInstalled(Class)} accept from a class of such a module
 * ({@code Module.canUse}), besides the services added at run time.
 * <p>
 * Not for {@code java.base}, whose uses are not checked before the VM has
 * booted, and not for automatic modules, which can use any service.
 */
public final class ModuleUses {

    /** The option (of the pointer analysis) that reads the uses. */
    public static final String OPTION = "service-loader-caller-uses";

    private static final String BASE = "java.base";

    private static final int CONSTANT_METHOD_REF = 10;

    private static final String SERVICE_LOADER = "java/util/ServiceLoader";

    private static final Set<String> LOADS = Set.of("load", "loadInstalled");

    private static final String SERVICE_FIRST = "(Ljava/lang/Class;";

    /** The declared services of each bounded module, by its packages. */
    private final Map<String, Set<String>> usesOfPackage;

    private ModuleUses(Map<String, Set<String>> usesOfPackage) {
        this.usesOfPackage = usesOfPackage;
    }

    /**
     * @return the uses of the modules of the JDK the analysis runs on
     */
    public static ModuleUses ofSystem() {
        List<ModuleDescriptor> descriptors = new ArrayList<>();
        for (ModuleReference module : ModuleFinder.ofSystem().findAll()) {
            descriptors.add(module.descriptor());
        }
        return of(descriptors);
    }

    public static ModuleUses of(Collection<ModuleDescriptor> descriptors) {
        Map<String, Set<String>> uses = Maps.newMap();
        for (ModuleDescriptor descriptor : descriptors) {
            if (!descriptor.isAutomatic() && !descriptor.name().equals(BASE)) {
                descriptor.packages().forEach(p -> uses.put(p, descriptor.uses()));
            }
        }
        return new ModuleUses(uses);
    }

    /**
     * @param jreClass the name of a class the world read from the JRE
     * @return the names of the services its module declares to use, or
     * {@code null} if its module is not bounded
     */
    public @Nullable Set<String> usesOf(String jreClass) {
        return usesOfPackage.get(jreClass.substring(0, Math.max(0, jreClass.lastIndexOf('.'))));
    }

    public int packageCount() {
        return usesOfPackage.size();
    }

    /**
     * @return whether the class file refers to a method of
     * {@code ServiceLoader} that checks its argument 0, a service, against
     * the uses of the caller's module
     */
    static boolean refersToLoad(ClassReader reader) {
        char[] buffer = new char[reader.getMaxStringLength()];
        for (int i = 1; i < reader.getItemCount(); i++) {
            int offset = reader.getItem(i);
            if (offset > 0 && reader.readByte(offset - 1) == CONSTANT_METHOD_REF
                    && reader.readClass(offset, buffer).equals(SERVICE_LOADER)) {
                int nameAndType = reader.getItem(reader.readUnsignedShort(offset + 2));
                if (LOADS.contains(reader.readUTF8(nameAndType, buffer))
                        && reader.readUTF8(nameAndType + 2, buffer).startsWith(SERVICE_FIRST)) {
                    return true;
                }
            }
        }
        return false;
    }

    /**
     * @return whether the method named is one of those of
     * {@link #refersToLoad}
     */
    static boolean isLoad(String owner, String name, String descriptor) {
        return owner.equals(SERVICE_LOADER) && LOADS.contains(name) && descriptor.startsWith(SERVICE_FIRST);
    }
}
