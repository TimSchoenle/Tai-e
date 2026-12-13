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
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.net.URI;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.util.List;
import java.util.Map;

/**
 * Option {@code reflection-trampoline-unnamed}: {@code sun.reflect.misc.Trampoline}
 * does not count as a class of the JDK where a class makes a member
 * accessible ({@link EncapsulatedFields}, {@link EncapsulatedMethods}). JDK
 * 25 and JDK 17 source: {@code MethodUtil.getTrampolineClass} defines the
 * trampoline from its own class-file bytes in a {@code MethodUtil} loader,
 * so it lies in an unnamed module, outside {@code java.base}; a copy that
 * the boot loader defines throws in its class initializer. By the owner
 * premise S118-P4 ({@code reflection-trampoline-bounce}) only that copy
 * runs. Its superclass is {@code Object}, which has no protected static
 * member, so {@code checkCanSetAccessible} lets it make accessible only
 * public members of public {@code java.} classes.
 * <p>
 * Stands down, with one log line naming the reason, unless option
 * {@code reflection-encapsulated-fields} or
 * {@code reflection-encapsulated-methods} is on, option
 * {@code reflection-trampoline-bounce} is on and its rule holds, the world
 * reads the JDK the analysis runs on, and the class files of
 * {@code Trampoline} and {@code MethodUtil} there have one pair of the
 * SHA-256 pins below: those of JDK 25.0.5 (the client runs) or of JDK
 * 17.0.21 (the tests run; same source shape, {@code MethodUtil.java} lines
 * 48-75 and 329-370).
 */
final class TrampolineUnnamed {

    private static final Logger logger = LoggerFactory.getLogger(TrampolineUnnamed.class);

    static final String OPTION = "reflection-trampoline-unnamed";

    static final String TRAMPOLINE = "sun.reflect.misc.Trampoline";

    /** The SHA-256 pins of the class files by class name, one map per JDK build. */
    static final List<Map<String, String>> PINS = List.of(
            Map.of(TRAMPOLINE, "be17730e32de35411374b182a1abd546f1bb1ff0f90132dc59c2bf24f4a55360",
                    MethodUtilRelay.UTIL, "44fb35c4d7501fb83b8004c2a64dab8561cfe7166e87c99f2fb0c03b91375f89"),
            Map.of(TRAMPOLINE, "df20083f4a719495f0879a863d04a255ba31912b6369adb3d70a854f9e67775b",
                    MethodUtilRelay.UTIL, "3be2201d1772f43cdf0168fba08df195809dd33a1f9220a748a99dea8688c97e"));

    private TrampolineUnnamed() {
    }

    /**
     * @param opens         whether option
     *                      {@code reflection-encapsulated-fields} or
     *                      {@code reflection-encapsulated-methods} is on, the
     *                      only readers of the JDK opener check
     * @param bounce        whether the rule of option
     *                      {@code reflection-trampoline-bounce} is on
     * @param currentJre    whether the world reads the JDK the analysis
     *                      runs on
     * @return the trampoline class, or {@code null} when the rule stands
     * down (logged with its reason)
     */
    static @Nullable JClass of(ClassHierarchy hierarchy, boolean opens, boolean bounce,
                               boolean currentJre) {
        return of(hierarchy, opens, bounce, currentJre, PINS);
    }

    /**
     * {@link #of(ClassHierarchy, boolean, boolean, boolean)} with the pin
     * maps {@code pins} (class name to SHA-256 hex digest, one map per JDK
     * build) in place of the pins of this class.
     */
    static @Nullable JClass of(ClassHierarchy hierarchy, boolean opens, boolean bounce,
                               boolean currentJre, List<Map<String, String>> pins) {
        String reason = standDownReason(hierarchy, opens, bounce, currentJre, pins);
        if (reason != null) {
            logger.info("Reflection trampoline unnamed: stands down, {}", reason);
            return null;
        }
        logger.info("Reflection trampoline unnamed: on, {} is no JDK opener", TRAMPOLINE);
        return hierarchy.getJREClass(TRAMPOLINE);
    }

    /**
     * @return why the rule stands down (the text of its log line), or
     * {@code null} when it is on; parameters as in
     * {@link #of(ClassHierarchy, boolean, boolean, boolean, List)}
     */
    static @Nullable String standDownReason(ClassHierarchy hierarchy, boolean opens, boolean bounce,
                                           boolean currentJre, List<Map<String, String>> pins) {
        if (!opens) {
            return "neither reflection-encapsulated-fields nor reflection-encapsulated-methods is on";
        }
        if (!bounce) {
            return "the rule of reflection-trampoline-bounce is off";
        }
        if (!currentJre) {
            return "the world does not read the JDK the analysis runs on";
        }
        if (hierarchy.getJREClass(TRAMPOLINE) == null) {
            return TRAMPOLINE + " is not in the world";
        }
        Map<String, String> digests = Maps.newMap();
        for (String name : List.of(TRAMPOLINE, MethodUtilRelay.UTIL)) {
            try {
                digests.put(name, sha256OfCurrentJre(name));
            } catch (IOException e) {
                return name + " cannot be read from jrt:/: " + e.getMessage();
            }
        }
        return pins.contains(digests) ? null : "the class files differ from every pin " + digests;
    }

    /**
     * @return the SHA-256 of the class file of {@code className} in
     * {@code java.base} of the JDK the analysis runs on, which the world
     * reads when it reads the current JRE
     */
    static String sha256OfCurrentJre(String className) throws IOException {
        String file = "/modules/java.base/" + className.replace('.', '/') + ".class";
        return RelayHoldersOwnNew.sha256(Files.readAllBytes(
                FileSystems.getFileSystem(URI.create("jrt:/")).getPath(file)));
    }
}
