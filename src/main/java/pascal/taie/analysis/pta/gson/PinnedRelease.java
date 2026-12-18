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

package pascal.taie.analysis.pta.gson;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.language.classes.JClass;

import java.nio.file.Path;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Objects;

/**
 * The pinned class files of one release of a library: one jar of the
 * program that has the library data of the check.
 *
 * @param library  the jar file name (or another name of the release), for
 *                 the reason of a mismatch
 * @param pins     the SHA-256 of every pinned class file, by internal name
 * @param accepted the options the release is accepted for, each with its
 *                 premise (the lines {@code #! accepted <option> <premise>}
 *                 of its library data, owner ruling S124-P13)
 */
record PinnedRelease(String library, Map<String, String> pins, Map<String, String> accepted) {

    /**
     * No release: the program has no jar with the library data of the
     * check (every loaded class of the library is then a mismatch).
     */
    static final PinnedRelease NONE = new PinnedRelease("no jar with library data", Map.of(), Map.of());

    /**
     * @return the release of the library data file {@code file} of the jar
     * {@code jar}: its pins and its acceptance lines
     */
    static PinnedRelease read(String jar, Path file) {
        return new PinnedRelease(jar, LibraryData.pins(file), LibraryData.accepted(file));
    }

    /**
     * @return null if the release is accepted for {@code option}, else the
     * reason why the option stands down
     */
    @Nullable String refusal(String option) {
        return accepted.containsKey(option) ? null : LibraryData.refusal(library, option);
    }

    /**
     * Picks the release the loaded classes are from. What was read in a
     * release holds only for a program that has all its classes from that
     * release, so the classes are never matched against several at once.
     *
     * @param releases the pinned releases
     * @param classes  the loaded classes of the library
     * @return the release with the fewest mismatches, the first one of
     * several: the classes are pinned if it has none; {@link #NONE} if
     * there is no release
     */
    static PinnedRelease of(List<PinnedRelease> releases, Collection<JClass> classes) {
        if (releases.isEmpty()) {
            return NONE;
        }
        PinnedRelease best = releases.get(0);
        int fewest = best.mismatches(classes).size();
        for (PinnedRelease release : releases.subList(1, releases.size())) {
            int mismatches = release.mismatches(classes).size();
            if (mismatches < fewest) {
                best = release;
                fewest = mismatches;
            }
        }
        return best;
    }

    /**
     * @return one reason per class that does not match its pin in this
     * release, in the order of the classes
     */
    List<String> mismatches(Collection<JClass> classes) {
        return classes.stream()
                .map(c -> GsonPins.mismatch(c, this))
                .filter(Objects::nonNull)
                .toList();
    }
}
