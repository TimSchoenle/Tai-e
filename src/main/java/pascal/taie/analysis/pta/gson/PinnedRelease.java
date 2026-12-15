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

import pascal.taie.language.classes.JClass;

import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Objects;

/**
 * The pinned class files of one release of a library.
 *
 * @param library       the library and its version, for the reason of a
 *                      mismatch
 * @param pins          the SHA-256 of every pinned class file, by internal
 *                      name
 * @param compilerNames the names javac gave members of these class files
 *                      that the checks look up and that differ between the
 *                      pinned releases, by the role of the member
 */
record PinnedRelease(String library, Map<String, String> pins, Map<String, String> compilerNames) {

    /**
     * A release whose checks look up no such name.
     */
    PinnedRelease(String library, Map<String, String> pins) {
        this(library, pins, Map.of());
    }

    /**
     * Picks the release the loaded classes are from. What was read in a
     * release holds only for a program that has all its classes from that
     * release, so the classes are never matched against several at once.
     *
     * @param releases the pinned releases, at least one
     * @param classes  the loaded classes of the library
     * @return the release with the fewest mismatches, the first one of
     * several: the classes are pinned if it has none
     */
    static PinnedRelease of(List<PinnedRelease> releases, Collection<JClass> classes) {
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
