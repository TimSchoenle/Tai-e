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

package pascal.taie.analysis.pta.core.solver;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Set;

/**
 * Option {@code premise-sort-own-elements}: an array store in a sort routine
 * of {@code java.util} (an IR store or one the {@code System.arraycopy}
 * model adds) writes only into the arrays that a sort routine allocated (its
 * tmp and work arrays); a store into any other array (the array being
 * sorted, or a copy that {@code copyOfRange} or {@code clone} made, which
 * already holds that array's elements) is left out. Loads stay: a load from
 * a tmp array reads what the routines stored there, all elements of the
 * sorted arrays.
 * <p>
 * Owner premise S118-P17: "java.util sort routines (Arrays.sort,
 * ComparableTimSort, TimSort, Arrays.mergeSort/legacyMergeSort,
 * ArraysParallelSortHelpers) leave in the array they sort only that array
 * own elements; their tmp/work arrays hold only elements of the array being
 * sorted." So a store into the sorted array adds none of its elements that
 * the analysis does not already have, and the tmp and work arrays keep their
 * stores, as their elements come from the routines only.
 * <p>
 * The sort routines (pinned by name, JDK classes): every method of
 * {@code java.util.ComparableTimSort}, {@code java.util.TimSort},
 * {@code java.util.ArraysParallelSortHelpers} and its nested classes, and the
 * methods {@code sort}, {@code parallelSort} (which allocates the work array
 * of the parallel helpers), {@code legacyMergeSort}, {@code mergeSort} and
 * {@code swap} of {@code java.util.Arrays}. The rule stands down with one
 * log line when one of those classes is missing, when {@code Arrays.swap}
 * is called by a method other than {@code mergeSort}, or when a method of
 * {@code Arrays} that is not a sort routine calls {@code sort} of
 * {@code TimSort} or {@code ComparableTimSort} (which take a work array).
 */
final class SortOwnElements {

    private static final Logger logger = LoggerFactory.getLogger(SortOwnElements.class);

    static final String OPTION = "premise-sort-own-elements";

    static final String ARRAYS = "java.util.Arrays";

    static final List<String> SORT_CLASSES = List.of(
            "java.util.ComparableTimSort", "java.util.TimSort", "java.util.ArraysParallelSortHelpers");

    static final Set<String> ARRAYS_METHODS = Set.of(
            "sort", "parallelSort", "legacyMergeSort", "mergeSort", "swap");

    private final Set<JMethod> routines;

    private SortOwnElements(Set<JMethod> routines) {
        this.routines = routines;
    }

    /**
     * @return the rule, or {@code null} when it stands down (logged)
     */
    static @Nullable SortOwnElements of(ClassHierarchy hierarchy) {
        JClass arrays = hierarchy.getClass(ARRAYS);
        if (arrays == null || arrays.isPhantom()) {
            logger.info("{} stands down: no class {}", OPTION, ARRAYS);
            return null;
        }
        Set<JMethod> routines = Sets.newSet();
        for (String name : SORT_CLASSES) {
            JClass c = hierarchy.getClass(name);
            if (c == null || c.isPhantom()) {
                logger.info("{} stands down: no class {}", OPTION, name);
                return null;
            }
            routines.addAll(c.getDeclaredMethods());
        }
        String nested = SORT_CLASSES.get(2) + "$";
        hierarchy.allClasses()
                .filter(c -> c.getName().startsWith(nested))
                .forEach(c -> routines.addAll(c.getDeclaredMethods()));
        for (JMethod m : arrays.getDeclaredMethods()) {
            if (ARRAYS_METHODS.contains(m.getName())) {
                routines.add(m);
            }
        }
        String mismatch = checkArraysCalls(arrays, routines);
        if (mismatch != null) {
            logger.info("{} stands down: {}", OPTION, mismatch);
            return null;
        }
        logger.info("{}: on, {} sort routines store only into the arrays they allocate",
                OPTION, routines.size());
        return new SortOwnElements(Set.copyOf(routines));
    }

    /**
     * @return why the calls in {@code Arrays} do not have the shape, else
     * {@code null}
     */
    private static @Nullable String checkArraysCalls(JClass arrays, Set<JMethod> routines) {
        for (JMethod m : arrays.getDeclaredMethods()) {
            if (m.isAbstract() || m.isNative()) {
                continue;
            }
            for (Invoke call : m.getIR().invokes(false).toList()) {
                String owner = call.getMethodRef().getDeclaringClass().getName();
                String name = call.getMethodRef().getName();
                if (owner.equals(ARRAYS) && name.equals("swap") && !m.getName().equals("mergeSort")) {
                    return m + " calls Arrays.swap";
                }
                if (name.equals("sort") && SORT_CLASSES.subList(0, 2).contains(owner)
                        && !routines.contains(m)) {
                    return m + " calls " + owner + ".sort";
                }
            }
        }
        return null;
    }

    /**
     * @return whether the stores of {@code method} are filtered: it is a
     * sort routine
     */
    boolean isRoutine(JMethod method) {
        return routines.contains(method);
    }

    /**
     * @return whether a store of a sort routine writes into {@code array}:
     * a sort routine allocated it
     */
    boolean keeps(Obj array) {
        JMethod container = array.getContainerMethod().orElse(null);
        return container != null && routines.contains(container);
    }
}
