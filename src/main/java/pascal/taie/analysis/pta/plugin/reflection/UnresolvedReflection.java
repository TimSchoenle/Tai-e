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

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.util.collection.Sets;

import java.util.Collections;
import java.util.Set;

/**
 * The calls whose result or effect depends on a class that the analysis does
 * not know, so that it misses targets of them or of what they return.
 */
public class UnresolvedReflection {

    private static final Logger logger = LoggerFactory.getLogger(UnresolvedReflection.class);

    /**
     * The key of the calls, a set of {@link Invoke}, in the result of the
     * pointer analysis; there when the analysis has finished.
     */
    public static final String KEY = UnresolvedReflection.class.getName();

    private final Set<Invoke> calls = Sets.newSet();

    private final Solver solver;

    UnresolvedReflection(Solver solver) {
        this.solver = solver;
    }

    void add(Invoke call) {
        calls.add(call);
    }

    /**
     * @return whether the call was one of them
     */
    boolean remove(Invoke call) {
        return calls.remove(call);
    }

    /**
     * Stores the calls, and logs each once, in a fixed order.
     */
    void report() {
        solver.getResult().storeResult(KEY, Collections.unmodifiableSet(calls));
        logger.info("Reflective calls on unknown classes: {}", calls.size());
        calls.stream().sorted().forEach(call ->
                logger.info("[unknown class] {} {}", name(call), call));
    }

    /**
     * An invokedynamic site has no method reference.
     */
    private static String name(Invoke call) {
        return call.isDynamic() ? "invokedynamic" : ReflectionAnalysis.getShortName(call);
    }
}
