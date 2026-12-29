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

package pascal.taie.analysis.pta.plugin.util;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.ir.stmt.Invoke;

import java.util.Collection;
import java.util.LinkedHashSet;
import java.util.Set;

/**
 * What plugins decided against or stated without a trace in the finished
 * graph: a target held back, a member not returned, a premise used. A plugin
 * adds its decisions when the analysis has finished; they stand in the result
 * under {@link #KEY}, absent when no plugin added any. A plugin that ran and
 * decided nothing adds one of a kind and the answer {@code none}, so that
 * "nothing" and "did not run" differ.
 */
public final class Decisions {

    public static final String KEY = Decisions.class.getName();

    /**
     * A decision.
     *
     * @param place   the call it is about, or {@code null}
     * @param context the context of the call it holds in, or {@code null}
     *                if it holds in all
     */
    public record Decision(String kind, @Nullable Invoke place, @Nullable Context context, String answer) {

        public static Decision none(String kind) {
            return new Decision(kind, null, null, "none");
        }
    }

    private Decisions() {
    }

    /**
     * Adds {@code some} to the result, or "none" of {@code kind} if there
     * are none.
     */
    public static void add(PointerAnalysisResult result, String kind, Collection<Decision> some) {
        if (!result.hasResult(KEY)) {
            result.storeResult(KEY, new LinkedHashSet<Decision>());
        }
        Set<Decision> all = result.getResult(KEY);
        if (some.isEmpty()) {
            all.add(Decision.none(kind));
        } else {
            all.addAll(some);
        }
    }
}
