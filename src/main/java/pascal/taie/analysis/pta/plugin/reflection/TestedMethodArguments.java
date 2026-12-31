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
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.util.collection.Maps;

import java.util.List;
import java.util.Map;
import java.util.Optional;

/**
 * Option {@code reflection-tested-arguments}: a {@code Method} variable that
 * every path to a call reaches only after a test of the method passed hands
 * on, as an argument of that call, only the methods that pass it.
 * <pre>
 * for (Method m : type.getMethods()) {
 *     Key key = m.getAnnotation(Key.class);
 *     if (key != null) {
 *         Object value = invoke(m, target);    // only methods with a Key
 *     }
 * }
 * </pre>
 * The tests and their reading from the bytecode are those of
 * {@link TestedMethods} ({@link TestedMethods#testsBeforeUse}): the method
 * handed on is the one tested. An object that stands for no single known
 * method passes. A test in another method, by a stream filter or before the
 * method was put into a list is not read: such an argument keeps everything.
 * <p>
 * Premise: that of option {@code reflection-tested-methods}, which this
 * option needs. A pair of variables can have a filtered and an unfiltered
 * flow, so it needs {@code pfg-transfer-union} too.
 */
public final class TestedMethodArguments {

    public static final String OPTION = "reflection-tested-arguments";

    private static final Logger logger = LoggerFactory.getLogger(TestedMethodArguments.class);

    private final PointsToSetFactory ptsFactory;

    private final Map<Invoke, Optional<@Nullable Transfer[]>> filters = Maps.newMap();

    public TestedMethodArguments(PointsToSetFactory ptsFactory) {
        this.ptsFactory = ptsFactory;
    }

    /**
     * @return the filters of the arguments of {@code call} ({@code null}
     * where an argument has none), or {@code null} if no argument has one
     */
    public @Nullable Transfer @Nullable [] of(Invoke call) {
        if (call.isDynamic() || call.getInvokeExp().getArgs().stream().noneMatch(TestedMethods::isMethod)) {
            return null;
        }
        return filters.computeIfAbsent(call, c -> Optional.ofNullable(compute(c))).orElse(null);
    }

    private @Nullable Transfer @Nullable [] compute(Invoke call) {
        List<Var> args = call.getInvokeExp().getArgs();
        Transfer[] result = null;
        for (int i = 0; i < args.size(); ++i) {
            TestedMethods.Tests tests = TestedMethods.isMethod(args.get(i))
                    ? TestedMethods.testsBeforeUse(call, args.get(i)) : null;
            if (tests != null) {
                logger.info("{}: argument {} of {} in {} hands on only methods with {}",
                        OPTION, i, call, call.getContainer(), tests);
                result = result == null ? new Transfer[args.size()] : result;
                result[i] = new Filter(tests, ptsFactory);
            }
        }
        return result;
    }

    /**
     * The filter of an argument: that of a copy, as a class of its own, so
     * that a flow names the option by which it is narrowed.
     */
    record Filter(TestedMethods.Tests tests, PointsToSetFactory ptsFactory) implements Transfer {

        @Override
        public PointsToSet apply(PointerFlowEdge edge, PointsToSet input) {
            return TestedMethodCopies.passing(tests, ptsFactory, input);
        }
    }
}
