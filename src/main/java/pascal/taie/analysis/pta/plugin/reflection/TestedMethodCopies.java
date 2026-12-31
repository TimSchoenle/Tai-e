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
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.util.Map;
import java.util.Optional;

/**
 * Option {@code reflection-tested-copies}: a copy of a {@code Method}
 * variable that every path reaches only after a test of the method passed
 * hands on only the methods that pass it.
 * <pre>
 * for (Method m : type.getMethods()) {
 *     if (m.getName().equals("setFilter")) {
 *         setter = m;                          // only methods named setFilter
 *     }
 * }
 * </pre>
 * The tests and their reading from the bytecode are those of
 * {@link TestedMethods} ({@link TestedMethods#testsBeforeCopy}): the method
 * copied is the one tested, so a method object whose class file fails the
 * test is not the value of any real copy here. An object that stands for no
 * single known method passes. Nothing is read from a field, so what later
 * holds the copied variable (a static field, say) keeps every other value
 * that any other statement, reflection or Unsafe gives it.
 * <p>
 * Premise: that of option {@code reflection-tested-methods}, which this
 * option needs (no code of the client or its libraries overwrites the
 * private fields of the classes of java.base: the name a {@code Method}
 * holds). Two copies between the same variables can have different tests, so
 * it needs {@code pfg-transfer-union} too.
 */
public final class TestedMethodCopies {

    public static final String OPTION = "reflection-tested-copies";

    private static final Logger logger = LoggerFactory.getLogger(TestedMethodCopies.class);

    private final PointsToSetFactory ptsFactory;

    private final Map<Copy, Optional<Transfer>> transfers = Maps.newMap();

    public TestedMethodCopies(PointsToSetFactory ptsFactory) {
        this.ptsFactory = ptsFactory;
    }

    /**
     * @return the filter of the methods that pass the tests before
     * {@code copy}, or {@code null} when it has none (the copy hands on
     * everything)
     */
    public @Nullable Transfer transferOf(Copy copy) {
        if (!TestedMethods.isMethod(copy.getRValue())) {
            return null;
        }
        return transfers.computeIfAbsent(copy, this::compute).orElse(null);
    }

    private Optional<Transfer> compute(Copy copy) {
        TestedMethods.Tests tests = TestedMethods.testsBeforeCopy(copy);
        if (tests == null) {
            return Optional.empty();
        }
        logger.info("{}: {} in {} hands on only methods with {}", OPTION, copy,
                copy.getRValue().getMethod(), tests);
        return Optional.of(new Filter(tests, ptsFactory));
    }

    /**
     * Hands on the methods that pass the tests, and every object that stands
     * for no single known method.
     */
    record Filter(TestedMethods.Tests tests, PointsToSetFactory ptsFactory) implements Transfer {

        @Override
        public PointsToSet apply(PointerFlowEdge edge, PointsToSet input) {
            return passing(tests, ptsFactory, input);
        }
    }

    /**
     * @return the methods of {@code input} that pass {@code tests}, and every
     * object that stands for no single known method
     */
    static PointsToSet passing(TestedMethods.Tests tests, PointsToSetFactory ptsFactory, PointsToSet input) {
        PointsToSet result = ptsFactory.make();
        for (CSObj obj : input) {
            JMethod method = TestedMethods.isMethod(obj) ? CSObjs.toMethod(obj) : null;
            if (method == null || tests.admits(method)) {
                result.addObject(obj);
            }
        }
        return result;
    }
}
