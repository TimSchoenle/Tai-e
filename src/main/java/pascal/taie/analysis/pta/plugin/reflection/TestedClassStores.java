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
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;

import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.Function;

/**
 * Option {@code class-tests}, the stores: a field gets from a {@code Class}
 * variable only the classes that pass the tests that stand before the store
 * on every path to it ({@link ClassTests}). What else is stored into the
 * field keeps its flow.
 */
public final class TestedClassStores {

    public static final String OPTION = ClassTests.OPTION;

    private static final Logger logger = LoggerFactory.getLogger(TestedClassStores.class);

    private final ClassTests classTests = new ClassTests();

    private final PointsToSetFactory ptsFactory;

    private final Function<Obj, CSObj> withoutContext;

    private final HeapModel heapModel;

    private final Map<StoreField, Optional<Transfer>> transfers = Maps.newMap();

    public TestedClassStores(PointsToSetFactory ptsFactory, Function<Obj, CSObj> withoutContext,
                             HeapModel heapModel) {
        this.ptsFactory = ptsFactory;
        this.withoutContext = withoutContext;
        this.heapModel = heapModel;
    }

    /**
     * @return the filter of the classes that pass the tests before
     * {@code store}, or {@code null} when there is none
     */
    public @Nullable Transfer transferOf(StoreField store) {
        if (!ClassTests.isClass(store.getRValue())) {
            return null;
        }
        return transfers.computeIfAbsent(store, this::compute).orElse(null);
    }

    private Optional<Transfer> compute(StoreField store) {
        Var value = store.getRValue();
        Set<String> tests = classTests.passedBefore(value.getMethod().getIR(), store, value);
        if (tests.isEmpty()) {
            return Optional.empty();
        }
        logger.info("{}: {} in {} stores only classes with {}", OPTION, store, value.getMethod(), tests);
        CSObj unknown = tests.contains(ClassTests.IS_ANNOTATION)
                ? withoutContext.apply(MetaObjHelper.getUnknownAnnotation(heapModel, value.getType()))
                : null;
        return Optional.of(new Filter(tests, ptsFactory, unknown));
    }

    /**
     * Hands on the classes that pass the tests, and every object that stands
     * for no single known class; the unknown class and a class that is not
     * in the world as {@code unknown}, if that is not null.
     */
    private record Filter(Set<String> tests, PointsToSetFactory ptsFactory, @Nullable CSObj unknown)
            implements Transfer {

        @Override
        public PointsToSet apply(PointerFlowEdge edge, PointsToSet input) {
            PointsToSet result = ptsFactory.make();
            for (CSObj obj : input) {
                Type type = ClassNames.CLASS.equals(obj.getObject().getType().getName())
                        ? CSObjs.toType(obj) : null;
                if (type == null || ClassTests.admits(tests, type)) {
                    boolean isUnknown = MetaObjHelper.isUnknown(obj) || type != null && ClassTests.isMissing(type);
                    result.addObject(unknown != null && isUnknown ? unknown : obj);
                }
            }
            return result;
        }
    }
}
