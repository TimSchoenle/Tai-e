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
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.Function;

/**
 * Option {@code class-tests}, the filters: a field and a parameter get from
 * a {@code Class} variable only the classes that pass the tests that stand
 * before the store or the call on every path to it ({@link ClassTests}), and
 * a lookup of members or {@code newInstance()} is asked only of these.
 * What else is stored into the field or given to the parameter keeps its
 * flow.
 */
public final class TestedClasses {

    public static final String OPTION = ClassTests.OPTION;

    public static final String KINDS_OPTION = ClassTests.KINDS_OPTION;

    /**
     * The kind of the decisions: one for each argument, receiver or store
     * that is filtered, if {@link #KINDS_OPTION} is on.
     */
    static final String KIND = "class-test";

    private static final Logger logger = LoggerFactory.getLogger(TestedClasses.class);

    private final ClassTests classTests;

    /**
     * The places filtered so far, or {@code null} if they are not told.
     */
    private final @Nullable Set<Decisions.Decision> decisions;

    private final PointsToSetFactory ptsFactory;

    private final Function<Obj, CSObj> withoutContext;

    private final HeapModel heapModel;

    private final Map<StoreField, Optional<Transfer>> transfers = Maps.newMap();

    private final Map<Invoke, Optional<@Nullable Transfer[]>> arguments = Maps.newMap();

    private final Map<Invoke, Optional<Filter>> receivers = Maps.newMap();

    public TestedClasses(PointsToSetFactory ptsFactory, Function<Obj, CSObj> withoutContext,
                         HeapModel heapModel, boolean withKinds) {
        this.classTests = new ClassTests(withKinds);
        this.decisions = withKinds ? Sets.newLinkedSet() : null;
        this.ptsFactory = ptsFactory;
        this.withoutContext = withoutContext;
        this.heapModel = heapModel;
    }

    /**
     * @return the places filtered so far, or {@code null} if they are not
     * told
     */
    @Nullable Set<Decisions.Decision> decisions() {
        return decisions;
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

    /**
     * @return the filters of the arguments of {@code call} ({@code null}
     * where an argument has none), or {@code null} if no argument has one
     */
    public @Nullable Transfer @Nullable [] of(Invoke call) {
        if (call.getInvokeExp().getArgs().stream().noneMatch(ClassTests::isClass)) {
            return null;
        }
        return arguments.computeIfAbsent(call, c -> Optional.ofNullable(compute(c))).orElse(null);
    }

    /**
     * @param classObjs objects of the receiver of {@code call}
     * @return those of them with which control can come to {@code call}, an
     * instance call on a {@code Class} variable
     */
    public PointsToSet receiversOf(Invoke call, PointsToSet classObjs) {
        return receivers.computeIfAbsent(call,
                        c -> filterOf(c, ((InvokeInstanceExp) c.getInvokeExp()).getBase()))
                .map(filter -> filter.of(classObjs)).orElse(classObjs);
    }

    private @Nullable Transfer @Nullable [] compute(Invoke call) {
        List<Var> args = call.getInvokeExp().getArgs();
        Transfer[] filters = null;
        for (int i = 0; i < args.size(); ++i) {
            Transfer filter = ClassTests.isClass(args.get(i)) ? filterOf(call, args.get(i)).orElse(null) : null;
            if (filter != null) {
                filters = filters == null ? new Transfer[args.size()] : filters;
                filters[i] = filter;
            }
        }
        return filters;
    }

    private Optional<Transfer> compute(StoreField store) {
        return filterOf(store, store.getRValue()).map(filter -> filter);
    }

    private Optional<Filter> filterOf(Stmt use, Var value) {
        Set<ClassTest> tests = classTests.passedBefore(value.getMethod().getIR(), use, value);
        if (tests.isEmpty()) {
            return Optional.empty();
        }
        logger.info("{}: {} in {} hands on only classes of {} with {}", OPTION, use, value.getMethod(), value, tests);
        if (decisions != null) {
            String what = "variable " + value.getIndex() + " passed " + tests;
            decisions.add(use instanceof Invoke call ? new Decisions.Decision(KIND, call, null, what)
                    : new Decisions.Decision(KIND, null, null,
                            "store " + use.getIndex() + " in " + value.getMethod() + ": " + what));
        }
        CSObj unknown = tests.contains(ClassTest.ANNOTATION)
                ? withoutContext.apply(MetaObjHelper.getUnknownAnnotation(heapModel, value.getType()))
                : null;
        return Optional.of(new Filter(tests, ptsFactory, unknown, Maps.newMap()));
    }

    /**
     * Hands on the classes that pass the tests, and every object that stands
     * for no single known class; the unknown class and a class that is not
     * in the world as {@code unknown}, if that is not null.
     */
    private record Filter(Set<ClassTest> tests, PointsToSetFactory ptsFactory, @Nullable CSObj unknown,
                          Map<Type, Boolean> known) implements Transfer {

        @Override
        public PointsToSet apply(PointerFlowEdge edge, PointsToSet input) {
            return of(input);
        }

        private PointsToSet of(PointsToSet input) {
            PointsToSet result = ptsFactory.make();
            for (CSObj obj : input) {
                Type type = ClassNames.CLASS.equals(obj.getObject().getType().getName())
                        ? CSObjs.toTypeOrArray(obj) : null; // no test tells two arrays of references apart
                if (type == null || known.computeIfAbsent(type,
                        t -> tests.stream().allMatch(test -> test.mayPass(t)))) {
                    boolean isUnknown = MetaObjHelper.isUnknown(obj) || type != null && ClassTest.isMissing(type);
                    result.addObject(unknown != null && isUnknown ? unknown : obj);
                }
            }
            return result;
        }
    }
}
