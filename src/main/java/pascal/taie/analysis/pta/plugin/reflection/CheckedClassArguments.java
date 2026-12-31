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
import pascal.taie.analysis.pta.core.heap.MergedArrayClasses;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.pts.PointsToSetFactory;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;

import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.Function;

/**
 * Option {@code class-checker-arguments}: a {@code Class} variable that every
 * path to a call reaches only after a checker returned for it hands on only
 * the classes the checker lets pass.
 * <pre>
 * Class&lt;?&gt; category = categories.next();
 * checkClassAllowed(category);           // returns for five classes only
 * categoryMap.put(category, registry);   // so this gets no other
 * </pre>
 * A checker is a method {@link ClassCheckers} proves one, called exactly (a
 * static or a private method). The checker's own argument keeps everything.
 * From the call of the checker to the filtered call the statements follow
 * each other, no jump or handler enters between them, and none assigns the
 * variable: so the value handed on is the one that was checked.
 * <p>
 * A {@code Class} object that names no class, or only a bound of it, can be
 * each of the classes the checker lets pass, so it is replaced by all of them
 * and never dropped. The literal that {@code getClass()} gives for an object
 * known by its declared type only (a parameter of an entry point) stands for
 * the subtypes too, so a literal becomes the passing classes that are
 * subtypes of it, itself included (for a real literal that is coarser than
 * needed); one without any is not the value of any real argument here. A
 * literal of a class that is not in the world has unknown subtypes and is
 * taken for an unknown class. No premise: the check is an identity comparison of a
 * local variable. A pair of variables can have a filtered and an unfiltered
 * flow, so the option needs {@code pfg-transfer-union}; a taint object on a
 * {@code Class} variable would be taken for an unknown class, so it is
 * refused with taint analysis.
 */
public final class CheckedClassArguments {

    public static final String OPTION = "class-checker-arguments";

    private static final Logger logger = LoggerFactory.getLogger(CheckedClassArguments.class);

    private final ClassCheckers checkers = new ClassCheckers();

    private final PointsToSetFactory ptsFactory;

    private final TypeSystem typeSystem;

    private final Function<ClassLiteral, CSObj> classObjects;

    private final Map<Invoke, Optional<@Nullable Transfer[]>> filters = Maps.newMap();

    /**
     * @param classObjects gives the object of a class literal
     */
    public CheckedClassArguments(PointsToSetFactory ptsFactory, TypeSystem typeSystem,
                                 Function<ClassLiteral, CSObj> classObjects) {
        this.ptsFactory = ptsFactory;
        this.typeSystem = typeSystem;
        this.classObjects = classObjects;
    }

    /**
     * @return the filters of the arguments of {@code call} ({@code null}
     * where an argument has none), or {@code null} if no argument has one
     */
    public @Nullable Transfer @Nullable [] of(Invoke call) {
        if (call.getInvokeExp().getArgs().stream().noneMatch(CheckedClassArguments::isClass)) {
            return null;
        }
        return filters.computeIfAbsent(call, c -> Optional.ofNullable(compute(c))).orElse(null);
    }

    private @Nullable Transfer @Nullable [] compute(Invoke call) {
        List<Var> args = call.getInvokeExp().getArgs();
        Transfer[] result = null;
        for (int i = 0; i < args.size(); ++i) {
            Set<ClassLiteral> passed = isClass(args.get(i)) ? checkedBefore(call, args.get(i)) : null;
            if (passed != null) {
                logger.info("{}: argument {} of {} in {} is one of {}", OPTION, i, call,
                        call.getContainer(), passed);
                result = result == null ? new Transfer[args.size()] : result;
                Map<ClassLiteral, CSObj> objects = Maps.newLinkedHashMap();
                passed.forEach(literal -> objects.put(literal, classObjects.apply(literal)));
                result[i] = new Filter(objects, typeSystem, ptsFactory);
            }
        }
        return result;
    }

    private static boolean isClass(Var value) {
        return ClassNames.CLASS.equals(value.getType().getName());
    }

    /**
     * @return the literals of the last checker that returned for
     * {@code value} in the run of statements before {@code use}, or
     * {@code null} when there is none
     */
    private @Nullable Set<ClassLiteral> checkedBefore(Invoke use, Var value) {
        IR ir = use.getContainer().getIR();
        for (int i = use.getIndex() - 1; i >= 0; --i) {
            Stmt before = ir.getStmt(i);
            // a catch: a handler starts here, also one that the exception
            // table of the IR does not show (see ClassCheckers)
            if (before instanceof Catch || before.getDef().filter(value::equals).isPresent()) {
                return null;
            }
            Set<ClassLiteral> literals = before instanceof Invoke call ? passedBy(call, value) : null;
            if (literals != null) {
                return ArgumentSlots.isEnteredBetween(ir, i, use.getIndex()) ? null : literals;
            }
        }
        return null;
    }

    private @Nullable Set<ClassLiteral> passedBy(Invoke call, Var value) {
        if (call.isDynamic()) {
            return null;
        }
        InvokeExp exp = call.getInvokeExp();
        int index = exp.getArgs().indexOf(value);
        if (index < 0) {
            return null;
        }
        JMethod callee = call.getMethodRef().resolveNullable();
        boolean exact = callee != null && exp.getArgCount() == callee.getParamCount()
                && (callee.isPrivate() || callee.isStatic());
        return exact ? checkers.literalsOf(callee, index) : null;
    }

    private static boolean isKnown(Type type) {
        Type element = type instanceof ArrayType array ? array.baseType() : type;
        return !(element instanceof ClassType classType)
                || classType.getJClass() != null && !classType.getJClass().isPhantom();
    }

    private record Filter(Map<ClassLiteral, CSObj> passed, TypeSystem typeSystem,
                          PointsToSetFactory ptsFactory) implements Transfer {

        @Override
        public PointsToSet apply(PointerFlowEdge edge, PointsToSet input) {
            PointsToSet result = ptsFactory.make();
            for (CSObj obj : input) {
                if (!ClassNames.CLASS.equals(obj.getObject().getType().getName())) {
                    result.addObject(obj); // the null object: no class
                } else if (MergedArrayClasses.isMerged(obj.getObject())) {
                    // only an array class can be below the class of an array
                    passed.forEach((passing, passingObj) -> {
                        if (passing.getTypeValue() instanceof ArrayType) {
                            MergedArrayClasses.tellUnread(CheckedClassArguments.class);
                            result.addObject(passingObj);
                        }
                    });
                } else if (obj.getObject().getAllocation() instanceof ClassLiteral literal
                        && isKnown(literal.getTypeValue())) {
                    passed.forEach((passing, passingObj) -> {
                        if (typeSystem.isSubtype(literal.getTypeValue(), passing.getTypeValue())) {
                            result.addObject(passingObj);
                        }
                    });
                } else {
                    passed.values().forEach(result::addObject);
                }
            }
            return result;
        }
    }
}
