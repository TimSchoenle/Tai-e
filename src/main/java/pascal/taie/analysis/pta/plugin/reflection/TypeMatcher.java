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
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.RValue;
import pascal.taie.ir.exp.StaticFieldAccess;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;

import java.util.List;
import java.util.Map;
import java.util.Optional;

/**
 * Rules out reflective targets that a reflective call can never run. This
 * class supports the following reflection APIs:
 * <ul>
 *     <li>Class.newInstance()</li>
 *     <li>Constructor.newInstance(Object[])</li>
 *     <li>Method.invoke(Object,Object[])</li>
 * </ul>
 * Each rule is a check the JVM makes before it calls the target:
 * <ul>
 *     <li>the number of arguments, when an intra-procedural look at the
 *     call's argument array finds it: {@code Method.invoke} and
 *     {@code Constructor.newInstance} refuse an argument array of another
 *     length;</li>
 *     <li>the type of each argument, when {@link ArgumentSlots} finds what
 *     each element holds: both refuse an argument the parameter type does
 *     not admit after unboxing, and {@code null} for a primitive
 *     parameter;</li>
 *     <li>a constructor of an abstract class: {@code newInstance} throws
 *     {@code InstantiationException}.</li>
 * </ul>
 * Three options (off by default) let it see more of the code:
 * {@code reflection-box-arguments} (see {@link ArgumentSlots#of}),
 * {@code reflection-empty-arrays} ({@link EmptyArrays}) and
 * {@code reflection-tested-constructors} ({@link TestedConstructors}).
 * A fourth, {@code reflection-tested-methods}, drops the methods that fail
 * a test made before the call ({@link TestedMethods}).
 * With {@code reflection-bounce-arguments}, the first two rules are also
 * asked of the call of {@code MethodUtil.invoke} whose arguments a
 * {@code Method.invoke} hands on ({@link BounceArguments}).
 * <p>
 * A cast of the result runs only after the target has returned, so it
 * cannot rule out a target that runs; nor can the declared type of a
 * stored argument whose value may be {@code null} or of a subtype. The
 * upstream matcher used both and dropped such targets (px/s115-rmp).
 */
class TypeMatcher {

    /** The count of an argument array the look cannot find. */
    static final int UNKNOWN = -1;

    private final TypeSystem typeSystem;

    private final Map<Invoke, Integer> argCounts = Maps.newMap();

    private final Map<Invoke, Optional<ArgumentSlots>> argSlots = Maps.newMap();

    private final boolean boxes;

    /** By call the rule that tells its number of arguments, for calls that refused a target. */
    private final Map<Invoke, String> countRules = Maps.newMap();

    private final @Nullable EmptyArrays emptyArrays;

    private final @Nullable TestedConstructors testedConstructors;

    private final @Nullable TestedMethods testedMethods;

    TypeMatcher(TypeSystem typeSystem, boolean boxes, @Nullable EmptyArrays emptyArrays,
                @Nullable TestedConstructors testedConstructors,
                @Nullable TestedMethods testedMethods) {
        this.typeSystem = typeSystem;
        this.boxes = boxes;
        this.emptyArrays = emptyArrays;
        this.testedConstructors = testedConstructors;
        this.testedMethods = testedMethods;
    }

    /**
     * @return whether {@code target} cannot be the target of reflective
     * call {@code invoke} ({@link #refusal})
     */
    boolean isUnmatched(Invoke invoke, JMethod target) {
        return refusal(invoke, target) != null;
    }

    /**
     * @return why {@code target} cannot be the target of reflective
     * call {@code invoke}, by the name of the rule ({@link LeftOut}): the
     * call passes a known number of arguments that
     * differs from the target's parameter count, an argument the target's
     * parameter does not admit, {@code target} constructs an abstract
     * class, or fails a test that the method called has passed;
     * {@code null} if it can be
     */
    @Nullable String refusal(Invoke invoke, JMethod target) {
        if (target.isConstructor() && target.getDeclaringClass().isAbstract()) {
            return LeftOut.ABSTRACT_CLASS;
        }
        if (testedConstructors != null && target.isConstructor()) {
            List<String> tested = testedConstructors.paramTypes(invoke);
            if (tested != null && !tested.equals(
                    target.getParamTypes().stream().map(Type::getName).toList())) {
                return "reflection-tested-constructors";
            }
        }
        if (testedMethods != null && testedMethods.refuses(invoke, target)) {
            return testedMethods.optionOf(invoke);
        }
        return argumentRefusal(invoke, target);
    }

    /**
     * @return whether the argument array that {@code invoke} passes (a call
     * of this matcher or of {@code MethodUtil.invoke}) has another length
     * than {@code target} has parameters, or an element that a parameter
     * does not admit
     */
    boolean refusesArguments(Invoke invoke, JMethod target) {
        return argumentRefusal(invoke, target) != null;
    }

    private @Nullable String argumentRefusal(Invoke invoke, JMethod target) {
        int count = getArgCount(invoke);
        if (count == UNKNOWN) {
            return null;
        }
        if (count != target.getParamCount()) {
            return countRules.computeIfAbsent(invoke, this::countRule);
        }
        ArgumentSlots slots = getArgSlots(invoke);
        if (slots != null && slots.size() == count) {
            for (int i = 0; i < count; ++i) {
                Type type = target.getParamType(i);
                if (!slots.admits(i, type, typeSystem)) {
                    return slots.isRefusedAsBox(i, type, typeSystem)
                            ? "reflection-box-arguments" : LeftOut.ARGUMENT_TYPE;
                }
            }
        }
        return null;
    }

    /**
     * @return the rule by which the number of arguments of {@code invoke} is
     * known: the option of the empty arrays if it is not known without them
     */
    private String countRule(Invoke invoke) {
        return emptyArrays != null && invoke.getInvokeExp().getArgCount() > 0
                && arrayLength(invoke.getContainer().getIR(), getArgsVar(invoke), null) == UNKNOWN
                ? "reflection-empty-arrays" : LeftOut.ARGUMENT_COUNT;
    }

    private @Nullable ArgumentSlots getArgSlots(Invoke invoke) {
        return argSlots.computeIfAbsent(invoke, call -> call.getInvokeExp().getArgCount() == 0
                ? Optional.empty()
                : Optional.ofNullable(ArgumentSlots.of(call, getArgsVar(call), boxes))).orElse(null);
    }

    /**
     * The last argument of {@code Constructor.newInstance(Object[])},
     * {@code Method.invoke(Object, Object[])} and
     * {@code MethodUtil.invoke(Method, Object, Object[])}.
     */
    private static Var getArgsVar(Invoke invoke) {
        return invoke.getInvokeExp().getArg(invoke.getInvokeExp().getArgCount() - 1);
    }

    /**
     * @return whether the number of arguments {@code invoke} passes is known.
     */
    boolean hasTypeInfo(Invoke invoke) {
        return getArgCount(invoke) != UNKNOWN;
    }

    private int getArgCount(Invoke invoke) {
        return argCounts.computeIfAbsent(invoke, this::computeArgCount);
    }

    /**
     * Computes the number of arguments of reflective call {@code invoke}:
     * none for {@code Class.newInstance()} and for a {@code null} argument
     * array; else the length of the array when the array variable has
     * exactly one definition in the whole method, is neither a parameter nor
     * {@code this}, and that definition is {@code new T[c]} with a constant
     * {@code c} or a {@code null}. Every array the variable can hold then has
     * that length, on every path and in every loop iteration. A
     * {@code Catch} defines a variable without being a DefinitionStmt; the
     * scan cannot miss one here, as a caught value is a Throwable and never
     * an argument array.
     */
    private int computeArgCount(Invoke invoke) {
        if (invoke.getInvokeExp().getArgCount() == 0) {
            // no argument, it means that invoke calls Class.newInstance()
            return 0;
        }
        Var args = getArgsVar(invoke);
        if (args.isConst() && args.getConstValue() instanceof NullLiteral) {
            // a null argument array: no argument is given
            return 0;
        }
        return arrayLength(invoke.getContainer().getIR(), args);
    }

    /**
     * @return the length of every array that {@code args}, a variable of
     * {@code ir}, can hold ({@code null} counts as length 0), or
     * {@link #UNKNOWN}
     */
    int arrayLength(IR ir, Var args) {
        return arrayLength(ir, args, emptyArrays);
    }

    private static int arrayLength(IR ir, Var args, @Nullable EmptyArrays emptyArrays) {
        if (args.isConst() && args.getConstValue() instanceof NullLiteral) {
            return 0;
        }
        if (ir.isParam(args) || args.equals(ir.getThis())) {
            // the value on entry reaches the call too
            return UNKNOWN;
        }
        DefinitionStmt<?, ?> argDef = null;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof DefinitionStmt<?, ?> defStmt
                    && args.equals(defStmt.getLValue())) {
                if (argDef != null) {
                    // several definitions of args, give up
                    return UNKNOWN;
                }
                argDef = defStmt;
            }
        }
        return argDef == null ? UNKNOWN : getArrayLength(argDef.getRValue(), emptyArrays);
    }

    /**
     * Given a {@link RValue}, computes the length of the array it corresponds to.
     * @return the array length, or {@link #UNKNOWN} if {@code rValue} does not
     * correspond to an analyzable array.
     */
    private static int getArrayLength(RValue rValue, @Nullable EmptyArrays emptyArrays) {
        if (rValue instanceof NewArray newArray) {
            Var length = newArray.getLength();
            if (length.isConst()
                    && length.getConstValue() instanceof IntLiteral intLiteral
                    && intLiteral.getValue() >= 0) {
                // args = new Object[const];
                return intLiteral.getValue();
            }
        }
        if (emptyArrays != null && rValue instanceof StaticFieldAccess access
                && emptyArrays.holdsEmptyArray(access)) {
            // args = T.EMPTY;
            return 0;
        }
        if (rValue instanceof NullLiteral) {
            // args = null;
            return 0;
        }
        if (rValue instanceof CastExp castExp
                && castExp.getValue().isConst()
                && castExp.getValue().getConstValue() instanceof NullLiteral) {
            // args = (Object[]) null;
            return 0;
        }
        return UNKNOWN;
    }
}
