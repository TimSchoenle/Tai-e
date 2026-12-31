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
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Literal;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.exp.InvokeStatic;
import pascal.taie.ir.proginfo.ExceptionEntry;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.JumpStmt;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

/**
 * What each element of the argument array of one reflective call holds
 * when the call runs, found by an intra-procedural look at the code that
 * builds the array, and which parameter types those elements rule out.
 * <p>
 * The look succeeds only for the shape javac emits for
 * {@code m.invoke(r, a, b)} and {@code new Object[]{a, b}}: the array
 * variable has exactly one definition {@code new T[c]} with a constant
 * {@code c}, every other use of the variable is the base of an array store
 * (it is never copied, passed or stored, so no other code can reach the
 * array), it is used once by the call, and no jump or exception handler
 * targets a statement after the definition up to the call. Every path to
 * the call then runs the definition and each statement after it in order,
 * so the array the call gets is the one that definition created, and its
 * element {@code i} is the value of the last store to the constant index
 * {@code i} in that straight run, or {@code null} without one.
 * <p>
 * What an element rules out depends only on the code, never on points-to
 * sets: values the analysis does not model (the box of a primitive that
 * reflection returns, an object a native method makes) would be missing
 * from a points-to set, and ruling a target out on that absence would drop
 * a target the JVM runs.
 */
final class ArgumentSlots {

    /** The classes whose objects {@code invoke} unboxes into a primitive parameter. */
    private static final Set<String> BOXES = Set.of(
            ClassNames.BOOLEAN, ClassNames.BYTE, ClassNames.SHORT, ClassNames.CHARACTER,
            ClassNames.INTEGER, ClassNames.LONG, ClassNames.FLOAT, ClassNames.DOUBLE);

    /** The classes that are supertypes of a box class. */
    private static final Set<String> BOX_SUPERCLASSES = Set.of(
            ClassNames.OBJECT, "java.lang.Number");

    private static final String LAMBDA_META_FACTORY = "java.lang.invoke.LambdaMetafactory";

    private final List<Slot> slots;

    /** The value last stored into each element; {@code null} without a store. */
    private final @Nullable Var[] stored;

    private ArgumentSlots(List<Slot> slots, @Nullable Var[] stored) {
        this.slots = slots;
        this.stored = stored;
    }

    /**
     * @return the elements of argument array {@code args} of {@code call},
     * or {@code null} when the look does not find each of them
     */
    static @Nullable ArgumentSlots of(Invoke call, Var args) {
        return of(call, args, false);
    }

    /**
     * @param boxes whether an element that {@code valueOf} of a box class
     *              makes of a primitive value is an object of exactly that
     *              class, never {@code null} (option
     *              {@code reflection-box-arguments}), as its specification
     *              says; else it is {@code null} or such an object.
     *              Premise: no code of the client or its libraries
     *              overwrites private fields of java.base, nor the elements
     *              of arrays that java.base keeps privately
     *              ({@code IntegerCache.cache}), which valueOf returns
     */
    static @Nullable ArgumentSlots of(Invoke call, Var args, boolean boxes) {
        IR ir = call.getContainer().getIR();
        if (args.isConst() || ir.isParam(args) || args.equals(ir.getThis())) {
            return null;
        }
        New def = null;
        NewArray newArray = null;
        int stores = 0;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt.getDef().filter(args::equals).isPresent()) {
                if (def != null || !(stmt instanceof New newStmt)
                        || !(newStmt.getRValue() instanceof NewArray array)) {
                    return null;
                }
                def = newStmt;
                newArray = array;
            } else if (stmt.getUses().contains(args)) {
                if (!isAllowedUse(stmt, call, args)) {
                    return null;
                }
                if (stmt != call) {
                    ++stores;
                }
            }
        }
        if (def == null || newArray == null) {
            return null;
        }
        int length = constantInt(newArray.getLength());
        int from = def.getIndex();
        int to = call.getIndex();
        if (length < 0 || from >= to || isEnteredBetween(ir, from, to)) {
            return null;
        }
        Var[] stored = new Var[length];
        List<Stmt> stmts = ir.getStmts();
        int runStores = 0;
        for (int i = from + 1; i < to; ++i) {
            if (stmts.get(i) instanceof StoreArray store
                    && store.getArrayAccess().getBase().equals(args)) {
                int index = constantInt(store.getArrayAccess().getIndex());
                if (index < 0 || index >= length) {
                    return null;
                }
                stored[index] = store.getRValue();
                ++runStores;
            }
        }
        if (runStores != stores) {
            // a store outside the run: not needed for the proof, but no
            // javac shape has one, so give up rather than rely on the run
            return null;
        }
        Slot[] slots = new Slot[length];
        for (int i = 0; i < length; ++i) {
            slots[i] = stored[i] == null ? NullSlot.INSTANCE
                    : slotOf(ir, stored[i], boxes);
        }
        return new ArgumentSlots(List.of(slots), stored);
    }

    /**
     * The types whose class objects the elements of {@code array} are when
     * {@code call} runs, known only if each element is a class constant.
     * (The TYPE fields of the box classes are not taken: they are public.)
     *
     * @return the names of the types, or {@code null} when not known
     */
    static @Nullable List<String> classNames(Invoke call, Var array) {
        ArgumentSlots slots = of(call, array);
        if (slots == null) {
            return null;
        }
        List<String> names = new ArrayList<>();
        for (Var element : slots.stored) {
            if (element == null || !element.isConst()
                    || !(element.getConstValue() instanceof ClassLiteral literal)) {
                return null;
            }
            names.add(literal.getTypeValue().getName());
        }
        return names;
    }

    int size() {
        return slots.size();
    }

    /**
     * @return the variable whose value the last store of the straight run
     * put into element {@code i}, or {@code null} without one (the element
     * is then {@code null})
     */
    @Nullable Var stored(int i) {
        return stored[i];
    }

    /**
     * @return whether element {@code i} can be passed to a parameter of
     * {@code paramType}: {@code invoke} and {@code newInstance} throw
     * {@code IllegalArgumentException} for an element of another type
     * before they call the target, and for {@code null} to a primitive
     * parameter.
     */
    boolean admits(int i, Type paramType, TypeSystem typeSystem) {
        return isUncertain(paramType) || slots.get(i).admits(paramType, typeSystem);
    }

    /**
     * @return whether {@code stmt}, a use of {@code args}, keeps the array
     * out of reach of other code: an array store with {@code args} as its
     * base only, or {@code call} using it once, as its argument array.
     */
    /**
     * @return whether element {@code i}, which {@code paramType} does not
     * admit, would be admitted if the call that boxes it were not known to box
     */
    boolean isRefusedAsBox(int i, Type paramType, TypeSystem typeSystem) {
        return slots.get(i) instanceof ExactSlot slot && slot.boxed()
                && new TypedSlot(slot.type()).admits(paramType, typeSystem);
    }

    private static boolean isAllowedUse(Stmt stmt, Invoke call, Var args) {
        if (stmt instanceof StoreArray store) {
            return store.getArrayAccess().getBase().equals(args)
                    && !store.getArrayAccess().getIndex().equals(args)
                    && !store.getRValue().equals(args);
        }
        if (stmt != call) {
            return false;
        }
        InvokeExp exp = call.getInvokeExp();
        int uses = exp instanceof InvokeInstanceExp instanceExp
                && instanceExp.getBase().equals(args) ? 1 : 0;
        for (Var arg : exp.getArgs()) {
            if (arg.equals(args)) {
                ++uses;
            }
        }
        return uses == 1;
    }

    /**
     * @return whether a jump or an exception handler targets a statement
     * with an index in {@code (from, to]}
     */
    static boolean isEnteredBetween(IR ir, int from, int to) {
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof JumpStmt jump) {
                for (Stmt target : jump.getTargets()) {
                    if (isBetween(target, from, to)) {
                        return true;
                    }
                }
            }
            // SwitchStmt.getTargets() leaves the default target out
            if (stmt instanceof SwitchStmt switchStmt) {
                Stmt defaultTarget = switchStmt.getDefaultTarget();
                if (defaultTarget == null || isBetween(defaultTarget, from, to)) {
                    return true;
                }
            }
        }
        for (ExceptionEntry entry : ir.getExceptionEntries()) {
            if (isBetween(entry.handler(), from, to)) {
                return true;
            }
        }
        return false;
    }

    private static boolean isBetween(Stmt stmt, int from, int to) {
        return stmt.getIndex() > from && stmt.getIndex() <= to;
    }

    /**
     * @return the value of int constant {@code var}, or {@code -1} if it is
     * not one
     */
    static int constantInt(Var var) {
        return var.isConst() && var.getConstValue() instanceof IntLiteral literal
                ? literal.getValue() : -1;
    }

    /**
     * The element a store of {@code value} leaves: {@code null} for the
     * {@code null} constant, an object of a known class for a string or
     * class constant, and, when {@code value} has exactly one definition
     * (or is a parameter with none), for a definition that cannot yield
     * {@code null} (a {@code new}, a lambda meta factory call). Else a
     * value or {@code null} of the type the bytecode declares for it (a
     * parameter, a field load, a call result), or of any type. The type
     * the IR infers for a variable is not used: the verifier does not back
     * it.
     */
    private static Slot slotOf(IR ir, Var value, boolean boxes) {
        if (value.isConst()) {
            // the IR's null constant has no definition statement
            Literal literal = value.getConstValue();
            if (literal instanceof NullLiteral) {
                return NullSlot.INSTANCE;
            }
            if (literal instanceof StringLiteral || literal instanceof ClassLiteral) {
                return new ExactSlot(literal.getType(), false);
            }
            return new TypedSlot(null);
        }
        if (value.equals(ir.getThis())) {
            return new TypedSlot(null);
        }
        Stmt def = null;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt.getDef().filter(value::equals).isPresent()) {
                if (def != null) {
                    return new TypedSlot(null);
                }
                def = stmt;
            }
        }
        if (ir.isParam(value)) {
            return new TypedSlot(def == null
                    ? ir.getMethod().getParamType(ir.getParams().indexOf(value))
                    : null);
        }
        if (def instanceof New newStmt) {
            return new ExactSlot(newStmt.getRValue().getType(), false);
        }
        if (def instanceof LoadField load) {
            return new TypedSlot(load.getFieldAccess().getFieldRef().getType());
        }
        if (def instanceof Invoke invoke) {
            if (invoke.getInvokeExp() instanceof InvokeDynamic indy) {
                MethodRef bootstrap = indy.getBootstrapMethodRef();
                if (LAMBDA_META_FACTORY.equals(bootstrap.getDeclaringClass().getName())) {
                    Type iface = indy.getMethodType().getReturnType();
                    return switch (bootstrap.getName()) {
                        case "metafactory" -> new LambdaSlot(iface, true);
                        case "altMetafactory" -> new LambdaSlot(iface, false);
                        default -> new TypedSlot(null);
                    };
                }
                return new TypedSlot(null);
            }
            Type type = invoke.getMethodRef().getReturnType();
            return boxes && isBoxing(invoke) ? new ExactSlot(type, true) : new TypedSlot(type);
        }
        return new TypedSlot(null);
    }

    /**
     * @return whether {@code invoke} is {@code valueOf} of a box class with
     * a primitive argument. Its specification gives an instance of the class
     * for every value, if no code overwrites the elements of its cache (the
     * premise of {@link #of(Invoke, Var, boolean)}).
     */
    private static boolean isBoxing(Invoke invoke) {
        if (!(invoke.getInvokeExp() instanceof InvokeStatic)) {
            return false;
        }
        MethodRef ref = invoke.getMethodRef();
        List<Type> params = ref.getParameterTypes();
        return "valueOf".equals(ref.getName())
                && isBox(ref.getDeclaringClass().getType())
                && ref.getReturnType().equals(ref.getDeclaringClass().getType())
                && params.size() == 1 && params.get(0) instanceof PrimitiveType;
    }

    private static boolean isBox(Type type) {
        return type instanceof ClassType classType && BOXES.contains(classType.getName());
    }

    /**
     * @return whether the hierarchy of {@code type} is not fully known: a
     * class of it, or of an array's base type, is missing or phantom (a
     * phantom class has no supertypes but Object, though the real one may
     * have any), or a supertype of one is
     */
    private static boolean isUncertain(Type type) {
        Type base = type instanceof ArrayType arrayType ? arrayType.baseType() : type;
        return base instanceof ClassType classType && isUncertain(classType.getJClass());
    }

    private static boolean isUncertain(@Nullable JClass jclass) {
        if (jclass == null || jclass.isPhantom()) {
            return true;
        }
        JClass superClass = jclass.getSuperClass();
        if (superClass != null && isUncertain(superClass)) {
            return true;
        }
        for (JClass iface : jclass.getInterfaces()) {
            if (isUncertain(iface)) {
                return true;
            }
        }
        return false;
    }

    /**
     * What one element of the argument array holds when the call runs.
     */
    private sealed interface Slot permits NullSlot, ExactSlot, LambdaSlot, TypedSlot {

        boolean admits(Type paramType, TypeSystem typeSystem);
    }

    /** No store: the element is {@code null}. */
    private enum NullSlot implements Slot {
        INSTANCE;

        @Override
        public boolean admits(Type paramType, TypeSystem typeSystem) {
            return !(paramType instanceof PrimitiveType);
        }
    }

    /** An object of exactly {@code type}, never {@code null}. */
    private record ExactSlot(Type type, boolean boxed) implements Slot {

        @Override
        public boolean admits(Type paramType, TypeSystem typeSystem) {
            if (paramType instanceof PrimitiveType) {
                // any box: invoke unboxes, then widens
                return isBox(type);
            }
            return isUncertain(type) || typeSystem.isSubtype(paramType, type);
        }
    }

    /**
     * A lambda object of a class the meta factory spins: it extends
     * {@code Object} and implements {@code iface}; {@code altMetafactory}
     * may add marker interfaces and {@code Serializable}, so then any
     * interface is possible. Never {@code null}.
     */
    private record LambdaSlot(Type iface, boolean onlyIface) implements Slot {

        @Override
        public boolean admits(Type paramType, TypeSystem typeSystem) {
            if (paramType instanceof PrimitiveType) {
                return false;
            }
            if (isUncertain(iface) || typeSystem.isSubtype(paramType, iface)
                    || paramType instanceof ClassType classType
                    && ClassNames.OBJECT.equals(classType.getName())) {
                return true;
            }
            return !onlyIface && paramType instanceof ClassType classType
                    && (classType.getJClass() == null || classType.getJClass().isInterface());
        }
    }

    /**
     * {@code null} or an object of any subtype of {@code type}, the type
     * the bytecode declares for the value ({@code null}: any type). Any
     * reference parameter admits it. A primitive parameter admits it unless
     * {@code type} is an array type or a known class that no box class
     * extends: the verifier guarantees a value of a declared class type is
     * an instance of that class (not so for an interface type).
     */
    private record TypedSlot(@Nullable Type type) implements Slot {

        @Override
        public boolean admits(Type paramType, TypeSystem typeSystem) {
            if (!(paramType instanceof PrimitiveType) || type == null) {
                return true;
            }
            if (type instanceof ArrayType) {
                return false;
            }
            if (type instanceof ClassType classType) {
                JClass jclass = classType.getJClass();
                return jclass == null || jclass.isPhantom() || jclass.isInterface()
                        || isBox(type) || BOX_SUPERCLASSES.contains(classType.getName());
            }
            return true;
        }
    }
}
