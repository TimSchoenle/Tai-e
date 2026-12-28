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

import pascal.taie.ir.IR;
import pascal.taie.ir.IRBuildHelper;
import pascal.taie.ir.exp.ArrayAccess;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.InvokeInterface;
import pascal.taie.ir.exp.InvokeSpecial;
import pascal.taie.ir.exp.InvokeStatic;
import pascal.taie.ir.exp.InvokeVirtual;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.NewInstance;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.StaticFieldAccess;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.ExceptionEntry;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.Throw;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.ExceptionNames;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.MethodBody;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.IntType;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.language.type.VoidType;

import java.util.ArrayList;
import java.util.List;

/**
 * The body of a method of a proxy class ({@link ProxyClasses}), statement by
 * statement as the JVM writes it: it hands the object, the {@code Method} and
 * the arguments (primitive ones in boxes, {@code null} for none) to the
 * handler and returns its result, cast or taken out of its box. An unchecked
 * exception and a declared one pass; any other is wrapped in an
 * {@code UndeclaredThrowableException}.
 *
 * @param method the static field that holds the {@code Method}
 */
record ProxyBody(ClassHierarchy hierarchy, TypeSystem typeSystem, JField method)
        implements MethodBody {

    private static final String HANDLER = "java.lang.reflect.InvocationHandler";

    private static final String WRAPPER = "java.lang.reflect.UndeclaredThrowableException";

    @Override
    public IR build(JMethod container) {
        IRBuildHelper helper = new IRBuildHelper(container);
        List<Stmt> stmts = new ArrayList<>();
        Var handler = helper.newTempVar(typeSystem.getClassType(HANDLER));
        JField h = hierarchy.getField("<" + ProxyClasses.PROXY + ": " + HANDLER + " h>");
        stmts.add(new LoadField(handler, new InstanceFieldAccess(h.getRef(), helper.getThisVar())));
        Var called = helper.newTempVar(method.getType());
        stmts.add(new LoadField(called, new StaticFieldAccess(method.getRef())));
        Var arguments = addArguments(container, helper, stmts);
        Type returnType = container.getReturnType();
        Var answer = returnType.equals(VoidType.VOID) ? null
                : helper.newTempVar(typeSystem.objectType());
        stmts.add(new Invoke(container, new InvokeInterface(
                methodOf(HANDLER, "java.lang.Object invoke(java.lang.Object,"
                        + ClassNames.METHOD + ",java.lang.Object[])").getRef(),
                handler, List.of(helper.getThisVar(), called, arguments)), answer));
        if (returnType instanceof PrimitiveType primitive) {
            ClassType box = typeSystem.getBoxedType(primitive);
            Var boxed = helper.newTempVar(box);
            stmts.add(new Cast(boxed, new CastExp(answer, box)));
            stmts.add(new Invoke(container, new InvokeVirtual(
                    methodOf(box.getName(), primitive + " " + primitive + "Value()").getRef(),
                    boxed, List.of()), helper.getReturnVar()));
        } else if (answer != null) {
            stmts.add(new Cast(helper.getReturnVar(), new CastExp(answer, returnType)));
        }
        stmts.add(helper.newReturn());
        return helper.build(stmts, addHandlers(container, helper, stmts));
    }

    /**
     * @return the variable of the array of arguments
     */
    private Var addArguments(JMethod container, IRBuildHelper helper, List<Stmt> stmts) {
        Var array = helper.newTempVar(typeSystem.getArrayType(typeSystem.objectType(), 1));
        int count = container.getParamCount();
        if (count == 0) {
            stmts.add(new AssignLiteral(array, NullLiteral.get()));
            return array;
        }
        Var length = helper.newTempVar(IntType.INT);
        stmts.add(new AssignLiteral(length, IntLiteral.get(count)));
        stmts.add(new New(container, array, new NewArray(
                typeSystem.getArrayType(typeSystem.objectType(), 1), length)));
        for (int i = 0; i < count; i++) {
            Var index = helper.newTempVar(IntType.INT);
            stmts.add(new AssignLiteral(index, IntLiteral.get(i)));
            Var value = helper.getParam(i);
            if (value.getType() instanceof PrimitiveType primitive) {
                ClassType box = typeSystem.getBoxedType(primitive);
                Var boxed = helper.newTempVar(box);
                stmts.add(new Invoke(container, new InvokeStatic(
                        methodOf(box.getName(), box + " valueOf(" + primitive + ")").getRef(),
                        List.of(value)), boxed));
                value = boxed;
            }
            stmts.add(new StoreArray(new ArrayAccess(array, index), value));
        }
        return array;
    }

    /**
     * Adds the handlers over all statements so far. A method that declares
     * {@code Throwable} has none.
     */
    private List<ExceptionEntry> addHandlers(JMethod container, IRBuildHelper helper,
                                             List<Stmt> stmts) {
        ClassType throwable = typeSystem.getClassType(ClassNames.THROWABLE);
        if (container.getExceptions().stream().anyMatch(e -> typeSystem.isSubtype(e, throwable))) {
            return List.of();
        }
        List<ClassType> passing = passing(container);
        Stmt start = stmts.get(0);
        Var passed = helper.newTempVar(throwable);
        Catch pass = new Catch(passed);
        stmts.add(pass);
        stmts.add(new Throw(passed));
        Var other = helper.newTempVar(throwable);
        Catch wrap = new Catch(other);
        stmts.add(wrap);
        Var wrapper = helper.newTempVar(typeSystem.getClassType(WRAPPER));
        stmts.add(new New(container, wrapper, new NewInstance(typeSystem.getClassType(WRAPPER))));
        stmts.add(new Invoke(container, new InvokeSpecial(
                methodOf(WRAPPER, "void <init>(" + ClassNames.THROWABLE + ")").getRef(),
                wrapper, List.of(other))));
        stmts.add(new Throw(wrapper));
        List<ExceptionEntry> entries = new ArrayList<>();
        passing.forEach(type -> entries.add(new ExceptionEntry(start, pass, pass, type)));
        entries.add(new ExceptionEntry(start, pass, wrap, throwable));
        return entries;
    }

    /**
     * @return the types that pass, none of them a subtype of another
     */
    private List<ClassType> passing(JMethod container) {
        List<ClassType> passing = new ArrayList<>(List.of(
                typeSystem.getClassType(ClassNames.ERROR),
                typeSystem.getClassType(ExceptionNames.RUNTIME_EXCEPTION)));
        for (ClassType declared : container.getExceptions()) {
            if (passing.stream().noneMatch(p -> typeSystem.isSubtype(p, declared))) {
                passing.removeIf(p -> typeSystem.isSubtype(declared, p));
                passing.add(declared);
            }
        }
        return passing;
    }

    private JMethod methodOf(String className, String subsignature) {
        JMethod found = hierarchy.getMethod("<" + className + ": " + subsignature + ">");
        if (found == null) {
            throw new IllegalStateException("no method " + subsignature + " in " + className);
        }
        return found;
    }
}
