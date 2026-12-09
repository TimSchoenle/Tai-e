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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.Literal;
import pascal.taie.ir.exp.MethodType;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Signatures;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;

import java.lang.invoke.LambdaMetafactory;
import java.util.ArrayList;
import java.util.List;

/**
 * Option {@code lambda-use-site-types}: which interface calls can run a lambda
 * object's function, by the classes the lambda meta factory spins (JDK 25
 * {@code InnerClassLambdaMetafactory}).
 * <p>
 * The spun class extends {@code Object} and implements exactly the functional
 * interface (the return type of the invokedynamic), the marker interfaces of
 * {@code altMetafactory} ({@code FLAG_MARKERS}) and, with
 * {@code FLAG_SERIALIZABLE}, {@code java.io.Serializable}
 * ({@code LambdaMetafactory#altMetafactory} adds it when no other interface
 * extends it). It declares the functional method (the invokedynamic's name and
 * static argument 0, the erased functional method type) and the bridges of
 * {@code FLAG_BRIDGES}, and no other method that runs the implementation.
 * <p>
 * An {@code invokeinterface} of an interface the class of its receiver does
 * not implement throws {@code IncompatibleClassChangeError} (JVMS 6.5
 * invokeinterface, run-time exceptions; HotSpot checks the receiver class
 * against the interface the method reference names). So a call through an
 * interface method reference runs the function of a lambda object only if the
 * spun class implements the named interface and declares a method of the
 * reference's name and descriptor: any other method that selection could
 * find is a method of {@code Object} or a default method, which the class
 * hierarchy dispatches without the lambda model. The same holds for the call
 * a method reference's spun class makes of its implementation through a
 * {@code REF_invokeInterface} handle, which is an {@code invokeinterface}
 * (or the invocation of a direct method handle of an interface method, which
 * checks its receiver the same way).
 * <p>
 * Static arguments that are not of the documented kinds admit every call: the
 * test answers false only when it knows the spun class.
 */
final class LambdaUseSites {

    private static final int INTERFACE_METHOD_INDEX = 0;

    private static final int FLAGS_INDEX = 3;

    private final TypeSystem typeSystem;

    private final ClassType object;

    private final ClassType serializable;

    LambdaUseSites(TypeSystem typeSystem) {
        this.typeSystem = typeSystem;
        this.object = typeSystem.getClassType(ClassNames.OBJECT);
        this.serializable = typeSystem.getClassType(ClassNames.SERIALIZABLE);
    }

    /**
     * @param indy   a lambda meta factory call
     * @param called the interface method reference of the call
     * @return whether the call may run the function of a lambda object of
     * {@code indy}
     */
    boolean admits(InvokeDynamic indy, MethodRef called) {
        if (!called.getName().equals(indy.getMethodName())) {
            return false;
        }
        List<Literal> args = indy.getBootstrapArgs();
        if (args.isEmpty()
                || !(args.get(INTERFACE_METHOD_INDEX) instanceof MethodType functionalMethod)
                || !(indy.getMethodType().getReturnType() instanceof ClassType functional)) {
            return true;
        }
        List<ClassType> interfaces = new ArrayList<>();
        interfaces.add(functional);
        List<MethodType> methods = new ArrayList<>();
        methods.add(functionalMethod);
        if (isAltMetafactory(indy) && !addAltArguments(args, interfaces, methods)) {
            return true;
        }
        return implementsNamed(called.getDeclaringClass(), interfaces)
                && declares(methods, called);
    }

    private static boolean isAltMetafactory(InvokeDynamic indy) {
        JMethod bsm = indy.getBootstrapMethodRef().resolveNullable();
        return bsm != null && bsm.getSignature().equals(Signatures.LAMBDA_ALTMETAFACTORY);
    }

    private boolean implementsNamed(JClass named, List<ClassType> interfaces) {
        ClassType namedType = named.getType();
        if (named.isPhantom() || namedType.equals(object)) {
            return true;
        }
        for (ClassType iface : interfaces) {
            JClass ifaceClass = iface.getJClass();
            if (ifaceClass == null || ifaceClass.isPhantom()
                    || typeSystem.isSubtype(namedType, iface)) {
                return true;
            }
        }
        return false;
    }

    private static boolean declares(List<MethodType> methods, MethodRef called) {
        List<Type> params = called.getParameterTypes();
        Type ret = called.getReturnType();
        for (MethodType m : methods) {
            if (m.getReturnType().equals(ret) && m.getParamTypes().equals(params)) {
                return true;
            }
        }
        return false;
    }

    /**
     * Adds the marker interfaces, {@code Serializable} and the bridges of the
     * static arguments of an {@code altMetafactory} call.
     *
     * @return false if the arguments are not of the documented kinds
     */
    private boolean addAltArguments(List<Literal> args, List<ClassType> interfaces,
                                    List<MethodType> methods) {
        if (args.size() <= FLAGS_INDEX
                || !(args.get(FLAGS_INDEX) instanceof IntLiteral flagsLiteral)) {
            return false;
        }
        int flags = flagsLiteral.getValue();
        if ((flags & LambdaMetafactory.FLAG_SERIALIZABLE) != 0) {
            interfaces.add(serializable);
        }
        int next = FLAGS_INDEX + 1;
        if ((flags & LambdaMetafactory.FLAG_MARKERS) != 0) {
            int count = countAt(args, next);
            if (count < 0) {
                return false;
            }
            for (int i = next + 1; i <= next + count; ++i) {
                if (!(args.get(i) instanceof ClassLiteral marker
                        && marker.getTypeValue() instanceof ClassType markerType)) {
                    return false;
                }
                interfaces.add(markerType);
            }
            next += count + 1;
        }
        if ((flags & LambdaMetafactory.FLAG_BRIDGES) != 0) {
            int count = countAt(args, next);
            if (count < 0) {
                return false;
            }
            for (int i = next + 1; i <= next + count; ++i) {
                if (!(args.get(i) instanceof MethodType bridge)) {
                    return false;
                }
                methods.add(bridge);
            }
        }
        return true;
    }

    private static int countAt(List<Literal> args, int index) {
        if (index >= args.size() || !(args.get(index) instanceof IntLiteral countLiteral)) {
            return -1;
        }
        int count = countLiteral.getValue();
        return count >= 0 && index + count < args.size() ? count : -1;
    }
}
